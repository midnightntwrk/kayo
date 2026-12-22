//! Shape-based secret-flow analysis behind the `Q6` constant-time canaries.
//!
//! A [`Shape`] tracks which declared secrets a value may depend on, field by field for structs,
//! so that destructuring, nested fields, and interprocedural calls keep their precision. In
//! [`FlowMode::ConstantTime`] every secret-dependent branch or variable-time primitive is a
//! violation; in [`FlowMode::Disclosure`] control dependence flows into the result instead.

use std::collections::{BTreeMap, BTreeSet};

use super::super::smt::{Encoder, SatAnswer, check_sat_values};
use super::{BlameTarget, CtCanary, CtClaim, GateFailure, ct_fail};
use crate::lang::ast::BinOp;
use crate::lang::builtin::BuiltinOp;
use crate::lang::core_eval::eval_fn_with_coverage;
use crate::lang::core_ir::{
    BinaryMode, BitField, CalleeTarget, CoreProgram, CoreTy, Expr, FieldPat, IntWidth, Pat,
    QualTarget, TypeExpr, WhereClause, for_each_child,
};
use crate::lang::val::{EvalOutcome, Val};

const MAX_STRUCT_DEPTH: usize = 8;
const FOLD_FIXPOINT_ROUNDS: usize = 8;

/// Secrets a value may depend on.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Shape {
    #[default]
    Clean,
    Secret(BTreeSet<String>),
    Struct(BTreeMap<String, Shape>),
}

impl Shape {
    fn secret(origin: &str) -> Self {
        Self::Secret(BTreeSet::from([origin.to_owned()]))
    }

    pub(super) fn origins(&self) -> BTreeSet<String> {
        match self {
            Self::Clean => BTreeSet::new(),
            Self::Secret(s) => s.clone(),
            Self::Struct(m) => m.values().flat_map(Self::origins).collect(),
        }
    }

    fn is_secret(&self) -> bool {
        match self {
            Self::Clean => false,
            Self::Secret(s) => !s.is_empty(),
            Self::Struct(m) => m.values().any(Self::is_secret),
        }
    }

    fn flat(&self) -> Self {
        let o = self.origins();
        if o.is_empty() {
            Self::Clean
        } else {
            Self::Secret(o)
        }
    }

    fn field(&self, f: &str) -> Self {
        match self {
            Self::Struct(m) => m.get(f).cloned().unwrap_or_default(),
            other => other.clone(),
        }
    }

    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Clean, x) | (x, Self::Clean) => x,
            (Self::Struct(mut a), Self::Struct(b)) => {
                for (k, v) in b {
                    let mine = a.remove(&k).unwrap_or_default();
                    a.insert(k, mine.join(v));
                }
                Self::Struct(a)
            }
            (a, b) => {
                let mut o = a.origins();
                o.extend(b.origins());
                Self::Secret(o)
            }
        }
    }
}

/// Initial shape of a value of type `ty` whose path is `path`: a field named by a secret (bare
/// name or dotted path) is secret; struct fields are expanded recursively.
pub(super) fn initial_shape(
    core: &CoreProgram,
    ty: &TypeExpr,
    path: &str,
    secrets: &BTreeSet<String>,
    found: &mut BTreeSet<String>,
) -> Shape {
    fn go(
        core: &CoreProgram,
        ty: &TypeExpr,
        path: &str,
        secrets: &BTreeSet<String>,
        found: &mut BTreeSet<String>,
        depth: usize,
    ) -> Shape {
        let TypeExpr::Named(name, _) = ty else {
            return Shape::Clean;
        };
        let Some(s) = core.structs.iter().find(|s| &s.name == name) else {
            return Shape::Clean;
        };
        if depth > MAX_STRUCT_DEPTH {
            return Shape::Clean;
        }
        let mut fields = BTreeMap::new();
        for fd in &s.fields {
            let sub = if path.is_empty() {
                fd.name.clone()
            } else {
                format!("{path}.{}", fd.name)
            };
            let shape =
                if let Some(hit) = [&sub, &fd.name].into_iter().find(|n| secrets.contains(*n)) {
                    found.insert(hit.clone());
                    Shape::secret(hit)
                } else {
                    go(core, &fd.ty, &sub, secrets, found, depth + 1)
                };
            fields.insert(fd.name.clone(), shape);
        }
        Shape::Struct(fields)
    }
    go(core, ty, path, secrets, found, 0)
}

/// Part of the value `s` that pattern `p` tests refutably.
fn pat_tests(p: &Pat, s: &Shape) -> Shape {
    match p {
        Pat::Wild | Pat::Bind(_) => Shape::Clean,
        Pat::At(_, inner) => pat_tests(inner, s),
        Pat::Struct { fields, .. } => fields.iter().fold(Shape::Clean, |acc, f| match f {
            FieldPat::Named(name, sub) => acc.join(pat_tests(sub, &s.field(name))),
            FieldPat::Shorthand(_) | FieldPat::Rest => acc,
        }),
        Pat::Tuple(a, b) => {
            let flat = s.flat();
            pat_tests(a, &flat).join(pat_tests(b, &flat))
        }
        _ => s.flat(),
    }
}

fn binders(p: &Pat, out: &mut Vec<u32>) {
    match p {
        Pat::Bind(v) => out.push(v.id),
        Pat::At(v, inner) => {
            out.push(v.id);
            binders(inner, out);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
            binders(a, out);
            binders(b, out);
        }
        Pat::Some(i) | Pat::Ok(i) | Pat::Err(i) | Pat::ListSingle(i) => binders(i, out),
        Pat::Ctor { args, .. } => args.iter().for_each(|a| binders(a, out)),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => binders(p, out),
                    FieldPat::Shorthand(v) => out.push(v.id),
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Bits(fields) => {
            for f in fields {
                if let BitField::Var { name, .. } = f {
                    out.push(name.id);
                }
            }
        }
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(..)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::EqVar(_)
        | Pat::None
        | Pat::ListEmpty => {}
    }
}

/// Timing class of a builtin with respect to its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Timing {
    /// Data-independent in every argument.
    Constant,
    /// Variable-time in every argument.
    Variable,
    /// Variable-time in the listed argument positions (indices, keys, lengths).
    SecretArgs(&'static [usize]),
}

/// Exhaustive timing classification of every builtin; a new builtin fails to compile until it is
/// classified.
#[must_use]
pub(super) const fn builtin_timing(op: BuiltinOp) -> Timing {
    use BuiltinOp as B;
    match op {
        B::MapEmpty
        | B::SetEmpty
        | B::BytesEmpty
        | B::ListLen
        | B::ListPush
        | B::ListReverse
        | B::ListConcat
        | B::StrLen
        | B::StrConcat
        | B::BytesFromU8
        | B::BytesFromList
        | B::BytesLen
        | B::BytesConcat
        | B::BytesToU256Be
        | B::BytesFromU256Be
        | B::SpanOf
        | B::IntWrappingAdd(_)
        | B::IntWrappingSub(_)
        | B::IntCheckedAdd(_)
        | B::IntCheckedSub(_)
        | B::IntSaturatingAdd(_)
        | B::IntSaturatingSub(_)
        | B::IntCast(..)
        | B::IntSext(_)
        | B::IntLtS(_)
        | B::IntLeS(_)
        | B::IntGtS(_)
        | B::IntGeS(_)
        | B::FloatFromBits(_)
        | B::FloatToBits(_)
        | B::FloatIsNaN(_)
        | B::FloatIsInfinite(_)
        | B::FloatNeg(_)
        | B::FloatAbs(_)
        | B::FloatIeeeEq(_)
        | B::FloatIeeeLt(_)
        | B::FloatIeeeLe(_)
        | B::FloatIeeeGt(_)
        | B::FloatIeeeGe(_) => Timing::Constant,
        B::MapGet
        | B::MapGetOr
        | B::MapContains
        | B::MapRemove
        | B::MapInsert
        | B::SetInsert
        | B::SetContains => Timing::SecretArgs(&[0, 1]),
        B::ListGet
        | B::ListGetOr
        | B::ListSet
        | B::ListTake
        | B::ListDrop
        | B::StrByteAt
        | B::BytesGet
        | B::BytesGetOr => Timing::SecretArgs(&[1]),
        B::StrSlice | B::BytesSlice => Timing::SecretArgs(&[1, 2]),
        B::MapEntries | B::BytesZeros => Timing::SecretArgs(&[0]),
        B::StrStartsWith
        | B::StrEndsWith
        | B::StrStripPrefix
        | B::StrStripSuffix
        | B::StrUnescapeLit
        | B::U256ToHex
        | B::U256FromHex
        | B::IntToStr(_)
        | B::IntWrappingMul(_)
        | B::IntCheckedMul(_)
        | B::IntSaturatingMul(_)
        | B::IntCheckedDiv(_)
        | B::IntCheckedRem(_)
        | B::IntTruncDiv(_)
        | B::IntTruncRem(_)
        | B::IntDivS(_)
        | B::IntRemS(_)
        | B::IntCheckedDivS(_)
        | B::IntCheckedRemS(_)
        | B::IntShrSMasked(_)
        | B::IntShrSSat(_)
        | B::IntClz(_)
        | B::IntCtz(_)
        | B::IntPopcnt(_)
        | B::IntRotl(_)
        | B::IntRotr(_)
        | B::FloatAdd(_)
        | B::FloatSub(_)
        | B::FloatMul(_)
        | B::FloatDiv(_)
        | B::FloatRem(_)
        | B::FloatSqrt(_)
        | B::FloatCast(..) => Timing::Variable,
    }
}

const fn binary_variable_time(op: BinOp, mode: BinaryMode, scalar_operands: bool) -> bool {
    match mode {
        BinaryMode::Numeric(_) => matches!(
            op,
            BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr
        ),
        BinaryMode::Float(_) => matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
        ),
        BinaryMode::Comparison => !scalar_operands,
        BinaryMode::Logical | BinaryMode::Concat => false,
    }
}

const fn scalar(ty: &CoreTy) -> bool {
    matches!(ty, CoreTy::Int(_) | CoreTy::Bool | CoreTy::Unit)
}

/// Whether control dependence on a secret is a violation or a flow into the result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FlowMode {
    Disclosure,
    ConstantTime,
}

pub(super) struct Flow<'a> {
    core: &'a CoreProgram,
    mode: FlowMode,
    owner: String,
    env: BTreeMap<u32, Shape>,
    stack: Vec<String>,
    summaries: BTreeMap<(String, Vec<Shape>), Shape>,
}

impl<'a> Flow<'a> {
    pub(super) fn new(core: &'a CoreProgram, mode: FlowMode, owner: String) -> Self {
        Self {
            core,
            mode,
            owner,
            env: BTreeMap::new(),
            stack: Vec::new(),
            summaries: BTreeMap::new(),
        }
    }

    pub(super) fn set(&mut self, id: u32, shape: Shape) {
        self.env.insert(id, shape);
    }

    fn violation(&self, canary: CtCanary, what: &str, s: &Shape) -> Result<(), GateFailure> {
        if self.mode == FlowMode::Disclosure || !s.is_secret() {
            return Ok(());
        }
        let origins: Vec<String> = s.origins().into_iter().collect();
        Err(ct_fail(
            canary,
            BlameTarget::ImplCode,
            &format!(
                "{what} in `{}` depends on secret(s) {origins:?}",
                self.owner
            ),
            self.owner.clone(),
        ))
    }

    pub(super) fn branch(&self, what: &str, s: &Shape) -> Result<(), GateFailure> {
        self.violation(CtCanary::BranchOnSecret, what, s)
    }

    fn vtime(&self, what: &str, s: &Shape) -> Result<(), GateFailure> {
        self.violation(CtCanary::VariableTimeOnSecret, what, s)
    }

    pub(super) fn bind(&mut self, p: &Pat, s: &Shape) {
        match p {
            Pat::Bind(v) => self.set(v.id, s.clone()),
            Pat::At(v, inner) => {
                self.set(v.id, s.clone());
                self.bind(inner, s);
            }
            Pat::Struct { fields, .. } | Pat::CtorStruct { fields, .. } => {
                for f in fields {
                    match f {
                        FieldPat::Named(name, sub) => self.bind(sub, &s.field(name)),
                        FieldPat::Shorthand(v) => self.set(v.id, s.field(v)),
                        FieldPat::Rest => {}
                    }
                }
            }
            Pat::Or(a, b) => {
                self.bind(a, s);
                self.bind(b, s);
            }
            other => {
                let flat = s.flat();
                let mut ids = Vec::new();
                binders(other, &mut ids);
                for id in ids {
                    self.set(id, flat.clone());
                }
            }
        }
    }

    fn builtin(&self, op: BuiltinOp, label: &str, args: &[Shape]) -> Result<Shape, GateFailure> {
        let joined = args.iter().fold(Shape::Clean, |acc, a| acc.join(a.flat()));
        match builtin_timing(op) {
            Timing::Constant => {}
            Timing::Variable => self.vtime(&format!("variable-time builtin `{label}`"), &joined)?,
            Timing::SecretArgs(positions) => {
                for &i in positions {
                    if let Some(a) = args.get(i) {
                        self.vtime(&format!("secret-indexed `{label}` (argument {i})"), a)?;
                    }
                }
            }
        }
        Ok(joined)
    }

    fn call_fn(&mut self, name: &str, args: Vec<Shape>) -> Result<Shape, GateFailure> {
        let key = (name.to_owned(), args);
        if let Some(s) = self.summaries.get(&key) {
            return Ok(s.clone());
        }
        let joined = key.1.iter().fold(Shape::Clean, |acc, a| acc.join(a.flat()));
        if self.stack.iter().any(|n| n == name) {
            return Ok(joined);
        }
        let Some(f) = self.core.fns.iter().find(|f| f.name == name) else {
            self.vtime(&format!("call of undeclared `{name}`"), &joined)?;
            return Ok(joined);
        };
        let saved_env = std::mem::take(&mut self.env);
        let saved_owner = std::mem::replace(&mut self.owner, format!("fn::{name}"));
        for (p, s) in f.params.iter().zip(&key.1) {
            self.set(p.id, s.clone());
        }
        self.stack.push(name.to_owned());
        let result = (|| {
            let mut out = Shape::Clean;
            if let Some(req) = &f.requires {
                let r = self.eval(req)?;
                self.branch("`requires` precondition", &r)?;
                out = r.flat();
            }
            Ok(out.join(self.eval(&f.body)?))
        })();
        self.stack.pop();
        self.env = saved_env;
        self.owner = saved_owner;
        let shape = result?;
        self.summaries.insert(key, shape.clone());
        Ok(shape)
    }

    fn children(&mut self, e: &Expr) -> Result<Shape, GateFailure> {
        let mut kids = Vec::new();
        for_each_child(e, &mut |c| kids.push(c.clone()));
        let mut out = Shape::Clean;
        for k in &kids {
            out = out.join(self.eval(k)?.flat());
        }
        Ok(out)
    }

    fn eval_match(&mut self, scrutinee: &Expr, arms: &[(Pat, Expr)]) -> Result<Shape, GateFailure> {
        let s = self.eval(scrutinee)?;
        let tested = if arms.len() > 1 {
            arms.iter()
                .fold(Shape::Clean, |acc, (p, _)| acc.join(pat_tests(p, &s)))
        } else {
            Shape::Clean
        };
        self.branch("`match`", &tested)?;
        let mut out = tested;
        for (p, body) in arms {
            self.bind(p, &s);
            out = out.join(self.eval(body)?);
        }
        Ok(out)
    }

    fn eval_binary(
        &mut self,
        op: BinOp,
        mode: BinaryMode,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<Shape, GateFailure> {
        let a = self.eval(lhs)?;
        if mode == BinaryMode::Logical && matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
            self.branch(&format!("short-circuit `{op:?}`"), &a)?;
        }
        let b = self.eval(rhs)?;
        let both = a.flat().join(b.flat());
        if binary_variable_time(op, mode, scalar(lhs.ty()) && scalar(rhs.ty())) {
            self.vtime(&format!("variable-time `{op:?}` ({mode:?})"), &both)?;
        }
        Ok(both)
    }

    fn eval_args<'e>(
        &mut self,
        args: impl IntoIterator<Item = &'e Expr>,
    ) -> Result<Vec<Shape>, GateFailure> {
        args.into_iter().map(|a| self.eval(a)).collect()
    }

    fn eval_call(
        &mut self,
        builtin: Option<&BuiltinOp>,
        target: &CalleeTarget,
        callee: &str,
        args: &[Expr],
    ) -> Result<Shape, GateFailure> {
        let shapes = self.eval_args(args)?;
        match (target, builtin) {
            (CalleeTarget::Fn(_), _) => self.call_fn(callee, shapes),
            (CalleeTarget::Builtin(op), _) | (_, Some(op)) => self.builtin(*op, callee, &shapes),
            _ => {
                let joined = shapes
                    .iter()
                    .fold(Shape::Clean, |acc, a| acc.join(a.flat()));
                self.vtime(&format!("unclassified callee `{callee}`"), &joined)?;
                Ok(joined)
            }
        }
    }

    fn eval_qual_call(
        &mut self,
        label: &str,
        builtin: Option<&BuiltinOp>,
        target: &QualTarget,
        args: Option<&[Expr]>,
    ) -> Result<Shape, GateFailure> {
        let shapes = self.eval_args(args.unwrap_or_default())?;
        let joined = shapes
            .iter()
            .fold(Shape::Clean, |acc, a| acc.join(a.flat()));
        match (target, builtin) {
            (QualTarget::Hook { effect, op }, _) => {
                self.vtime(
                    &format!("hook call `{effect}::{op}` with a secret argument"),
                    &joined,
                )?;
                Ok(joined)
            }
            (QualTarget::Builtin(b), _) | (_, Some(b)) => self.builtin(*b, label, &shapes),
            (QualTarget::Ctor { .. }, None) => Ok(joined),
        }
    }

    fn eval_fold(
        &mut self,
        list: &Expr,
        init: &Expr,
        acc_var: u32,
        elem_var: u32,
        body: &Expr,
    ) -> Result<Shape, GateFailure> {
        let l = self.eval(list)?.flat();
        self.branch("fold over a secret-length list", &l)?;
        let mut acc = self.eval(init)?;
        self.set(elem_var, l.clone());
        for _ in 0..FOLD_FIXPOINT_ROUNDS {
            self.set(acc_var, acc.clone());
            let next = acc.clone().join(self.eval(body)?);
            if next == acc {
                break;
            }
            acc = next;
        }
        Ok(acc.join(l))
    }

    fn eval_struct_lit(
        &mut self,
        base: Option<&Expr>,
        fields: &[(String, Expr)],
    ) -> Result<Shape, GateFailure> {
        let mut out = match base {
            Some(b) => self.eval(b)?,
            None => Shape::Struct(BTreeMap::new()),
        };
        for (f, value) in fields {
            let s = self.eval(value)?;
            out = match out {
                Shape::Struct(mut m) => {
                    m.insert(f.clone(), s);
                    Shape::Struct(m)
                }
                other => other.join(s.flat()),
            };
        }
        Ok(out)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm per Core-IR expression form; compound forms delegate to helpers"
    )]
    pub(super) fn eval(&mut self, e: &Expr) -> Result<Shape, GateFailure> {
        match e {
            Expr::Var(v, _) => Ok(self.env.get(&v.id).cloned().unwrap_or_default()),
            Expr::Field { base, field, .. } => Ok(self.eval(base)?.field(field)),
            Expr::Let {
                pat, value, body, ..
            } => {
                let s = self.eval(value)?;
                let tested = pat_tests(pat, &s);
                self.branch("refutable `let` pattern", &tested)?;
                self.bind(pat, &s);
                Ok(self.eval(body)?.join(tested))
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                let c = self.eval(cond)?;
                self.branch("`if`", &c)?;
                let t = self.eval(then_br)?;
                let f = self.eval(else_br)?;
                Ok(t.join(f).join(c.flat()))
            }
            Expr::Match {
                scrutinee, arms, ..
            } => self.eval_match(scrutinee, arms),
            Expr::Binary {
                op, mode, lhs, rhs, ..
            } => self.eval_binary(*op, *mode, lhs, rhs),
            Expr::Unary { expr, .. } | Expr::Coerce { value: expr, .. } => {
                Ok(self.eval(expr)?.flat())
            }
            Expr::Call {
                builtin,
                target,
                callee,
                args,
                ..
            } => self.eval_call(builtin.as_ref(), target, callee, args),
            Expr::QualCall {
                ns,
                op,
                builtin,
                target,
                args,
                ..
            } => self.eval_qual_call(
                &format!("{ns}::{op}"),
                builtin.as_ref(),
                target,
                args.as_deref(),
            ),
            Expr::MethodCall { .. } | Expr::MachineInit { .. } | Expr::MachineRun { .. } => {
                let joined = self.children(e)?;
                self.vtime("machine execution", &joined)?;
                Ok(joined)
            }
            Expr::TemporalMatch {
                trace, s1, mid, s2, ..
            } => {
                let t = self.eval(trace)?.flat();
                self.branch("temporal match", &t)?;
                for v in [s1, mid, s2] {
                    self.set(v.id, t.clone());
                }
                Ok(self.children(e)?.join(t))
            }
            Expr::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                ..
            } => self.eval_fold(list, init, acc_var.id, elem_var.id, body),
            Expr::Quantifier {
                var, list_id, pred, ..
            } => {
                let l = self
                    .env
                    .get(&list_id.id)
                    .cloned()
                    .unwrap_or_default()
                    .flat();
                self.branch("quantifier over a secret-length list", &l)?;
                self.set(var.id, l.clone());
                Ok(self.eval(pred)?.flat().join(l))
            }
            Expr::Assert { cond, rest, .. } => {
                let c = self.eval(cond)?;
                self.branch("`assert`", &c)?;
                let r = match rest {
                    Some(r) => self.eval(r)?,
                    None => Shape::Clean,
                };
                Ok(r.join(c.flat()))
            }
            Expr::Try(inner, ..) => {
                let s = self.eval(inner)?.flat();
                self.branch("`?` propagation", &s)?;
                Ok(s)
            }
            Expr::IsPat { expr, pat, .. } => {
                let s = self.eval(expr)?;
                let tested = pat_tests(pat, &s);
                self.branch("`is` pattern test", &tested)?;
                Ok(tested)
            }
            Expr::StructLit { base, fields, .. } => self.eval_struct_lit(base.as_deref(), fields),
            _ => self.children(e),
        }
    }
}

/// Shape of the disclosure result under the claim's secrets.
pub(super) fn disclosure_flow(
    core: &CoreProgram,
    claim: &CtClaim,
    found: &mut BTreeSet<String>,
) -> Result<Shape, GateFailure> {
    let Some(f) = core.fns.iter().find(|f| f.name == claim.disclosure_fn) else {
        return Ok(Shape::Clean);
    };
    let mut flow = Flow::new(core, FlowMode::Disclosure, format!("fn::{}", f.name));
    let mut args = Vec::new();
    for p in &f.params {
        let s = if claim.secrets.contains(&p.name) {
            found.insert(p.name.clone());
            Shape::secret(&p.name)
        } else {
            initial_shape(core, &p.ty, "", &claim.secrets, found)
        };
        args.push(s);
    }
    flow.call_fn(&f.name, args)
}

/// Constant-time analysis of every rule of `machine`.
pub(super) fn ct_machine(
    core: &CoreProgram,
    machine: &str,
    secrets: &BTreeSet<String>,
    found: &mut BTreeSet<String>,
) -> Result<usize, GateFailure> {
    let Some(m) = core.machines.iter().find(|m| m.name == machine) else {
        return Err(GateFailure::new(
            super::GateId::Q6,
            BlameTarget::SpecContract,
            format!("CT claim names unknown machine `{machine}`"),
        ));
    };
    let tapes: BTreeMap<&str, Shape> = m
        .tapes
        .iter()
        .map(|t| {
            let s = if secrets.contains(&t.name) {
                found.insert(t.name.clone());
                Shape::secret(&t.name)
            } else {
                initial_shape(core, &t.ty, &t.name, secrets, found)
            };
            (t.name.as_str(), s)
        })
        .collect();
    for r in &m.rules {
        let mut flow = Flow::new(
            core,
            FlowMode::ConstantTime,
            format!("rule::{}::{}", m.name, r.name),
        );
        for d in &r.diffs {
            let s = tapes.get(d.tape.as_str()).cloned().unwrap_or_default();
            flow.branch(
                &format!("refutable pattern on tape `{}`", d.tape),
                &pat_tests(&d.pat, &s),
            )?;
            flow.bind(&d.pat, &s);
        }
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Requires(c) => {
                    let s = flow.eval(c)?;
                    flow.branch("rule guard", &s)?;
                }
                WhereClause::Let(p, e) => {
                    let s = flow.eval(e)?;
                    flow.branch("refutable `let` pattern", &pat_tests(p, &s))?;
                    flow.bind(p, &s);
                }
                WhereClause::Emit(e) => {
                    flow.eval(e)?;
                }
            }
        }
        for d in &r.diffs {
            if let Some(after) = &d.after {
                flow.eval(after)?;
            }
        }
        if let Some(ret) = &r.ret_expr {
            flow.eval(ret)?;
        }
    }
    Ok(m.rules.len())
}

/// Field sort inside the `QF_LIA` fragment.
#[derive(Clone, Copy)]
enum Sort {
    Int(IntWidth),
    Bool,
}

const fn sort_of(ty: &TypeExpr) -> Option<Sort> {
    Some(match ty {
        TypeExpr::U8 => Sort::Int(IntWidth::U8),
        TypeExpr::U16 => Sort::Int(IntWidth::U16),
        TypeExpr::U32 => Sort::Int(IntWidth::U32),
        TypeExpr::U64 => Sort::Int(IntWidth::U64),
        TypeExpr::I64 => Sort::Int(IntWidth::I64),
        TypeExpr::U256 => Sort::Int(IntWidth::U256),
        TypeExpr::Bool => Sort::Bool,
        _ => return None,
    })
}

fn model_val(ty: &TypeExpr, raw: &str) -> Option<Val> {
    match sort_of(ty)? {
        Sort::Int(w) => raw.parse::<i128>().ok().map(|n| Val::Int(w, n)),
        Sort::Bool => raw.parse::<bool>().ok().map(Val::Bool),
    }
}

/// Z3 sensitivity query `∃ s1 s2. public(s1) = public(s2) ∧ disclosed(s1) ≠ disclosed(s2)`.
///
/// `Some(Ok(_))` when `unsat` over a fully encoded disclosure, `Some(Err(witness))` when a `sat`
/// model replays in `CoreEval` to two different disclosures, and `None` when Z3 is unavailable,
/// the disclosure is outside the fragment, or the answer is inconclusive.
pub(super) fn disclosure_sensitivity_smt(
    core: &CoreProgram,
    claim: &CtClaim,
) -> Option<Result<String, String>> {
    let f = core.fns.iter().find(|f| f.name == claim.disclosure_fn)?;
    let [param] = f.params.as_slice() else {
        return None;
    };
    let TypeExpr::Named(sname, _) = &param.ty else {
        return None;
    };
    let s = core.structs.iter().find(|s| &s.name == sname)?;
    if !matches!(f.body.ty(), CoreTy::Int(_) | CoreTy::Bool) {
        return None;
    }
    let mut enc = Encoder::default();
    let mut names = Vec::new();
    let mut copies: [BTreeMap<String, String>; 2] = [BTreeMap::new(), BTreeMap::new()];
    for fd in &s.fields {
        let Some(sort) = sort_of(&fd.ty) else {
            continue;
        };
        let secret = claim.secrets.contains(&fd.name);
        for (i, copy) in copies.iter_mut().enumerate() {
            let name = if secret || i == 0 {
                let n = format!("s{}!{}", i + 1, fd.name);
                match sort {
                    Sort::Int(w) => enc.declare_int(&n, Some(w)),
                    Sort::Bool => enc.declare_bool(&n),
                };
                names.push((i, fd.name.clone(), n.clone()));
                n
            } else {
                format!("s1!{}", fd.name)
            };
            copy.insert(fd.name.clone(), name);
        }
    }
    let mut outs = Vec::new();
    for copy in &copies {
        for (field, term) in copy {
            enc.bind_field(param.id, field, term.clone());
        }
        outs.push(enc.expr(&f.body)?);
    }
    if enc.approximated {
        return None;
    }
    enc.assert(format!("(distinct {} {})", outs[0], outs[1]));
    let vars: Vec<String> = names.iter().map(|(_, _, n)| n.clone()).collect();
    let (answer, model) = check_sat_values(&enc.script(), &vars).ok()?;
    match answer {
        SatAnswer::Unsat => Some(Ok(
            "Z3: no two states with equal public fields disclose differently (unsat)".to_owned(),
        )),
        SatAnswer::Unknown => None,
        SatAnswer::Sat => {
            let mut rendered = Vec::new();
            let mut outcomes = Vec::new();
            for copy in 0..2 {
                let mut fields = BTreeMap::new();
                for fd in &s.fields {
                    let source = names
                        .iter()
                        .find(|(i, f, _)| *i == copy && f == &fd.name)
                        .or_else(|| names.iter().find(|(i, f, _)| *i == 0 && f == &fd.name));
                    let v = match source {
                        Some((_, _, n)) => model_val(&fd.ty, model.get(n)?)?,
                        None => return None,
                    };
                    fields.insert(fd.name.clone(), v);
                }
                rendered.push(format!("{fields:?}"));
                let (out, _, _) = eval_fn_with_coverage(
                    core,
                    &f.name,
                    vec![Val::Struct(sname.clone(), fields)],
                    &BTreeMap::new(),
                );
                outcomes.push(out);
            }
            match (&outcomes[0], &outcomes[1]) {
                (EvalOutcome::Finished(a), EvalOutcome::Finished(b)) if a != b => {
                    Some(Err(format!(
                        "Z3 model s1={} ↦ {a:?} vs s2={} ↦ {b:?}",
                        rendered[0], rendered[1]
                    )))
                }
                _ => None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn claim() -> CtClaim {
        CtClaim {
            disclosure_fn: "disclosed".to_owned(),
            machine: None,
            secrets: BTreeSet::from(["key".to_owned()]),
        }
    }

    fn vault(disclosure: &str) -> CoreProgram {
        crate::lang::elaborate_spec(&format!(
            "pub struct Vault {{ key: U64, nonce: U64 }}\npub transparent fn disclosed(s: Vault) -> U64 {{ {disclosure} }}\n"
        ))
        .expect("source")
    }

    #[test]
    fn z3_sensitivity_query_finds_and_refutes_secret_dependence() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        let leaky = disclosure_sensitivity_smt(&vault("s.key + 1"), &claim());
        let Some(Err(witness)) = leaky else {
            panic!("Z3 must find two states disclosing differently: {leaky:?}");
        };
        assert!(witness.contains("Z3 model"), "{witness}");
        let cancelling = disclosure_sensitivity_smt(&vault("(s.key + s.nonce) - s.key"), &claim());
        assert!(
            matches!(cancelling, Some(Ok(_))),
            "secret dependence that cancels is not a leak: {cancelling:?}"
        );
        assert!(matches!(
            disclosure_sensitivity_smt(&vault("s.nonce * 2"), &claim()),
            Some(Ok(_))
        ));
        let outside = vault("U64::clz(s.nonce)");
        assert_eq!(disclosure_sensitivity_smt(&outside, &claim()), None);
    }

    #[test]
    fn every_secret_indexed_builtin_names_its_sensitive_argument() {
        assert_eq!(
            builtin_timing(BuiltinOp::MapGetOr),
            Timing::SecretArgs(&[0, 1])
        );
        assert_eq!(
            builtin_timing(BuiltinOp::ListGetOr),
            Timing::SecretArgs(&[1])
        );
        assert_eq!(
            builtin_timing(BuiltinOp::IntTruncDiv(IntWidth::I64)),
            Timing::Variable
        );
        assert_eq!(
            builtin_timing(BuiltinOp::IntClz(IntWidth::U64)),
            Timing::Variable
        );
        assert_eq!(
            builtin_timing(BuiltinOp::FloatDiv(crate::lang::core_ir::FloatWidth::F64)),
            Timing::Variable
        );
        assert_eq!(
            builtin_timing(BuiltinOp::IntWrappingAdd(IntWidth::U64)),
            Timing::Constant
        );
    }
}
