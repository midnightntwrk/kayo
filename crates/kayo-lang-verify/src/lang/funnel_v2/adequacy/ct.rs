//! Shape-based secret-flow analysis behind the `Q6` constant-time canaries.
//!
//! A [`Shape`] tracks which declared secrets a value may depend on, field by field for structs,
//! so that destructuring, nested fields, and interprocedural calls keep their precision. In
//! [`FlowMode::ConstantTime`] every secret-dependent branch or variable-time primitive is a
//! violation; in [`FlowMode::Disclosure`] control dependence flows into the result instead.
//!
//! [`two_run`] complements the static analysis with executions: runs that share every public input
//! and differ only in secrets must take the same branches and end in the same public outcome.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use super::super::smt::{Encoder, SatAnswer, check_sat_values};
use super::{BlameTarget, CtCanary, CtClaim, GateFailure, ct_fail};
use crate::lang::ast::{BinOp, DeclModules, UnOp};
use crate::lang::backend::lean::meta::Reachability;
use crate::lang::builtin::BuiltinOp;
use crate::lang::core_eval::{TypeGen, eval_fn_with_coverage, eval_test_with_shared_schema};
use crate::lang::core_ir::{
    BinaryMode, BitField, CalleeTarget, CoreMachine, CoreProgram, CoreTy, CtorOwner, Expr, MachineRef,
    FieldPat, FnDecl, FnOrigin, IntWidth, Pat, QualTarget, RuleDecl, StatePat, TestDecl, TypeExpr,
    VariantKind, WhereClause, for_each_child, for_each_child_mut,
};
use crate::lang::coverage::{CoverageSchema, RichCaseCoverage};
use crate::lang::val::{EvalOutcome, Val};

const MAX_STRUCT_DEPTH: usize = 8;
const FOLD_FIXPOINT_ROUNDS: usize = 8;
const RECURSION_FIXPOINT_ROUNDS: usize = 64;
/// Activations of one function analysed with structured argument shapes before they are
/// flattened, so that widening terminates.
const MAX_STRUCTURED_ACTIVATIONS: usize = 4;
const MACHINE_FIXPOINT_ROUNDS: usize = 64;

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
#[deny(clippy::wildcard_enum_match_arm)]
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
        Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(..)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::EqVar(_)
        | Pat::Or(..)
        | Pat::Some(_)
        | Pat::None
        | Pat::Ok(_)
        | Pat::Err(_)
        | Pat::Ctor { .. }
        | Pat::CtorStruct { .. }
        | Pat::Bits(_)
        | Pat::ListEmpty
        | Pat::ListSingle(_)
        | Pat::ListCons { .. } => s.flat(),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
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
#[expect(
    clippy::too_many_lines,
    reason = "one exhaustive match arm per timing class over every builtin"
)]
#[deny(clippy::wildcard_enum_match_arm)]
pub(super) const fn builtin_timing(op: BuiltinOp) -> Timing {
    use BuiltinOp as B;
    use IntWidth as W;
    match op {
        B::IntCast(W::Int, _)
        | B::IntCast(_, W::Int)
        | B::IntWrappingAdd(W::Int)
        | B::IntWrappingSub(W::Int)
        | B::IntCheckedAdd(W::Int)
        | B::IntCheckedSub(W::Int)
        | B::IntSaturatingAdd(W::Int)
        | B::IntSaturatingSub(W::Int)
        | B::StrStartsWith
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
        B::MapEmpty
        | B::SetEmpty
        | B::BytesEmpty
        | B::ListLen
        | B::StrLen
        | B::BytesFromU8
        | B::BytesLen
        | B::BytesFromU256Be
        | B::SpanOf
        | B::IntCast(..)
        | B::IntWrappingAdd(_)
        | B::IntWrappingSub(_)
        | B::IntCheckedAdd(_)
        | B::IntCheckedSub(_)
        | B::IntSaturatingAdd(_)
        | B::IntSaturatingSub(_)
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
        | B::SetContains
        | B::ListConcat
        | B::StrConcat
        | B::BytesConcat => Timing::SecretArgs(&[0, 1]),
        B::ListGet
        | B::ListGetOr
        | B::ListSet
        | B::ListTake
        | B::ListDrop
        | B::StrByteAt
        | B::BytesGet
        | B::BytesGetOr => Timing::SecretArgs(&[1]),
        B::StrSlice | B::BytesSlice => Timing::SecretArgs(&[1, 2]),
        B::MapEntries
        | B::BytesZeros
        | B::ListPush
        | B::ListReverse
        | B::BytesFromList
        | B::BytesToU256Be => Timing::SecretArgs(&[0]),
    }
}

/// Whether `op` in `mode` takes data-dependent time, or traps (`int-overflow`) on
/// data-dependent operands: checked `+`, `-`, `*` at every fixed width, every operation on the
/// unbounded `Int`, and `++` on sequences of data-dependent length.
#[deny(clippy::wildcard_enum_match_arm)]
const fn binary_variable_time(op: BinOp, mode: BinaryMode, scalar_operands: bool) -> bool {
    match mode {
        BinaryMode::Numeric(IntWidth::Int) | BinaryMode::Concat => true,
        BinaryMode::Numeric(
            IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64 | IntWidth::I64
            | IntWidth::U256,
        ) => match op {
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::Shl
            | BinOp::Shr => true,
            BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Concat
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::Implies => false,
        },
        BinaryMode::Float(_) => match op {
            BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::Implies
            | BinOp::Concat => false,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => true,
        },
        BinaryMode::Comparison => !scalar_operands,
        BinaryMode::Logical => false,
    }
}

/// Fixed-size operand whose comparison is data-independent (not the unbounded `Int`).
const fn scalar(ty: &CoreTy) -> bool {
    matches!(
        ty,
        CoreTy::Int(
            IntWidth::U8
                | IntWidth::U16
                | IntWidth::U32
                | IntWidth::U64
                | IntWidth::I64
                | IntWidth::U256
        ) | CoreTy::Bool
            | CoreTy::Unit
    )
}

/// Whether control dependence on a secret is a violation or a flow into the result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FlowMode {
    Disclosure,
    ConstantTime,
}

/// An interprocedural call being analysed: its argument shapes, the provisional result shape
/// that recursive calls on (at most) those shapes read, and the shallowest stack depth whose
/// provisional result the analysis has read so far.
struct Frame {
    name: String,
    args: Vec<Shape>,
    provisional: Shape,
    min_dep: usize,
}

pub(super) struct Flow<'a> {
    core: &'a CoreProgram,
    mode: FlowMode,
    owner: String,
    env: BTreeMap<u32, Shape>,
    stack: Vec<Frame>,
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
                        self.vtime(
                            &format!(
                                "secret-dependent index or length in `{label}` (argument {i})"
                            ),
                            a,
                        )?;
                    }
                }
            }
        }
        Ok(joined)
    }

    /// Shape of `name(args)`. A recursive call is re-analysed on the elementwise join of its
    /// argument shapes with those of the enclosing activation, so every argument shape a
    /// recursion can reach is checked; the result of a self-dependent activation is iterated
    /// to a fixed point.
    fn call_fn(&mut self, name: &str, args: Vec<Shape>) -> Result<Shape, GateFailure> {
        let mut args = args;
        if let Some(idx) = self.stack.iter().rposition(|f| f.name == name) {
            let widened: Vec<Shape> = self.stack[idx]
                .args
                .iter()
                .cloned()
                .zip(args.iter().cloned().chain(std::iter::repeat(Shape::Clean)))
                .map(|(a, b)| a.join(b))
                .collect();
            let activations = self.stack.iter().filter(|f| f.name == name).count();
            let widened: Vec<Shape> = if activations >= MAX_STRUCTURED_ACTIVATIONS {
                widened.iter().map(Shape::flat).collect()
            } else {
                widened
            };
            if widened == self.stack[idx].args {
                let top = self.stack.len() - 1;
                self.stack[top].min_dep = self.stack[top].min_dep.min(idx);
                return Ok(self.stack[idx].provisional.clone());
            }
            args = widened;
        }
        let key = (name.to_owned(), args);
        if let Some(s) = self.summaries.get(&key) {
            return Ok(s.clone());
        }
        let joined = key.1.iter().fold(Shape::Clean, |acc, a| acc.join(a.flat()));
        let Some(f) = self.core.fns.iter().find(|f| f.name == name) else {
            self.vtime(&format!("call of undeclared `{name}`"), &joined)?;
            return Ok(joined);
        };
        let saved_env = std::mem::take(&mut self.env);
        let saved_owner = std::mem::replace(&mut self.owner, format!("fn::{name}"));
        let depth = self.stack.len();
        self.stack.push(Frame {
            name: name.to_owned(),
            args: key.1.clone(),
            provisional: Shape::Clean,
            min_dep: usize::MAX,
        });
        let result = (|| {
            for _ in 0..RECURSION_FIXPOINT_ROUNDS {
                self.env.clear();
                for (p, s) in f.params.iter().zip(&key.1) {
                    self.set(p.id, s.clone());
                }
                self.stack[depth].min_dep = usize::MAX;
                let mut out = Shape::Clean;
                if let Some(req) = &f.requires {
                    let r = self.eval(req)?;
                    self.branch("`requires` precondition", &r)?;
                    out = r.flat();
                }
                let out = out.join(self.eval(&f.body)?);
                let frame = &mut self.stack[depth];
                if frame.min_dep > depth || out == frame.provisional {
                    return Ok(out);
                }
                frame.provisional = frame.provisional.clone().join(out);
            }
            Err(GateFailure::new(
                super::GateId::Q6,
                BlameTarget::Toolchain,
                format!(
                    "secret flow through recursive `{name}` did not reach a fixed point (fail closed)"
                ),
            ))
        })();
        let frame = self.stack.pop();
        self.env = saved_env;
        self.owner = saved_owner;
        let shape = result?;
        let min_dep = frame.map_or(usize::MAX, |f| f.min_dep);
        if min_dep >= depth {
            self.summaries.insert(key, shape.clone());
        } else if let Some(parent) = self.stack.last_mut() {
            parent.min_dep = parent.min_dep.min(min_dep);
        }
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
            (
                CalleeTarget::Builtin(op),
                _,
            )
            | (
                CalleeTarget::Query(_)
                | CalleeTarget::Law(_)
                | CalleeTarget::Grammar { .. }
                | CalleeTarget::Mapping { .. },
                Some(op),
            ) => self.builtin(*op, callee, &shapes),
            (
                CalleeTarget::Query(_)
                | CalleeTarget::Law(_)
                | CalleeTarget::Grammar { .. }
                | CalleeTarget::Mapping { .. },
                None,
            ) => {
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
    #[deny(clippy::wildcard_enum_match_arm)]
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
            Expr::Unary { op, expr, .. } => {
                let v = self.eval(expr)?.flat();
                if *op == UnOp::Neg && !matches!(expr.ty(), CoreTy::Float(_)) {
                    self.vtime("trapping integer negation", &v)?;
                }
                Ok(v)
            }
            Expr::Coerce {
                value,
                src,
                result_ty,
                ..
            } => {
                let v = self.eval(value)?.flat();
                if matches!(src, IntWidth::Int) || matches!(result_ty, CoreTy::Int(IntWidth::Int)) {
                    self.vtime("conversion through the unbounded `Int`", &v)?;
                }
                Ok(v)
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
            Expr::Unconstrained(..)
            | Expr::Unit(..)
            | Expr::Int(..)
            | Expr::BigInt(..)
            | Expr::Float(..)
            | Expr::Bool(..)
            | Expr::Str(..)
            | Expr::Const(..)
            | Expr::Tuple(..)
            | Expr::Some(..)
            | Expr::None(..)
            | Expr::Ok(..)
            | Expr::Err(..)
            | Expr::CtorStruct { .. }
            | Expr::List(..)
            | Expr::ListCons { .. } => self.children(e),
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

/// Binds the typestate pattern `from` of a rule over a state whose payload has shape
/// `payload`, and checks its refutable payload sub-patterns. The variant tag itself is public:
/// a rule can only select a target state through an expression whose secret-dependent
/// branches are violations.
fn bind_state_pat(
    flow: &mut Flow<'_>,
    from: &StatePat,
    payload: &Shape,
    secrets: &BTreeSet<String>,
    found: &mut BTreeSet<String>,
) -> Result<(), GateFailure> {
    let field_shape = |name: &str, found: &mut BTreeSet<String>| {
        if secrets.contains(name) {
            found.insert(name.to_owned());
            Shape::secret(name).join(payload.clone())
        } else {
            payload.clone()
        }
    };
    match from {
        StatePat::Unit(_) => {}
        StatePat::Tuple(_, pats) => {
            for p in pats {
                flow.branch(
                    "refutable typestate payload pattern",
                    &pat_tests(p, payload),
                )?;
                flow.bind(p, payload);
            }
        }
        StatePat::Struct(_, fields) => {
            for f in fields {
                match f {
                    FieldPat::Named(name, p) => {
                        let s = field_shape(name, found);
                        flow.branch("refutable typestate payload pattern", &pat_tests(p, &s))?;
                        flow.bind(p, &s);
                    }
                    FieldPat::Shorthand(v) => {
                        let s = field_shape(v, found);
                        flow.set(v.id, s);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
    }
    Ok(())
}

/// Final shapes of a machine: per tape, and of every typestate payload.
struct MachineShapes {
    tapes: BTreeMap<String, Shape>,
    payload: Shape,
}

/// Constant-time check of every rule of `machine`: the shape analysis of [`machine_flow`], then
/// [`two_run`] on configurations that differ only in `secrets`.
///
/// A violation of the shape analysis is reported with the two runs that show it, when they exist.
/// Names in `secrets` that no declaration carries are left to the caller, which rejects them.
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
    let shapes = match machine_flow(core, m, secrets, found) {
        Ok(shapes) => shapes,
        Err(mut f) => {
            if f.blame == BlameTarget::ImplCode {
                f.detail = match two_run(core, m, secrets, None) {
                    Ok(TwoRun {
                        leak: Some(leak), ..
                    }) => format!("{}; {leak}", f.detail),
                    Ok(runs) => format!(
                        "{}; no diverging pair of runs in {} compared",
                        f.detail, runs.compared
                    ),
                    Err(e) => format!("{}; the two-run probe does not seal: {e}", f.detail),
                };
            }
            return Err(f);
        }
    };
    if !secrets.is_subset(found) {
        return Ok(m.rules.len());
    }
    let runs = two_run(core, m, secrets, Some(&shapes)).map_err(|e| {
        GateFailure::new(
            super::GateId::Q6,
            BlameTarget::Toolchain,
            format!("two-run probe program of `{machine}` does not seal: {e}"),
        )
    })?;
    runs.grade(machine)?;
    Ok(m.rules.len())
}

/// Tape and typestate-payload shapes start from the claim (a tape or payload field named by a
/// secret is secret) and grow with every value a rule writes into them, until no rule changes
/// them; every rule is checked under the final shapes.
fn machine_flow(
    core: &CoreProgram,
    m: &CoreMachine,
    secrets: &BTreeSet<String>,
    found: &mut BTreeSet<String>,
) -> Result<MachineShapes, GateFailure> {
    let mut tapes: BTreeMap<&str, Shape> = m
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
    let mut payload = Shape::Clean;
    for v in &m.states {
        if let VariantKind::Struct(fields) = &v.kind {
            for fd in fields.iter().filter(|fd| secrets.contains(&fd.name)) {
                found.insert(fd.name.clone());
                payload = payload.join(Shape::secret(&fd.name));
            }
        }
    }
    for _ in 0..MACHINE_FIXPOINT_ROUNDS {
        let mut next_tapes = tapes.clone();
        let mut next_payload = payload.clone();
        for r in &m.rules {
            let mut flow = Flow::new(
                core,
                FlowMode::ConstantTime,
                format!("rule::{}::{}", m.name, r.name),
            );
            if let Some(trans) = &r.state_trans {
                bind_state_pat(&mut flow, &trans.from, &payload, secrets, found)?;
            }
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
                    let written = flow.eval(after)?;
                    if let Some(slot) = next_tapes.get_mut(d.tape.as_str()) {
                        *slot = slot.clone().join(written);
                    }
                }
            }
            if let Some(trans) = &r.state_trans {
                next_payload = next_payload.join(flow.eval(&trans.to)?.flat());
            }
            if let Some(ret) = &r.ret_expr {
                flow.eval(ret)?;
            }
        }
        if next_tapes == tapes && next_payload == payload {
            return Ok(MachineShapes {
                tapes: tapes.into_iter().map(|(k, s)| (k.to_owned(), s)).collect(),
                payload,
            });
        }
        tapes = next_tapes;
        payload = next_payload;
    }
    Err(GateFailure::new(
        super::GateId::Q6,
        BlameTarget::Toolchain,
        format!(
            "secret flow through the tapes of `{}` did not reach a fixed point (fail closed)",
            m.name
        ),
    ))
}

/// Prefix of the counter functions inserted at every branch of the probe program.
const SITE: &str = "kayo_ct_site_";
/// Sampled assignments of the tapes per initial typestate.
const PUBLIC_ROWS: usize = 32;
/// Assignments of the secrets compared for one public configuration.
const SECRET_VARIANTS: usize = 8;
/// Configurations probed per machine.
const MAX_FAMILIES: usize = 256;
const SAMPLES_PER_TYPE: usize = 4;
const SAMPLE_DEPTH: usize = 3;
const MAX_ARG_ROWS: usize = 8;

/// Runs that share the initial typestate, the public tapes and the rule calls, and differ only in
/// the secrets.
struct Family {
    core: usize,
    runs: Vec<BTreeMap<String, Val>>,
    script: Vec<(String, Vec<Expr>)>,
    reachability: Reachability,
}

/// What one step shows to an observer who does not know the secrets.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome {
    /// Public part of the configuration after the step, with the fired rule.
    Step(String),
    /// Refusal code.
    Refused(String),
    /// No rule is enabled.
    Disabled,
    /// An evaluation bound ran out, so the step has no outcome.
    Incomplete,
}

/// One step of one run: its outcome and the executed rules, functions, branches and hooks.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Observed {
    outcome: Outcome,
    hits: BTreeMap<String, u32>,
}

impl Observed {
    /// Whether an observer sees equal steps, or `None` when either step has no outcome.
    fn agrees(&self, other: &Self) -> Option<bool> {
        (self.outcome != Outcome::Incomplete && other.outcome != Outcome::Incomplete)
            .then(|| self == other)
    }
}

/// Two runs with equal public inputs that an observer tells apart.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RunLeak {
    reachability: Reachability,
    detail: String,
}

impl std::fmt::Display for RunLeak {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let label = match self.reachability {
            Reachability::Reached => "reachable",
            Reachability::Unreached => "inductive-cex",
        };
        write!(
            f,
            "{label}: {} ({})",
            self.detail,
            self.reachability.describe()
        )
    }
}

/// Counts of [`two_run`]. Only pairs of completed steps are `compared`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct TwoRun {
    compared: usize,
    refused: usize,
    disabled: usize,
    incomplete: usize,
    leak: Option<RunLeak>,
}

impl TwoRun {
    /// Counts one pair of steps and returns whether the observer tells them apart.
    fn record(&mut self, a: &Observed, b: &Observed) -> bool {
        match a.agrees(b) {
            None => self.incomplete += 1,
            Some(false) => return true,
            Some(true) => match a.outcome {
                Outcome::Step(_) => self.compared += 1,
                Outcome::Refused(_) => self.refused += 1,
                Outcome::Disabled => self.disabled += 1,
                Outcome::Incomplete => self.incomplete += 1,
            },
        }
        false
    }

    /// Fails on a leak, and is inconclusive when no pair of completed steps was compared.
    fn grade(&self, machine: &str) -> Result<(), GateFailure> {
        if let Some(leak) = &self.leak {
            return Err(ct_fail(
                CtCanary::BranchOnSecret,
                BlameTarget::ImplCode,
                &format!("two runs of `{machine}` that differ only in secrets diverge: {leak}"),
                leak.detail.clone(),
            ));
        }
        if self.compared == 0 {
            return Err(GateFailure::inconclusive(
                super::GateId::Q6,
                format!(
                    "0 two-run probes compared on `{machine}`: {} refused, {} disabled, {} incomplete",
                    self.refused, self.disabled, self.incomplete
                ),
            ));
        }
        Ok(())
    }
}

/// Executes `m` on families of configurations with equal public inputs and distinct secrets.
///
/// A family is [`Reachability::Reached`] when its public inputs and rule calls come from a run of
/// a `test`: the claim quantifies over the secrets, so every value of a secret is an input of that
/// run. Reached families are probed first. With `shapes`, the public part of the final
/// configuration is compared too; without them, only the executed branches and the outcome are.
fn two_run(
    core: &CoreProgram,
    m: &CoreMachine,
    secrets: &BTreeSet<String>,
    shapes: Option<&MachineShapes>,
) -> Result<TwoRun, String> {
    let prober = Prober::new(core, m, shapes)?;
    let types = TypeGen::new(core);
    let labels = rule_labels(m, &types);
    let mut queue: VecDeque<Family> = VecDeque::new();
    for (tapes, script) in test_runs(core, m) {
        let runs = secret_variants(core, m, secrets, &types, &tapes);
        queue.extend((0..=script.len()).map(|n| Family {
            core: 0,
            runs: runs.clone(),
            script: script[..n].to_vec(),
            reachability: Reachability::Reached,
        }));
    }
    let rows = public_rows(m, &types);
    let sampled: VecDeque<Family> = (0..prober.cores.len())
        .flat_map(|core| rows.iter().map(move |row| (core, row)))
        .map(|(index, row)| Family {
            core: index,
            runs: secret_variants(core, m, secrets, &types, row),
            script: Vec::new(),
            reachability: Reachability::Unreached,
        })
        .collect();
    let mut report = TwoRun::default();
    for mut queue in [queue, sampled] {
        let mut seen = BTreeSet::new();
        let mut families = 0;
        while let Some(family) = queue.pop_front() {
            if family.runs.len() < 2 || families >= MAX_FAMILIES {
                continue;
            }
            families += 1;
            for label in &labels {
                let steps: Vec<(Observed, Option<(String, String)>)> = family
                    .runs
                    .iter()
                    .map(|tapes| prober.step(&family, tapes, label.as_ref()))
                    .collect();
                let mut first = 0;
                for (i, (b, _)) in steps.iter().enumerate().skip(1) {
                    let (a, _) = &steps[first];
                    if a.outcome == Outcome::Incomplete {
                        first = i;
                    }
                    if report.record(a, b) {
                        report.leak = Some(RunLeak {
                            reachability: family.reachability,
                            detail: prober.describe(&family, label.as_ref(), (first, a), (i, b)),
                        });
                        return Ok(report);
                    }
                }
                let Some((_, Some((fired, end)))) = steps.first() else {
                    continue;
                };
                if seen.insert((family.core, end.clone())) {
                    let mut script = family.script.clone();
                    let args = label
                        .as_ref()
                        .map_or_else(Vec::new, |(_, args)| args.clone());
                    script.push((fired.clone(), args));
                    queue.push_back(Family {
                        core: family.core,
                        runs: family.runs.clone(),
                        script,
                        reachability: family.reachability,
                    });
                }
            }
        }
    }
    Ok(report)
}

/// Instrumented copies of a program, one per initial typestate, where every rule is callable.
struct Prober<'a> {
    cores: Vec<(CoreProgram, Arc<CoverageSchema>)>,
    machine: &'a CoreMachine,
    shapes: Option<&'a MachineShapes>,
    sites: Vec<String>,
}

impl<'a> Prober<'a> {
    fn new(
        core: &CoreProgram,
        m: &'a CoreMachine,
        shapes: Option<&'a MachineShapes>,
    ) -> Result<Self, String> {
        let states = (0..m.states.len().max(1)).filter(|&i| {
            i == 0
                || m.states
                    .get(i)
                    .is_some_and(|s| matches!(s.kind, VariantKind::Unit))
        });
        let mut sites = Vec::new();
        let mut cores = Vec::new();
        for state in states {
            sites.clear();
            let sealed = core
                .try_reseal(|d| {
                    d.tests.clear();
                    d.queries.clear();
                    d.decl_modules = DeclModules::default();
                    for f in &mut d.fns {
                        mark_branches(&mut f.body, &format!("fn::{}", f.name), &mut sites);
                    }
                    if let Some(m) = d.machines.iter_mut().find(|x| x.name == m.name) {
                        for r in &mut m.rules {
                            r.has_input_parens = true;
                            let owner = format!("rule::{}::{}", m.name, r.name);
                            rule_exprs(r, &mut |e| mark_branches(e, &owner, &mut sites));
                        }
                        if state != 0 {
                            m.states.swap(0, state);
                        }
                    }
                    d.fns.extend((0..sites.len()).map(|i| FnDecl {
                        name: format!("{SITE}{i}"),
                        origin: FnOrigin::Source,
                        generic_params: Vec::new(),
                        is_transparent: false,
                        is_partial: false,
                        decreases: None,
                        requires: None,
                        params: Vec::new(),
                        ret_ty: TypeExpr::Unit,
                        body: Expr::Unit(CoreTy::Unit),
                    }));
                })
                .map_err(|e| format!("{e:?}"))?;
            let schema = Arc::new(CoverageSchema::from_program(&sealed));
            cores.push((sealed, schema));
        }
        Ok(Self {
            cores,
            machine: m,
            shapes,
            sites,
        })
    }

    /// Runs `family`'s calls and then `label` (`None` = the first enabled automatic rule) on
    /// `tapes`. A completed step also returns the fired rule and its full configuration.
    fn step(
        &self,
        family: &Family,
        tapes: &BTreeMap<String, Val>,
        label: Option<&(String, Vec<Expr>)>,
    ) -> (Observed, Option<(String, String)>) {
        let mut hits = BTreeMap::new();
        let automatic: Vec<(String, Vec<Expr>)>;
        let candidates = if let Some(l) = label {
            std::slice::from_ref(l)
        } else {
            automatic = self
                .machine
                .rules
                .iter()
                .filter(|r| !is_input_rule(r))
                .map(|r| (r.name.clone(), Vec::new()))
                .collect();
            &automatic
        };
        for (rule, args) in candidates {
            let (outcome, coverage) = self.run(family, tapes, rule, args);
            count_hits(&coverage, &mut hits);
            let outcome = match outcome {
                EvalOutcome::Finished(end) => {
                    let seen = Outcome::Step(format!("`{rule}` to {}", self.public_view(&end)));
                    let fired = Some((rule.clone(), format!("{end:?}")));
                    return (
                        Observed {
                            outcome: seen,
                            hits,
                        },
                        fired,
                    );
                }
                EvalOutcome::Refused(code) if code == "input-rule-not-enabled" => continue,
                EvalOutcome::Refused(code) => Outcome::Refused(code),
                EvalOutcome::Incomplete { .. } => Outcome::Incomplete,
            };
            return (Observed { outcome, hits }, None);
        }
        let outcome = Outcome::Disabled;
        (Observed { outcome, hits }, None)
    }

    fn run(
        &self,
        family: &Family,
        tapes: &BTreeMap<String, Val>,
        rule: &str,
        args: &[Expr],
    ) -> (EvalOutcome, RichCaseCoverage) {
        let name = &self.machine.name;
        let trace = CoreTy::Trace(MachineRef::plain(name.clone()));
        let fields = tapes
            .iter()
            .filter_map(|(k, v)| Some((k.clone(), literal(v)?)))
            .collect();
        let init = Expr::MachineInit {
            generic_args: Vec::new(),
            machine: name.clone(),
            fields,
            hook_binds: Vec::new(),
            result_ty: trace.clone(),
        };
        let last = (rule.to_owned(), args.to_vec());
        let body = family.script.iter().chain(std::iter::once(&last)).fold(
            init,
            |base, (method, args)| Expr::MethodCall {
                base: Box::new(base),
                method: method.clone(),
                args: args.clone(),
                result_ty: trace.clone(),
            },
        );
        let (core, schema) = &self.cores[family.core];
        eval_test_with_shared_schema(core, &last_step(name, body), schema, &BTreeMap::new())
    }

    /// Rendering of the parts of a configuration whose shape is clean.
    fn public_view(&self, end: &Val) -> String {
        let (
            Some(shapes),
            Val::Step {
                tapes,
                state,
                event,
                ..
            },
        ) = (self.shapes, end)
        else {
            return "a configuration".to_owned();
        };
        let tapes: Vec<String> = tapes
            .iter()
            .filter_map(|(k, v)| {
                let shape = shapes.tapes.get(k).cloned().unwrap_or_default();
                Some(format!("{k}: {}", clean_part(v, &shape)?))
            })
            .collect();
        let state = match &**state {
            Val::Ctor(_, name, _) | Val::CtorStruct(_, name, _) if shapes.payload.is_secret() => {
                name.clone()
            }
            other => format!("{other:?}"),
        };
        format!("{{{}}} in {state} emitting {event:?}", tapes.join(", "))
    }

    fn describe(
        &self,
        family: &Family,
        label: Option<&(String, Vec<Expr>)>,
        (first, a): (usize, &Observed),
        (second, b): (usize, &Observed),
    ) -> String {
        let calls: Vec<&str> = family.script.iter().map(|(r, _)| r.as_str()).collect();
        let step = label.map_or("the automatic step", |(r, _)| r.as_str());
        let why = if a.outcome == b.outcome {
            a.hits
                .keys()
                .chain(b.hits.keys())
                .find(|k| a.hits.get(*k) != b.hits.get(*k))
                .map_or_else(String::new, |k| {
                    let count = |o: &Observed| o.hits.get(k).copied().unwrap_or(0);
                    let site = k
                        .strip_prefix("fn ")
                        .and_then(|n| n.strip_prefix(SITE))
                        .and_then(|n| n.parse::<usize>().ok())
                        .and_then(|n| self.sites.get(n))
                        .unwrap_or(k);
                    format!("{site} executes {} vs {} time(s)", count(a), count(b))
                })
        } else {
            format!("{:?} vs {:?}", a.outcome, b.outcome)
        };
        format!(
            "after {calls:?}, `{step}` from {:?} vs {:?}: {why}",
            family.runs[first], family.runs[second]
        )
    }
}

fn is_input_rule(r: &RuleDecl) -> bool {
    r.has_input_parens || r.input.is_some()
}

fn last_step(machine: &str, trace: Expr) -> TestDecl {
    TestDecl {
        name: "probe".to_owned(),
        hook_binds: Vec::new(),
        body: Expr::Field {
            base: Box::new(trace),
            field: "last".to_owned(),
            result_ty: CoreTy::Step(MachineRef::plain(machine.to_owned())),
        },
    }
}

fn count_hits(coverage: &RichCaseCoverage, hits: &mut BTreeMap<String, u32>) {
    for (kind, counts) in [
        ("rule matched", &coverage.rule_matched),
        ("rule fired", &coverage.rule_fired),
        ("fn", &coverage.fn_hits),
        ("hook", &coverage.effect_op_hits),
    ] {
        for (k, n) in counts {
            let slot = hits.entry(format!("{kind} {k}")).or_default();
            *slot = slot.saturating_add(*n);
        }
    }
}

fn rule_exprs(r: &mut RuleDecl, f: &mut dyn FnMut(&mut Expr)) {
    for wc in &mut r.where_clauses {
        match wc {
            WhereClause::Requires(e) | WhereClause::Let(_, e) | WhereClause::Emit(e) => f(e),
        }
    }
    if let Some(trans) = &mut r.state_trans {
        f(&mut trans.to);
    }
    r.diffs
        .iter_mut()
        .filter_map(|d| d.after.as_mut())
        .for_each(&mut *f);
    r.ret_expr.iter_mut().for_each(f);
}

/// Inserts a call of a fresh counter function at every conditionally executed subexpression.
fn mark_branches(e: &mut Expr, owner: &str, sites: &mut Vec<String>) {
    for_each_child_mut(e, &mut |c| mark_branches(c, owner, sites));
    let mut mark = |what: &str, branch: &mut Expr| {
        let site = format!("{SITE}{}", sites.len());
        sites.push(format!("{what} of `{owner}`"));
        let result_ty = branch.ty().clone();
        let body = std::mem::replace(branch, Expr::Unit(CoreTy::Unit));
        *branch = Expr::Let {
            pat: Pat::Wild,
            ty: None,
            value: Box::new(Expr::Call {
                generic_args: Vec::new(),
                builtin: None,
                target: CalleeTarget::Fn(site.clone()),
                callee: site,
                args: Vec::new(),
                result_ty: CoreTy::Unit,
            }),
            body: Box::new(body),
            result_ty,
        };
    };
    match e {
        Expr::If {
            then_br, else_br, ..
        } => {
            mark("`if` then-branch", then_br);
            mark("`if` else-branch", else_br);
        }
        Expr::Match { arms, .. } if arms.len() > 1 => {
            for (i, (_, body)) in arms.iter_mut().enumerate() {
                mark(&format!("`match` arm {i}"), body);
            }
        }
        Expr::Binary {
            mode: BinaryMode::Logical,
            rhs,
            ..
        } => mark("short-circuit operand", rhs),
        Expr::ListFold { body, .. } => mark("fold body", body),
        Expr::Quantifier { pred, .. } => mark("quantifier body", pred),
        Expr::Let { body, .. } => mark("`let` body", body),
        _ => {}
    }
}

/// Expression that evaluates to `v`, or `None` for a value without a literal form.
fn literal(v: &Val) -> Option<Expr> {
    let boxed = |v: &Val| literal(v).map(Box::new);
    let all = |vs: &mut dyn Iterator<Item = &Val>| vs.map(literal).collect::<Option<Vec<_>>>();
    let builtin =
        |ns: &str, op: &str, b: BuiltinOp, args: Vec<Expr>, result_ty: CoreTy| Expr::QualCall {
            ns: ns.to_owned(),
            owner: None,
            op: op.to_owned(),
            builtin: Some(b),
            target: QualTarget::Builtin(b),
            args: Some(args),
            result_ty,
        };
    let element = |e: Option<&Expr>| Box::new(e.map_or(CoreTy::Unit, |e| e.ty().clone()));
    Some(match v {
        Val::Unit => Expr::Unit(CoreTy::Unit),
        Val::Bool(b) => Expr::Bool(*b, CoreTy::Bool),
        Val::Int(w, n) => Expr::Int(*n, CoreTy::Int(*w)),
        Val::Z(n) => Expr::BigInt(n.to_string(), CoreTy::Int(IntWidth::Int)),
        Val::U256(n) => Expr::BigInt(
            kayo_native_rt::KayoInt::from_words(n.0).to_string(),
            CoreTy::Int(IntWidth::U256),
        ),
        Val::Str(s) => Expr::Str(s.clone(), CoreTy::Str),
        Val::Some(x) => {
            let x = boxed(x)?;
            let ty = CoreTy::Option(element(Some(&x)));
            Expr::Some(x, ty)
        }
        Val::None => Expr::None(CoreTy::Option(element(None))),
        Val::Ok(x) => {
            let x = boxed(x)?;
            let ty = CoreTy::Result(element(Some(&x)), element(None));
            Expr::Ok(x, ty)
        }
        Val::Err(x) => {
            let x = boxed(x)?;
            let ty = CoreTy::Result(element(None), element(Some(&x)));
            Expr::Err(x, ty)
        }
        Val::Tuple(a, b) => {
            let (a, b) = (boxed(a)?, boxed(b)?);
            let ty = CoreTy::Pair(element(Some(&a)), element(Some(&b)));
            Expr::Tuple(a, b, ty)
        }
        Val::List(xs) => {
            let xs = all(&mut xs.iter())?;
            let ty = CoreTy::List(element(xs.first()));
            Expr::List(xs, ty)
        }
        Val::Bytes(bytes) => {
            let u8_ty = CoreTy::Int(IntWidth::U8);
            let items = bytes
                .iter()
                .map(|b| Expr::Int(i128::from(*b), u8_ty.clone()))
                .collect();
            let list = Expr::List(items, CoreTy::List(Box::new(u8_ty)));
            builtin(
                "Bytes",
                "from_list",
                BuiltinOp::BytesFromList,
                vec![list],
                CoreTy::Bytes,
            )
        }
        Val::Map(entries) => {
            let keys = all(&mut entries.keys())?;
            let values = all(&mut entries.values())?;
            let ty = CoreTy::Map(element(keys.first()), element(values.first()));
            let empty = builtin("Map", "empty", BuiltinOp::MapEmpty, Vec::new(), ty.clone());
            keys.into_iter().zip(values).fold(empty, |map, (k, v)| {
                builtin(
                    "Map",
                    "insert",
                    BuiltinOp::MapInsert,
                    vec![map, k, v],
                    ty.clone(),
                )
            })
        }
        _ => return declared_literal(v),
    })
}

/// [`literal`] of a struct or enum value.
fn declared_literal(v: &Val) -> Option<Expr> {
    let named = |fields: &BTreeMap<String, Val>| {
        fields
            .iter()
            .map(|(k, v)| Some((k.clone(), literal(v)?)))
            .collect::<Option<Vec<_>>>()
    };
    Some(match v {
        Val::Struct(name, fields) => Expr::StructLit {
            name: name.clone(),
            base: None,
            fields: named(fields)?,
            result_ty: CoreTy::Struct(name.clone(), Vec::new()),
        },
        Val::Ctor(name, variant, args) => Expr::QualCall {
            ns: name.clone(),
            owner: Some(CtorOwner::Enum),
            op: variant.clone(),
            builtin: None,
            target: QualTarget::Ctor {
                enum_name: name.clone(),
                owner: CtorOwner::Enum,
                variant: variant.clone(),
            },
            args: if args.is_empty() {
                None
            } else {
                Some(args.iter().map(literal).collect::<Option<Vec<_>>>()?)
            },
            result_ty: CoreTy::Enum(name.clone(), Vec::new()),
        },
        Val::CtorStruct(name, variant, fields) => Expr::CtorStruct {
            enum_name: name.clone(),
            owner: CtorOwner::Enum,
            variant: variant.clone(),
            fields: named(fields)?,
            result_ty: CoreTy::Enum(name.clone(), Vec::new()),
        },
        _ => return None,
    })
}

/// Rendering of the clean parts of `v`, or `None` when all of it is secret.
fn clean_part(v: &Val, shape: &Shape) -> Option<String> {
    match (shape, v) {
        (Shape::Clean, _) => Some(format!("{v:?}")),
        (Shape::Struct(shapes), Val::Struct(_, fields)) => {
            let parts: Vec<String> = fields
                .iter()
                .filter_map(|(k, v)| {
                    let shape = shapes.get(k).cloned().unwrap_or_default();
                    Some(format!("{k}: {}", clean_part(v, &shape)?))
                })
                .collect();
            Some(format!("{{{}}}", parts.join(", ")))
        }
        (Shape::Secret(_) | Shape::Struct(_), _) => None,
    }
}

/// `None` for the automatic step, then every callable rule with sampled public arguments.
fn rule_labels(m: &CoreMachine, types: &TypeGen<'_>) -> Vec<Option<(String, Vec<Expr>)>> {
    let mut labels = Vec::new();
    if m.rules.iter().any(|r| !is_input_rule(r)) {
        labels.push(None);
    }
    for r in m.rules.iter().filter(|r| is_input_rule(r)) {
        let columns: Vec<Vec<Expr>> = r
            .input
            .iter()
            .chain(&r.extra_inputs)
            .map(|(_, ty)| {
                types
                    .samples(ty, SAMPLE_DEPTH, SAMPLES_PER_TYPE)
                    .iter()
                    .filter_map(literal)
                    .collect()
            })
            .collect();
        for args in rows(&columns, MAX_ARG_ROWS) {
            labels.push(Some((r.name.clone(), args)));
        }
    }
    labels
}

/// Up to `cap` rows that take one value of each column: all of them when they fit, else rows that
/// vary every column.
fn rows<T: Clone>(columns: &[Vec<T>], cap: usize) -> Vec<Vec<T>> {
    let total = columns
        .iter()
        .try_fold(1usize, |n, c| n.checked_mul(c.len()))
        .unwrap_or(usize::MAX);
    (0..total.min(cap))
        .map(|row| {
            let mut rest = row;
            columns
                .iter()
                .enumerate()
                .map(|(i, column)| {
                    let n = column.len();
                    let at = if total <= cap {
                        let digit = rest % n;
                        rest /= n;
                        digit
                    } else {
                        (row * (i + 1) + row / n) % n
                    };
                    column[at].clone()
                })
                .collect()
        })
        .collect()
}

fn public_rows(m: &CoreMachine, types: &TypeGen<'_>) -> Vec<BTreeMap<String, Val>> {
    let columns: Vec<Vec<Val>> = m
        .tapes
        .iter()
        .map(|t| {
            let mut values = types.samples(&t.ty, SAMPLE_DEPTH, SAMPLES_PER_TYPE);
            values.retain(|v| literal(v).is_some());
            values
        })
        .collect();
    rows(&columns, PUBLIC_ROWS)
        .into_iter()
        .map(|row| m.tapes.iter().map(|t| t.name.clone()).zip(row).collect())
        .collect()
}

/// Copies of `tapes` with distinct secrets and equal public inputs. A secret takes the sampled
/// values of its type and the public values it can be compared with.
fn secret_variants(
    core: &CoreProgram,
    m: &CoreMachine,
    secrets: &BTreeSet<String>,
    types: &TypeGen<'_>,
    row: &BTreeMap<String, Val>,
) -> Vec<BTreeMap<String, Val>> {
    let mut public: Vec<(TypeExpr, Val)> = Vec::new();
    let mut leaves = 0;
    for t in &m.tapes {
        if let Some(v) = row.get(&t.name) {
            let mut v = v.clone();
            for_each_leaf(
                core,
                &t.ty,
                &t.name,
                &mut v,
                secrets,
                &mut |ty, v, secret| {
                    if secret {
                        leaves += 1;
                    } else {
                        public.push((ty.clone(), v.clone()));
                    }
                },
            );
        }
    }
    let mut out = vec![row.clone()];
    if leaves == 0 {
        return out;
    }
    for spread in 0..leaves.min(2) {
        for pick in 0..SECRET_VARIANTS {
            let mut variant = row.clone();
            let mut leaf = 0;
            for t in &m.tapes {
                let Some(v) = variant.get_mut(&t.name) else {
                    continue;
                };
                for_each_leaf(core, &t.ty, &t.name, v, secrets, &mut |ty, v, secret| {
                    if !secret {
                        return;
                    }
                    let mut values: Vec<Val> = public
                        .iter()
                        .filter(|(other, _)| other == ty)
                        .map(|(_, v)| v.clone())
                        .collect();
                    values.extend(types.samples(ty, SAMPLE_DEPTH, SECRET_VARIANTS));
                    values.retain(|v| literal(v).is_some());
                    if !values.is_empty() {
                        *v = values[(pick + leaf * spread) % values.len()].clone();
                    }
                    leaf += 1;
                });
            }
            if !out.contains(&variant) {
                out.push(variant);
            }
        }
    }
    out
}

/// Visits the outermost secret values and the remaining public leaves of `v`, with the same naming
/// of secrets as [`initial_shape`].
fn for_each_leaf(
    core: &CoreProgram,
    ty: &TypeExpr,
    path: &str,
    v: &mut Val,
    secrets: &BTreeSet<String>,
    f: &mut dyn FnMut(&TypeExpr, &mut Val, bool),
) {
    let name = path.rsplit('.').next().unwrap_or(path);
    if secrets.contains(path) || secrets.contains(name) {
        f(ty, v, true);
        return;
    }
    if let (TypeExpr::Named(sname, _), Val::Struct(_, fields)) = (ty, &mut *v)
        && let Some(s) = core.structs.iter().find(|s| &s.name == sname)
    {
        for fd in &s.fields {
            if let Some(field) = fields.get_mut(&fd.name) {
                let path = format!("{path}.{}", fd.name);
                for_each_leaf(core, &fd.ty, &path, field, secrets, f);
            }
        }
        return;
    }
    f(ty, v, false);
}

fn is_closed(e: &Expr) -> bool {
    match e {
        Expr::Var(..) => return false,
        Expr::MachineInit { hook_binds, .. } if !hook_binds.is_empty() => return false,
        Expr::MachineRun {
            hook_binds,
            handle_arms,
            ..
        } if !hook_binds.is_empty() || !handle_arms.is_empty() => return false,
        _ => {}
    }
    let mut closed = true;
    for_each_child(e, &mut |c| closed &= is_closed(c));
    closed
}

/// Initial tapes and rule calls of one run.
type TestRun = (BTreeMap<String, Val>, Vec<(String, Vec<Expr>)>);

/// The [`TestRun`] of every closed run of `m` in the tests of `core`.
fn test_runs(core: &CoreProgram, m: &CoreMachine) -> Vec<TestRun> {
    fn traces(e: &Expr, ty: &CoreTy, out: &mut Vec<Expr>) {
        if e.ty() == ty && is_closed(e) {
            out.push(e.clone());
        } else {
            for_each_child(e, &mut |c| traces(c, ty, out));
        }
    }
    let trace_ty = CoreTy::Trace(MachineRef::plain(m.name.clone()));
    let mut bodies = Vec::new();
    for t in core.tests.iter().filter(|t| t.hook_binds.is_empty()) {
        traces(&t.body, &trace_ty, &mut bodies);
    }
    let schema = Arc::new(CoverageSchema::from_program(core));
    let mut out = Vec::new();
    for body in bodies {
        let mut script = Vec::new();
        let mut cur = &body;
        while let Expr::MethodCall {
            base, method, args, ..
        } = cur
        {
            script.push((method.clone(), args.clone()));
            cur = base;
        }
        script.reverse();
        let calls = script
            .iter()
            .take_while(|(name, _)| m.rules.iter().any(|r| &r.name == name))
            .count();
        script.truncate(calls);
        let (Expr::MachineInit { fields, .. } | Expr::MachineRun { fields, .. }) = cur else {
            continue;
        };
        let init = Expr::MachineInit {
            generic_args: Vec::new(),
            machine: m.name.clone(),
            fields: fields.clone(),
            hook_binds: Vec::new(),
            result_ty: trace_ty.clone(),
        };
        let test = last_step(&m.name, init);
        if let (EvalOutcome::Finished(Val::Step { tapes, .. }), _) =
            eval_test_with_shared_schema(core, &test, &schema, &BTreeMap::new())
        {
            out.push((tapes, script));
        }
    }
    out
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
    use crate::lang::funnel_v2::FailureKind;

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

    fn machine_claim() -> CtClaim {
        CtClaim {
            machine: Some("Checker".to_owned()),
            ..claim()
        }
    }

    fn checker(extra: &str, tapes: &str, body: &str) -> CoreProgram {
        crate::lang::elaborate_spec(&format!(
            "pub struct Vault {{ key: U64, nonce: U64 }}\n\
             pub transparent fn disclosed(s: Vault) -> U64 {{ s.nonce }}\n\
             {extra}\n\
             pub machine Checker {{\n    tapes {{ {tapes} }}\n{body}\n}}\n"
        ))
        .unwrap_or_else(|e| panic!("{e:?}\n{extra}\n{body}"))
    }

    fn q6_failure(core: &CoreProgram, claim: &CtClaim) -> GateFailure {
        super::super::q6_ct_canaries(core, Some(claim)).expect_err("Q6 must reject")
    }

    #[test]
    fn q6_closes_the_round_two_ct_bypasses() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        let cases: &[(&str, &str, &str, &str, CtCanary)] = &[
            (
                "recursion on a new argument shape",
                "partial fn probe(a: U64, b: U64, n: U8) -> Bool { if (n == 0) { true } else { if (b == 7) { probe(b, a, U8::wrapping_sub(n, 1)) } else { false } } }",
                "key: U64, guess: U64, ok: Bool",
                "    rule check() {\n        key: k,\n        guess: g,\n        ok: _ => probe(k, g, 2),\n    }",
                CtCanary::BranchOnSecret,
            ),
            (
                "typestate payload binder",
                "",
                "key: U64, ok: Bool",
                "    states { Idle, Holding(U64) }\n    rule stash(): Idle -> Holding(k) {\n        key: k,\n    }\n    rule check(): Holding(x) -> Idle {\n        ok: _ => if (x == 0) { true } else { false },\n    }",
                CtCanary::BranchOnSecret,
            ),
            (
                "struct typestate payload binder",
                "",
                "key: U64, ok: Bool",
                "    states { Idle, Holding { v: U64 } }\n    rule stash(): Idle -> Holding { v: k } {\n        key: k,\n    }\n    rule check(): Holding { v } -> Idle {\n        ok: _ => if (v == 0) { true } else { false },\n    }",
                CtCanary::BranchOnSecret,
            ),
            (
                "secret copied into a public tape",
                "",
                "key: U64, guess: U64, ok: Bool",
                "    rule copy() {\n        key: k,\n        guess: _ => k,\n    }\n    rule check() {\n        guess: g,\n        ok: _ => if (g == 0) { true } else { false },\n    }",
                CtCanary::BranchOnSecret,
            ),
            (
                "List::reverse of a secret list",
                "",
                "key: List<U64>, ok: Bool",
                "    rule check() {\n        key: k,\n        ok: _ => List::len(List::reverse(k)) == 0,\n    }",
                CtCanary::VariableTimeOnSecret,
            ),
            (
                "List::concat of a secret list",
                "",
                "key: List<U64>, pad: List<U64>, ok: Bool",
                "    rule check() {\n        key: k,\n        pad: p,\n        ok: _ => List::len(List::concat(p, k)) == 0,\n    }",
                CtCanary::VariableTimeOnSecret,
            ),
            (
                "trapping + on a secret",
                "",
                "key: U64, ok: Bool",
                "    rule check() {\n        key: k,\n        ok: _ => k + 1 == 0,\n    }",
                CtCanary::VariableTimeOnSecret,
            ),
            (
                "trapping - on a secret",
                "",
                "key: U64, ok: Bool",
                "    rule check() {\n        key: k,\n        ok: _ => k - 1 == 0,\n    }",
                CtCanary::VariableTimeOnSecret,
            ),
            (
                "coercion of a secret into Int",
                "",
                "key: U64, ok: Bool",
                "    rule check() {\n        key: k,\n        ok: _ => U64::to_int(k) == 0,\n    }",
                CtCanary::VariableTimeOnSecret,
            ),
        ];
        for (label, extra, tapes, body, canary) in cases {
            let core = checker(extra, tapes, body);
            let f = q6_failure(&core, &machine_claim());
            assert_eq!(f.blame, BlameTarget::ImplCode, "{label}: {f}");
            assert!(f.detail.contains(&format!("{canary:?}")), "{label}: {f}");
            eprintln!("{label:<36} {}", f.detail);
        }
        let controls: &[(&str, &str, &str)] = &[
            (
                "recursion on public arguments",
                "key: U64, guess: U64, ok: Bool",
                "    rule check() {\n        key: k,\n        guess: g,\n        ok: _ => (U64::wrapping_add(g, 1) == 0) == (k == g),\n    }",
            ),
            (
                "public typestate payload",
                "key: U64, guess: U64, ok: Bool",
                "    states { Idle, Holding(U64) }\n    rule stash(): Idle -> Holding(g) {\n        guess: g,\n    }\n    rule check(): Holding(x) -> Idle {\n        key: k,\n        ok: _ => if (x == 0) { k == 0 } else { false },\n    }",
            ),
        ];
        for (label, tapes, body) in controls {
            let core = checker("", tapes, body);
            let r = super::super::q6_ct_canaries(&core, Some(&machine_claim()));
            assert!(r.is_ok(), "{label}: {r:?}");
        }
    }

    #[test]
    fn q6_rejects_a_claim_without_machine_or_without_a_z3_proof() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        let core = checker(
            "",
            "key: U64, ok: Bool",
            "    rule check() {\n        key: k,\n        ok: _ => k == 0,\n    }",
        );
        assert!(super::super::q6_ct_canaries(&core, Some(&machine_claim())).is_ok());
        let f = q6_failure(&core, &claim());
        assert!(f.detail.contains("names no machine"), "{f}");
        let outside = crate::lang::elaborate_spec(
            "pub struct Vault { key: U64, nonce: U64 }\n\
             pub transparent fn disclosed(s: Vault) -> U64 { U64::clz(s.nonce) }\n\
             pub machine Checker {\n    tapes { key: U64, ok: Bool }\n    rule check() {\n        key: k,\n        ok: _ => k == 0,\n    }\n}\n",
        )
        .expect("source");
        let f = q6_failure(&outside, &machine_claim());
        assert!(f.detail.contains("did not prove"), "{f}");
    }

    fn two_run_of(core: &CoreProgram, shapes: Option<&MachineShapes>) -> TwoRun {
        let m = core.machines.iter().find(|m| m.name == "Checker");
        two_run(core, m.expect("Checker"), &claim().secrets, shapes).expect("probe program")
    }

    const BRANCH: &str = "    rule check() {\n        key: k,\n        guess: g,\n        ok: _ => if (k == g) { true } else { false },\n    }";
    const EQUALITY: &str =
        "    rule check() {\n        key: k,\n        guess: g,\n        ok: _ => k == g,\n    }";
    const TAPES: &str = "key: U64, guess: U64, ok: Bool";

    #[test]
    fn two_runs_catch_a_secret_dependent_branch_and_label_its_reachability() {
        let unreached = checker("", TAPES, BRANCH);
        let reached = checker(
            "test t { Checker::init({ key: 1, guess: 77, ok: false }).check() }",
            TAPES,
            BRANCH,
        );
        for (core, reachability, label) in [
            (unreached, Reachability::Unreached, "inductive-cex: "),
            (reached, Reachability::Reached, "reachable: "),
        ] {
            let report = two_run_of(&core, None);
            let leak = report
                .leak
                .clone()
                .expect("the runs take different branches");
            assert_eq!(leak.reachability, reachability, "{leak}");
            assert!(
                leak.detail.contains("-branch of `rule::Checker::check`"),
                "{leak}"
            );
            assert!(leak.to_string().starts_with(label), "{leak}");
            let graded = report.grade("Checker").expect_err("a leak fails");
            assert_eq!(graded.kind, FailureKind::Violation, "{graded}");
            assert!(graded.detail.contains(label), "{graded}");
            if crate::lang::prove::z3_available() {
                let f = q6_failure(&core, &machine_claim());
                assert!(f.detail.contains(label), "{f}");
            }
        }
    }

    #[test]
    fn two_runs_catch_leaks_through_automatic_dispatch_and_loops() {
        for (what, tapes, body) in [
            (
                "dispatch",
                TAPES,
                "    rule hit { key: k, guess: g, ok: _ => true } where { requires k == g; }\n    rule miss { key: k, ok: _ => false }",
            ),
            (
                "fold length",
                "key: List<U64>, ok: Bool",
                "    rule check() {\n        key: k,\n        ok: _ => List::fold(k, true, |acc, x| x == 0),\n    }",
            ),
        ] {
            let report = two_run_of(&checker("", tapes, body), None);
            assert!(report.leak.is_some(), "{what}: {report:?}");
        }
    }

    #[test]
    fn two_runs_of_a_constant_time_rule_agree() {
        let core = checker("", TAPES, EQUALITY);
        let m = &core.machines[0];
        let shapes =
            machine_flow(&core, m, &claim().secrets, &mut BTreeSet::new()).expect("shapes");
        let report = two_run_of(&core, Some(&shapes));
        assert_eq!(report.leak, None);
        assert!(report.compared > 0, "{report:?}");
        assert!(report.grade("Checker").is_ok());
    }

    #[test]
    fn steps_without_an_outcome_are_never_compared() {
        let step = |outcome| Observed {
            outcome,
            hits: BTreeMap::new(),
        };
        let done = step(Outcome::Step("s".to_owned()));
        let incomplete = step(Outcome::Incomplete);
        assert_eq!(incomplete.agrees(&incomplete), None);
        assert_eq!(done.agrees(&incomplete), None);
        assert_eq!(done.agrees(&done), Some(true));
        let refused = step(Outcome::Refused("trap".to_owned()));
        let disabled = step(Outcome::Disabled);
        let mut report = TwoRun::default();
        for o in [&incomplete, &refused, &disabled] {
            assert!(!report.record(o, o));
        }
        for r in [TwoRun::default(), report] {
            let f = r.grade("M").expect_err("nothing was compared");
            assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");
            assert!(f.detail.contains("0 two-run probes compared"), "{f}");
        }
    }

    #[test]
    fn q6_is_inconclusive_when_no_pair_of_runs_is_compared() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        for (what, tapes, body) in [
            (
                "no secret input",
                "guess: U64, ok: Bool",
                "    rule check() {\n        guess: g,\n        ok: _ => g == 0,\n    }",
            ),
            (
                "no enabled rule",
                TAPES,
                "    rule check() {\n        key: k,\n        guess: g,\n        ok: _ => k == g,\n    } where {\n        requires false;\n    }",
            ),
        ] {
            let f = q6_failure(&checker("", tapes, body), &machine_claim());
            assert_eq!(f.kind, FailureKind::Inconclusive, "{what}: {f}");
        }
    }

    #[test]
    fn variable_time_list_and_unbounded_ops_are_classified() {
        assert_eq!(
            builtin_timing(BuiltinOp::ListReverse),
            Timing::SecretArgs(&[0])
        );
        assert_eq!(
            builtin_timing(BuiltinOp::ListConcat),
            Timing::SecretArgs(&[0, 1])
        );
        assert_eq!(
            builtin_timing(BuiltinOp::StrConcat),
            Timing::SecretArgs(&[0, 1])
        );
        assert_eq!(
            builtin_timing(BuiltinOp::ListPush),
            Timing::SecretArgs(&[0])
        );
        assert_eq!(
            builtin_timing(BuiltinOp::IntCast(IntWidth::U64, IntWidth::Int)),
            Timing::Variable
        );
        assert_eq!(
            builtin_timing(BuiltinOp::IntCast(IntWidth::U64, IntWidth::U8)),
            Timing::Constant
        );
        assert_eq!(
            builtin_timing(BuiltinOp::IntWrappingAdd(IntWidth::Int)),
            Timing::Variable
        );
        assert!(binary_variable_time(
            BinOp::Add,
            BinaryMode::Numeric(IntWidth::U64),
            true
        ));
        assert!(binary_variable_time(
            BinOp::Concat,
            BinaryMode::Concat,
            false
        ));
        assert!(!binary_variable_time(
            BinOp::BitXor,
            BinaryMode::Numeric(IntWidth::U64),
            true
        ));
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
