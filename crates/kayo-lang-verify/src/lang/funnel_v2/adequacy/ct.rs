//! Shape-based secret-flow analysis behind the `Q6` constant-time canaries.
//!
//! A [`Shape`] tracks which declared secrets a value may depend on, part by part for structs,
//! enums and containers, so that destructuring, nested fields, and interprocedural calls keep
//! their precision. In
//! [`FlowMode::ConstantTime`] every secret-dependent branch or variable-time primitive is a
//! violation; in [`FlowMode::Disclosure`] control dependence flows into the result instead.
//!
//! [`two_run`] complements the static analysis with executions: runs that share every public input
//! and differ only in secrets must take the same branches and end in the same public outcome.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::sync::Arc;

use super::super::smt::{Encoder, SatAnswer, check_sat_values};
use super::{BlameTarget, CtCanary, CtClaim, DisclosureFailure, GateFailure, ct_fail};
use crate::lang::ast::{BinOp, DeclModules, UnOp};
use crate::lang::backend::lean::meta::Reachability;
use crate::lang::builtin::BuiltinOp;
use crate::lang::core_eval::{TypeGen, eval_fn_with_coverage, eval_test_with_shared_schema};
use crate::lang::core_ir::{
    BinaryMode, BitField, CalleeTarget, CoreMachine, CoreProgram, CoreTy, CtorOwner, Expr,
    FieldDecl, FieldPat, FnDecl, FnOrigin, IntWidth, MachineRef, Pat, QualTarget, QueryClause, RuleDecl,
    StatePat, TestDecl, TypeExpr, VarId, VariantDecl, VariantKind, WhereClause, for_each_child,
    for_each_child_mut,
};
use crate::lang::coverage::{CoverageSchema, RichCaseCoverage};
use crate::lang::resolve::member_type;
use crate::lang::val::{CtorStructVal, CtorVal, EvalOutcome, StepVal, StructVal, Val};

const MAX_SHAPE_DEPTH: usize = 8;
const FOLD_FIXPOINT_ROUNDS: usize = 64;
const RECURSION_FIXPOINT_ROUNDS: usize = 64;
/// Activations of one function analysed with structured argument shapes before they are
/// flattened, so that widening terminates.
const MAX_STRUCTURED_ACTIVATIONS: usize = 4;
const MACHINE_FIXPOINT_ROUNDS: usize = 64;

/// Part of a list shape that covers every element.
const ELEMENT: &str = "[]";
/// Part of a map or set shape that covers every key.
const KEY: &str = "[key]";
/// Part of a map shape that covers every value.
const VALUE: &str = "[value]";

/// Secrets a value may depend on.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Shape {
    #[default]
    Clean,
    Secret(BTreeSet<String>),
    /// A value whose constructor and length are public, with the shape of each part: a struct
    /// field by name, an enum payload by `Variant.field` or `Variant.index`.
    Parts(BTreeMap<String, Shape>),
}

impl Shape {
    fn secret(origin: &str) -> Self {
        Self::Secret(BTreeSet::from([origin.to_owned()]))
    }

    /// Shape of a constructor over `parts`, flattened when it nests too deep.
    fn parts<K: Into<String>>(parts: impl IntoIterator<Item = (K, Self)>) -> Self {
        let parts: BTreeMap<String, Self> = parts.into_iter().map(|(k, s)| (k.into(), s)).collect();
        if parts.values().any(Self::is_secret) {
            Self::Parts(parts).capped()
        } else {
            Self::Clean
        }
    }

    fn depth(&self) -> usize {
        match self {
            Self::Clean | Self::Secret(_) => 0,
            Self::Parts(m) => 1 + m.values().map(Self::depth).max().unwrap_or(0),
        }
    }

    fn capped(self) -> Self {
        if self.depth() > MAX_SHAPE_DEPTH {
            self.flat()
        } else {
            self
        }
    }

    pub(super) fn origins(&self) -> BTreeSet<String> {
        match self {
            Self::Clean => BTreeSet::new(),
            Self::Secret(s) => s.clone(),
            Self::Parts(m) => m.values().flat_map(Self::origins).collect(),
        }
    }

    fn is_secret(&self) -> bool {
        match self {
            Self::Clean => false,
            Self::Secret(s) => !s.is_empty(),
            Self::Parts(m) => m.values().any(Self::is_secret),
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

    /// Shape of field `f`; a field without its own shape depends on every secret of the value.
    fn field(&self, f: &str) -> Self {
        match self {
            Self::Parts(m) => m.get(f).cloned().unwrap_or_else(|| self.flat()),
            other => other.clone(),
        }
    }

    /// Shape of a constructor payload; the value never takes a constructor without a shape.
    fn part(&self, p: &str) -> Self {
        match self {
            Self::Parts(m) => m.get(p).cloned().unwrap_or_default(),
            other => other.clone(),
        }
    }

    /// Shape of the constructor and the length.
    fn tag(&self) -> Self {
        match self {
            Self::Secret(_) => self.clone(),
            Self::Clean | Self::Parts(_) => Self::Clean,
        }
    }

    /// Shape of what a lookup or traversal of a collection depends on: its length and keys.
    fn layout(&self) -> Self {
        match self {
            Self::Parts(m) if m.contains_key(ELEMENT) => Self::Clean,
            Self::Parts(m) if m.contains_key(KEY) => m[KEY].flat(),
            other => other.flat(),
        }
    }

    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Clean, x) | (x, Self::Clean) => x,
            (Self::Parts(mut a), Self::Parts(b)) => {
                for (k, v) in b {
                    let mine = a.remove(&k).unwrap_or_default();
                    a.insert(k, mine.join(v));
                }
                Self::Parts(a)
            }
            (a, b) => {
                let mut o = a.origins();
                o.extend(b.origins());
                Self::Secret(o)
            }
        }
    }
}

/// Named field types of `name`: struct fields, enum payloads, or machine tapes and payloads.
/// An unnamed payload has no field name.
fn members<'a>(core: &'a CoreProgram, name: &str) -> Vec<(Option<&'a str>, &'a TypeExpr)> {
    if let Some(s) = core.structs.iter().find(|s| s.name == name) {
        return s
            .fields
            .iter()
            .map(|f| (Some(f.name.as_str()), &f.ty))
            .collect();
    }
    let machine = core.machines.iter().find(|m| m.name == name);
    let variants = core
        .enums
        .iter()
        .find(|e| e.name == name)
        .map(|e| &e.variants)
        .or_else(|| machine.map(|m| &m.states));
    let mut out = Vec::new();
    for v in variants.into_iter().flatten() {
        match &v.kind {
            VariantKind::Unit => {}
            VariantKind::Tuple(tys) => out.extend(tys.iter().map(|ty| (None, ty))),
            VariantKind::Struct(fields) => {
                out.extend(fields.iter().map(|f| (Some(f.name.as_str()), &f.ty)));
            }
        }
    }
    if let Some(m) = machine {
        out.extend(m.tapes.iter().map(|t| (Some(t.name.as_str()), &t.ty)));
        out.extend(m.emits.iter().map(|ty| (None, ty)));
    }
    out
}

/// Secrets whose last path segment names a field that a value of type `ty` can contain.
fn reachable_secrets(
    core: &CoreProgram,
    ty: &TypeExpr,
    secrets: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut stack = vec![ty];
    while let Some(ty) = stack.pop() {
        match ty {
            TypeExpr::Option(t)
            | TypeExpr::List(t)
            | TypeExpr::Set(t)
            | TypeExpr::Trace(t)
            | TypeExpr::Pool(t)
            | TypeExpr::MachineStates(t, _) => stack.push(t),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                stack.extend([&**a, &**b]);
            }
            TypeExpr::Named(name, args) => {
                stack.extend(args);
                if !seen.insert(name.as_str()) {
                    continue;
                }
                for (field, ty) in members(core, name) {
                    stack.push(ty);
                    out.extend(
                        secrets
                            .iter()
                            .filter(|s| field.is_some() && s.rsplit('.').next() == field)
                            .cloned(),
                    );
                }
            }
            _ => {}
        }
    }
    out
}

/// Secret that names the field `name` at `path`, by bare name or dotted path.
fn secret_name<'s>(secrets: &'s BTreeSet<String>, path: &str, name: &str) -> Option<&'s String> {
    secrets.get(path).or_else(|| secrets.get(name))
}

fn field_path(path: &str, field: &str) -> String {
    if path.is_empty() {
        field.to_owned()
    } else {
        format!("{path}.{field}")
    }
}

/// Initial shape of a value of type `ty` whose path is `path`: a field named by a secret (bare
/// name or dotted path) is secret in every struct, enum payload and container that holds it.
/// A recursive type is secret as a whole when it can contain such a field.
pub(super) fn initial_shape(
    core: &CoreProgram,
    ty: &TypeExpr,
    path: &str,
    secrets: &BTreeSet<String>,
    found: &mut BTreeSet<String>,
) -> Shape {
    InitialShape {
        core,
        secrets,
        found,
        open: Vec::new(),
    }
    .of(ty, path)
}

struct InitialShape<'a> {
    core: &'a CoreProgram,
    secrets: &'a BTreeSet<String>,
    found: &'a mut BTreeSet<String>,
    /// Named types being expanded.
    open: Vec<String>,
}

impl InitialShape<'_> {
    fn named(&mut self, name: &str, ty: &TypeExpr, path: &str) -> Shape {
        let path = field_path(path, name);
        if let Some(hit) = secret_name(self.secrets, &path, name) {
            self.found.insert(hit.clone());
            Shape::secret(hit)
        } else {
            self.of(ty, &path)
        }
    }

    fn of(&mut self, ty: &TypeExpr, path: &str) -> Shape {
        let reachable = reachable_secrets(self.core, ty, self.secrets);
        if reachable.is_empty() {
            return Shape::Clean;
        }
        match ty.unrestricted() {
            TypeExpr::Option(t) => Shape::parts([("Some", self.of(t, path))]),
            TypeExpr::Result(t, e) => {
                Shape::parts([("Ok", self.of(t, path)), ("Err", self.of(e, path))])
            }
            TypeExpr::Tuple(a, b, _) => {
                Shape::parts([("0", self.of(a, path)), ("1", self.of(b, path))])
            }
            TypeExpr::List(t) => Shape::parts([(ELEMENT, self.of(t, path))]),
            TypeExpr::Set(t) => Shape::parts([(KEY, self.of(t, path))]),
            TypeExpr::Map(k, v) => {
                Shape::parts([(KEY, self.of(k, path)), (VALUE, self.of(v, path))])
            }
            TypeExpr::Trace(m) => {
                let step = Shape::parts([("tapes", self.of(m, path))]);
                Shape::parts([("last", step)])
            }
            TypeExpr::Named(name, args) if !self.open.contains(name) => {
                self.open.push(name.clone());
                let shape = self.declared(name, args, path);
                self.open.pop();
                shape
            }
            _ => {
                self.found
                    .extend(reachable.iter().filter(|s| !s.contains('.')).cloned());
                Shape::Secret(reachable)
            }
        }
    }

    fn declared(&mut self, name: &str, args: &[TypeExpr], path: &str) -> Shape {
        let core = self.core;
        if let Some(s) = core.structs.iter().find(|s| s.name == name) {
            let params = s.generic_param_names();
            let fields = s.fields.iter().map(|f| {
                let ty = member_type(&f.ty, &params, args);
                (f.name.clone(), self.named(&f.name, &ty, path))
            });
            return Shape::parts(fields.collect::<Vec<_>>());
        }
        if let Some(e) = core.enums.iter().find(|e| e.name == name) {
            return self.variants(&e.variants, &e.generic_param_names(), args, path);
        }
        let Some(m) = core.machines.iter().find(|m| m.name == name) else {
            return Shape::Clean;
        };
        let mut parts: Vec<(String, Shape)> = m
            .tapes
            .iter()
            .map(|t| (t.name.clone(), self.named(&t.name, &t.ty, path)))
            .collect();
        parts.push((
            "__state".to_owned(),
            self.variants(&m.states, &[], &[], path),
        ));
        if let Some(event) = &m.emits {
            parts.push(("__event".to_owned(), self.of(event, path)));
        }
        Shape::parts(parts)
    }

    fn variants(
        &mut self,
        variants: &[VariantDecl],
        params: &[String],
        args: &[TypeExpr],
        path: &str,
    ) -> Shape {
        let mut parts = Vec::new();
        for v in variants {
            match &v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(tys) => {
                    for (i, ty) in tys.iter().enumerate() {
                        let ty = member_type(ty, params, args);
                        parts.push((format!("{}.{i}", v.name), self.of(&ty, path)));
                    }
                }
                VariantKind::Struct(fields) => {
                    for f in fields {
                        let ty = member_type(&f.ty, params, args);
                        let shape = self.named(&f.name, &ty, path);
                        parts.push((format!("{}.{}", v.name, f.name), shape));
                    }
                }
            }
        }
        Shape::parts(parts)
    }
}

/// Shape of the declared tape or rule input `name`.
fn declared_shape(
    core: &CoreProgram,
    name: &str,
    ty: &TypeExpr,
    secrets: &BTreeSet<String>,
    found: &mut BTreeSet<String>,
) -> Shape {
    if secrets.contains(name) {
        found.insert(name.to_owned());
        Shape::secret(name)
    } else {
        initial_shape(core, ty, name, secrets, found)
    }
}

fn field_binders(fields: &[FieldPat], out: &mut Vec<u32>) {
    for f in fields {
        match f {
            FieldPat::Named(_, p) => binders(p, out),
            FieldPat::Shorthand(v) => out.push(v.id),
            FieldPat::Rest => {}
        }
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
            field_binders(fields, out);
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

fn state_binders(p: &StatePat, out: &mut Vec<u32>) {
    match p {
        StatePat::Unit(_) => {}
        StatePat::Tuple(_, pats) => pats.iter().for_each(|p| binders(p, out)),
        StatePat::Struct(_, fields) => field_binders(fields, out),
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
        | B::FloatCast(..)
        | B::SyntaxArenaNodeKind
        | B::SyntaxArenaChildren
        | B::SyntaxArenaLeafText
        | B::SyntaxArenaSource => Timing::Variable,
        B::MapEmpty
        | B::SetEmpty
        | B::BytesEmpty
        | B::ListLen
        | B::StrLen
        | B::BytesFromU8
        | B::BytesLen
        | B::BytesFromU256Be
        | B::SpanOf
        | B::SyntaxArenaRoot
        | B::SyntaxArenaNodeCount
        | B::SyntaxArenaNodeIsLeaf
        | B::SyntaxArenaNodeSpan
        | B::SyntaxArenaChildCount
        | B::SyntaxArenaChildAt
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
            IntWidth::U8
            | IntWidth::U16
            | IntWidth::U32
            | IntWidth::U64
            | IntWidth::I64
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
    /// Join of the values that `?` returns early from the current function.
    early_return: Shape,
    /// Secrets that conditions evaluated so far in the current function depend on. Always clean in
    /// [`FlowMode::ConstantTime`], where such a condition is a violation.
    control: Shape,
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
            early_return: Shape::Clean,
            control: Shape::Clean,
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

    pub(super) fn branch(&mut self, what: &str, s: &Shape) -> Result<(), GateFailure> {
        self.violation(CtCanary::BranchOnSecret, what, s)?;
        self.control = std::mem::take(&mut self.control).join(s.flat());
        Ok(())
    }

    /// An observer sees the value, so a secret in it is a violation.
    fn leak(&self, what: &str, s: &Shape) -> Result<(), GateFailure> {
        self.violation(CtCanary::BranchOnSecret, what, s)
    }

    fn vtime(&self, what: &str, s: &Shape) -> Result<(), GateFailure> {
        self.violation(CtCanary::VariableTimeOnSecret, what, s)
    }

    /// Shape of a variable in scope.
    ///
    /// # Errors
    /// Fails for a variable that the analysis did not bind, since its secrets are unknown.
    fn lookup(&self, v: &VarId) -> Result<Shape, GateFailure> {
        self.env.get(&v.id).cloned().ok_or_else(|| {
            GateFailure::new(
                super::GateId::Q6,
                BlameTarget::Toolchain,
                format!(
                    "variable `{v}` of `{}` has no secret-flow shape (fail closed)",
                    self.owner
                ),
            )
        })
    }

    fn bind_fields(&mut self, fields: &[FieldPat], shape: impl Fn(&str) -> Shape) {
        for f in fields {
            match f {
                FieldPat::Named(name, sub) => self.bind(sub, &shape(name)),
                FieldPat::Shorthand(v) => self.set(v.id, shape(v)),
                FieldPat::Rest => {}
            }
        }
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    pub(super) fn bind(&mut self, p: &Pat, s: &Shape) {
        match p {
            Pat::Bind(v) => self.set(v.id, s.clone()),
            Pat::At(v, inner) => {
                self.set(v.id, s.clone());
                self.bind(inner, s);
            }
            Pat::Struct { fields, .. } => self.bind_fields(fields, |f| s.field(f)),
            Pat::CtorStruct {
                variant, fields, ..
            } => self.bind_fields(fields, |f| s.part(&format!("{variant}.{f}"))),
            Pat::Ctor { variant, args, .. } => {
                for (i, a) in args.iter().enumerate() {
                    self.bind(a, &s.part(&format!("{variant}.{i}")));
                }
            }
            Pat::Some(i) => self.bind(i, &s.part("Some")),
            Pat::Ok(i) => self.bind(i, &s.part("Ok")),
            Pat::Err(i) => self.bind(i, &s.part("Err")),
            Pat::Tuple(a, b) => {
                self.bind(a, &s.field("0"));
                self.bind(b, &s.field("1"));
            }
            Pat::ListSingle(i) => self.bind(i, &s.field(ELEMENT)),
            Pat::ListCons { head, tail } => {
                self.bind(head, &s.field(ELEMENT));
                self.bind(tail, s);
            }
            Pat::Or(a, b) => {
                self.bind(a, s);
                let mut ids = Vec::new();
                binders(a, &mut ids);
                let left: Vec<(u32, Shape)> = ids
                    .into_iter()
                    .filter_map(|id| Some((id, self.env.get(&id)?.clone())))
                    .collect();
                self.bind(b, s);
                for (id, shape) in left {
                    let right = self.env.remove(&id).unwrap_or_default();
                    self.set(id, right.join(shape));
                }
            }
            Pat::Bits(_) => {
                let mut ids = Vec::new();
                binders(p, &mut ids);
                for id in ids {
                    self.set(id, s.flat());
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

    fn field_tests(
        &self,
        fields: &[FieldPat],
        shape: impl Fn(&str) -> Shape,
    ) -> Result<Shape, GateFailure> {
        let mut out = Shape::Clean;
        for f in fields {
            if let FieldPat::Named(name, sub) = f {
                out = out.join(self.tests(sub, &shape(name))?);
            }
        }
        Ok(out)
    }

    /// Secrets that decide whether the value `s` matches `p`, whose variables are bound.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn tests(&self, p: &Pat, s: &Shape) -> Result<Shape, GateFailure> {
        let payload = |part: &str, inner: &Pat| -> Result<Shape, GateFailure> {
            Ok(s.tag().join(self.tests(inner, &s.part(part))?))
        };
        let tested = match p {
            Pat::Wild | Pat::Bind(_) => Shape::Clean,
            Pat::At(_, inner) => self.tests(inner, s)?,
            Pat::Struct { fields, .. } => self.field_tests(fields, |f| s.field(f))?,
            Pat::CtorStruct {
                variant, fields, ..
            } => s
                .tag()
                .join(self.field_tests(fields, |f| s.part(&format!("{variant}.{f}")))?),
            Pat::Ctor { variant, args, .. } => {
                let mut out = s.tag();
                for (i, a) in args.iter().enumerate() {
                    out = out.join(self.tests(a, &s.part(&format!("{variant}.{i}")))?);
                }
                out
            }
            Pat::Some(i) => payload("Some", i)?,
            Pat::Ok(i) => payload("Ok", i)?,
            Pat::Err(i) => payload("Err", i)?,
            Pat::Tuple(a, b) => self
                .tests(a, &s.field("0"))?
                .join(self.tests(b, &s.field("1"))?),
            Pat::None | Pat::ListEmpty => s.tag(),
            Pat::ListSingle(i) => s.tag().join(self.tests(i, &s.field(ELEMENT))?),
            Pat::ListCons { head, tail } => s
                .tag()
                .join(self.tests(head, &s.field(ELEMENT))?)
                .join(self.tests(tail, s)?),
            Pat::Or(a, b) => self.tests(a, s)?.join(self.tests(b, s)?),
            Pat::EqVar(v) => s.flat().join(self.lookup(v)?.flat()),
            Pat::Int(_)
            | Pat::BigZ(_)
            | Pat::U256(_)
            | Pat::Float(..)
            | Pat::Bool(_)
            | Pat::Str(_)
            | Pat::Bits(_) => s.flat(),
        };
        Ok(tested.flat())
    }

    /// Binds `p` to a value of shape `s`; a match that a secret decides is a violation.
    fn bind_tested(&mut self, what: &str, p: &Pat, s: &Shape) -> Result<Shape, GateFailure> {
        self.bind(p, s);
        let tested = self.tests(p, s)?;
        self.branch(what, &tested)?;
        Ok(tested)
    }

    fn builtin(&self, op: BuiltinOp, label: &str, args: &[Shape]) -> Result<Shape, GateFailure> {
        let joined = args.iter().fold(Shape::Clean, |acc, a| acc.join(a.flat()));
        match builtin_timing(op) {
            Timing::Constant => {}
            Timing::Variable => self.vtime(&format!("variable-time builtin `{label}`"), &joined)?,
            Timing::SecretArgs(positions) => {
                for &i in positions {
                    if let Some(a) = args.get(i) {
                        let a = &if i == 0 { a.layout() } else { a.flat() };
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
        match (op, args) {
            (BuiltinOp::ListLen, [list]) => Ok(list.tag()),
            _ => Ok(joined),
        }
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
        let saved_early = std::mem::take(&mut self.early_return);
        let saved_control = std::mem::take(&mut self.control);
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
                self.early_return = Shape::Clean;
                self.control = Shape::Clean;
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
                let out = out
                    .join(self.eval(&f.body)?)
                    .join(std::mem::take(&mut self.early_return));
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
        self.early_return = saved_early;
        self.control = saved_control;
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
        let mut tested = Shape::Clean;
        for (p, _) in arms {
            self.bind(p, &s);
            if arms.len() > 1 {
                tested = tested.join(self.tests(p, &s)?);
            }
        }
        self.branch("`match`", &tested)?;
        let mut out = tested;
        for (_, body) in arms {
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
            (CalleeTarget::Builtin(op), _)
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
            (QualTarget::Ctor { variant, .. }, None) => Ok(Shape::parts(
                shapes
                    .into_iter()
                    .enumerate()
                    .map(|(i, s)| (format!("{variant}.{i}"), s)),
            )),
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
        let l = self.eval(list)?;
        self.branch("fold over a secret-length list", &l.tag())?;
        let mut acc = self.eval(init)?;
        self.set(elem_var, l.field(ELEMENT));
        for _ in 0..FOLD_FIXPOINT_ROUNDS {
            self.set(acc_var, acc.clone());
            let next = acc.clone().join(self.eval(body)?);
            if next == acc {
                return Ok(acc.join(l.tag()));
            }
            acc = next;
        }
        Err(GateFailure::inconclusive(
            super::GateId::Q6,
            format!(
                "secret flow through a fold in `{}` did not reach a fixed point in {FOLD_FIXPOINT_ROUNDS} rounds",
                self.owner
            ),
        ))
    }

    fn eval_temporal(
        &mut self,
        trace: &Expr,
        vars: [&VarId; 3],
        clauses: &[QueryClause],
        branches: [&Expr; 2],
    ) -> Result<Shape, GateFailure> {
        let t = self.eval(trace)?.flat();
        self.branch("temporal match", &t)?;
        for v in vars {
            self.set(v.id, t.clone());
        }
        let mut out = t.clone();
        for c in clauses {
            let tested = match c {
                QueryClause::Requires(e) => self.eval(e)?.flat(),
                QueryClause::Let(p, e) => {
                    let s = self.eval(e)?;
                    self.bind(p, &s);
                    self.tests(p, &s)?
                }
                QueryClause::RequiresForall { var, pred, .. } => {
                    self.set(var.id, t.clone());
                    self.eval(pred)?.flat()
                }
            };
            self.branch("temporal clause", &tested)?;
            out = out.join(tested);
        }
        for e in branches {
            out = out.join(self.eval(e)?.flat());
        }
        Ok(out)
    }

    fn eval_quantifier(
        &mut self,
        var: &VarId,
        list_id: &VarId,
        pred: &Expr,
    ) -> Result<Shape, GateFailure> {
        let list = self.lookup(list_id)?;
        let l = list.tag();
        self.branch("quantifier over a secret-length list", &l)?;
        self.set(var.id, list.field(ELEMENT));
        let p = self.eval(pred)?;
        self.branch("quantifier predicate", &p)?;
        Ok(p.flat().join(l))
    }

    /// Shape of the value that `inner?` continues with; the value that it returns is joined into
    /// the result of the current function.
    fn eval_try(&mut self, inner: &Expr) -> Result<Shape, GateFailure> {
        let s = self.eval(inner)?;
        self.branch("`?` propagation", &s.tag())?;
        let returned = Shape::parts([("Err", s.part("Err"))])
            .join(s.tag())
            .join(self.control.clone());
        self.early_return = std::mem::take(&mut self.early_return).join(returned);
        Ok(s.part("Some").join(s.part("Ok")))
    }

    fn eval_struct_lit(
        &mut self,
        base: Option<&Expr>,
        fields: &[(String, Expr)],
    ) -> Result<Shape, GateFailure> {
        let mut out = match base {
            Some(b) => self.eval(b)?,
            None => Shape::Parts(BTreeMap::new()),
        };
        for (f, value) in fields {
            let s = self.eval(value)?;
            out = match out {
                Shape::Parts(mut m) => {
                    m.insert(f.clone(), s);
                    Shape::Parts(m)
                }
                other => other.join(s.flat()),
            };
        }
        Ok(out.capped())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm per Core-IR expression form; compound forms delegate to helpers"
    )]
    #[deny(clippy::wildcard_enum_match_arm)]
    pub(super) fn eval(&mut self, e: &Expr) -> Result<Shape, GateFailure> {
        match e {
            Expr::Var(v, _) => self.lookup(v),
            Expr::Field { base, field, .. } => Ok(self.eval(base)?.field(field)),
            Expr::Let {
                pat, value, body, ..
            } => {
                let s = self.eval(value)?;
                let tested = self.bind_tested("refutable `let` pattern", pat, &s)?;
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
                if let Expr::MachineRun {
                    fields,
                    handle_arms,
                    ..
                } = e
                {
                    let mut tapes = Shape::Clean;
                    for (_, x) in fields {
                        tapes = tapes.join(self.eval(x)?.flat());
                    }
                    let mut ids = Vec::new();
                    for arm in handle_arms {
                        state_binders(&arm.state_pat, &mut ids);
                    }
                    for id in ids {
                        self.set(id, tapes.clone());
                    }
                }
                let joined = self.children(e)?;
                self.vtime("machine execution", &joined)?;
                Ok(joined)
            }
            Expr::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                ..
            } => self.eval_temporal(trace, [s1, mid, s2], clauses, [then_br, else_br]),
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
            } => self.eval_quantifier(var, list_id, pred),
            Expr::Assert { cond, rest, .. } => {
                let c = self.eval(cond)?;
                self.branch("`assert`", &c)?;
                let r = match rest {
                    Some(r) => self.eval(r)?,
                    None => Shape::Clean,
                };
                Ok(r.join(c.flat()))
            }
            Expr::Try(inner, ..) => self.eval_try(inner),
            Expr::IsPat { expr, pat, .. } => {
                let s = self.eval(expr)?;
                self.bind_tested("`is` pattern test", pat, &s)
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
            | Expr::ConstParam { .. }
            | Expr::None(..) => Ok(Shape::Clean),
            Expr::Some(x, _) => Ok(Shape::parts([("Some", self.eval(x)?)])),
            Expr::Ok(x, _) => Ok(Shape::parts([("Ok", self.eval(x)?)])),
            Expr::Err(x, _) => Ok(Shape::parts([("Err", self.eval(x)?)])),
            Expr::Tuple(a, b, _) => Ok(Shape::parts([("0", self.eval(a)?), ("1", self.eval(b)?)])),
            Expr::CtorStruct {
                variant, fields, ..
            } => {
                let mut parts = Vec::new();
                for (f, x) in fields {
                    parts.push((format!("{variant}.{f}"), self.eval(x)?));
                }
                Ok(Shape::parts(parts))
            }
            Expr::List(items, _) => {
                let mut element = Shape::Clean;
                for x in items {
                    element = element.join(self.eval(x)?);
                }
                Ok(Shape::parts([(ELEMENT, element)]))
            }
            Expr::ListCons { head, tail, .. } => {
                let head = self.eval(head)?;
                let tail = self.eval(tail)?;
                let list = Shape::parts([(ELEMENT, head.join(tail.field(ELEMENT)))]);
                Ok(list.join(tail.tag()))
            }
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
) -> Result<(), GateFailure> {
    let what = "refutable typestate payload pattern";
    match from {
        StatePat::Unit(_) => {}
        StatePat::Tuple(state, pats) => {
            for (i, p) in pats.iter().enumerate() {
                flow.bind_tested(what, p, &payload.part(&format!("{state}.{i}")))?;
            }
        }
        StatePat::Struct(state, fields) => {
            let shape = |f: &str| payload.part(&format!("{state}.{f}"));
            flow.bind_fields(fields, shape);
            let tested = flow.field_tests(fields, shape)?;
            flow.branch(what, &tested)?;
        }
    }
    Ok(())
}

/// Binds the tapes and inputs that are in scope on entry of `r`.
fn bind_inputs(
    flow: &mut Flow<'_>,
    r: &RuleDecl,
    tapes: &BTreeMap<&str, Shape>,
    secrets: &BTreeSet<String>,
    found: &mut BTreeSet<String>,
) {
    for (name, id) in &r.inputs {
        let input = r
            .input
            .iter()
            .chain(&r.extra_inputs)
            .find(|(n, _)| n == name);
        if let Some((_, ty)) = input {
            flow.set(*id, declared_shape(flow.core, name, ty, secrets, found));
        } else if let Some(s) = tapes.get(name.as_str()) {
            flow.set(*id, s.clone());
        }
    }
}

/// Matches the tape patterns of `r`. A variable that two patterns bind compares both tapes.
fn bind_tapes(
    flow: &mut Flow<'_>,
    r: &RuleDecl,
    tapes: &BTreeMap<&str, Shape>,
) -> Result<(), GateFailure> {
    let mut bound = Vec::new();
    if let Some(trans) = &r.state_trans {
        state_binders(&trans.from, &mut bound);
    }
    let mut bound: BTreeSet<u32> = bound.into_iter().collect();
    for d in &r.diffs {
        let s = tapes.get(d.tape.as_str()).cloned().unwrap_or_default();
        let mut ids = Vec::new();
        binders(&d.pat, &mut ids);
        let ids: BTreeSet<u32> = ids.into_iter().collect();
        let repeated: Vec<(u32, Shape)> = ids
            .intersection(&bound)
            .filter_map(|id| Some((*id, flow.env.get(id)?.clone())))
            .collect();
        let what = format!("refutable pattern on tape `{}`", d.tape);
        flow.bind_tested(&what, &d.pat, &s)?;
        for (id, earlier) in repeated {
            let both = s.flat().join(earlier.flat());
            flow.branch(&what, &both)?;
            flow.set(id, both);
        }
        bound.extend(ids);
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
                let runs = two_run(core, m, secrets, None);
                if let Ok(runs) = &runs {
                    runs.reject_fault(machine)?;
                }
                f.detail = match runs {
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

/// Tape, rule-input and typestate-payload shapes start from the claim (a tape, input or field named
/// by a secret is secret); tapes and payloads grow with every value a rule writes into them, until no rule changes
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
            let s = declared_shape(core, &t.name, &t.ty, secrets, found);
            (t.name.as_str(), s)
        })
        .collect();
    let mut payload = InitialShape {
        core,
        secrets,
        found,
        open: Vec::new(),
    }
    .variants(&m.states, &[], &[], "");
    for _ in 0..MACHINE_FIXPOINT_ROUNDS {
        let mut next_tapes = tapes.clone();
        let mut next_payload = payload.clone();
        for r in &m.rules {
            let mut flow = Flow::new(
                core,
                FlowMode::ConstantTime,
                format!("rule::{}::{}", m.name, r.name),
            );
            bind_inputs(&mut flow, r, &tapes, secrets, found);
            if let Some(trans) = &r.state_trans {
                bind_state_pat(&mut flow, &trans.from, &payload)?;
            }
            bind_tapes(&mut flow, r, &tapes)?;
            for wc in &r.where_clauses {
                match wc {
                    WhereClause::Requires(c) => {
                        let s = flow.eval(c)?;
                        flow.branch("rule guard", &s)?;
                    }
                    WhereClause::Let(p, e) => {
                        let s = flow.eval(e)?;
                        flow.bind_tested("refutable `let` pattern", p, &s)?;
                    }
                    WhereClause::Emit(e) => {
                        let s = flow.eval(e)?;
                        flow.leak("emitted event", &s)?;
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
                next_payload = next_payload.join(flow.eval(&trans.to)?);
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
const SAMPLE_DEPTH: usize = 5;
const MAX_ARG_ROWS: usize = 8;

/// A rule call whose argument lists differ only in secrets.
#[derive(Clone)]
struct Call {
    rule: String,
    /// Arguments with their rendering; never empty.
    args: Vec<(Vec<Expr>, String)>,
}

/// Runs that share the initial typestate, the public tapes and the public arguments of the rule
/// calls, and differ only in the secrets.
struct Family {
    core: usize,
    /// Tapes that differ only in secrets; never empty.
    tapes: Vec<BTreeMap<String, Val>>,
    script: Vec<Call>,
    reachability: Reachability,
}

impl Family {
    fn calls<'a>(&'a self, label: Option<&'a Call>) -> impl Iterator<Item = &'a Call> {
        self.script.iter().chain(label)
    }

    /// Number of runs that end in `label`. When both tapes and arguments carry secrets, the
    /// second half pairs them differently, so that equal and unequal secrets meet.
    fn runs(&self, label: Option<&Call>) -> usize {
        let args = self.calls(label).map(|c| c.args.len()).max().unwrap_or(1);
        if args > 1 && self.tapes.len() > 1 {
            2 * args.max(self.tapes.len())
        } else {
            args.max(self.tapes.len())
        }
    }

    fn tapes_of(&self, run: usize) -> &BTreeMap<String, Val> {
        &self.tapes[run % self.tapes.len()]
    }

    fn args_of<'a>(&self, call: &'a Call, run: usize) -> &'a (Vec<Expr>, String) {
        &call.args[(run + run / self.tapes.len().max(call.args.len())) % call.args.len()]
    }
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
    /// The run contradicts what the checker established.
    SoundnessFault(String),
}

/// One step of one run: its outcome and the executed rules, functions, branches and hooks.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Observed {
    outcome: Outcome,
    hits: BTreeMap<String, u32>,
}

impl Observed {
    /// Whether an observer sees equal steps, or `None` when either step has no outcome. No step
    /// agrees with a soundness fault.
    fn agrees(&self, other: &Self) -> Option<bool> {
        match (&self.outcome, &other.outcome) {
            (Outcome::SoundnessFault(_), _) | (_, Outcome::SoundnessFault(_)) => Some(false),
            (Outcome::Incomplete, _) | (_, Outcome::Incomplete) => None,
            _ => Some(self == other),
        }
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
    /// First soundness fault of a run. It ends the probe, and every other field is then partial.
    fault: Option<String>,
}

impl TwoRun {
    fn reject_fault(&self, machine: &str) -> Result<(), GateFailure> {
        match &self.fault {
            Some(reason) => Err(GateFailure::new(
                super::GateId::Q6,
                BlameTarget::Toolchain,
                format!("a two-run probe of `{machine}` has a soundness fault: {reason}"),
            )),
            None => Ok(()),
        }
    }

    /// Counts one pair of steps and returns whether the observer tells them apart.
    fn record(&mut self, a: &Observed, b: &Observed) -> bool {
        for step in [a, b] {
            if let Outcome::SoundnessFault(reason) = &step.outcome {
                self.fault.get_or_insert_with(|| reason.clone());
                return false;
            }
        }
        match a.agrees(b) {
            None => self.incomplete += 1,
            Some(false) => return true,
            Some(true) => match a.outcome {
                Outcome::Step(_) => self.compared += 1,
                Outcome::Refused(_) => self.refused += 1,
                Outcome::Disabled => self.disabled += 1,
                Outcome::Incomplete => self.incomplete += 1,
                Outcome::SoundnessFault(_) => unreachable!("recorded above"),
            },
        }
        false
    }

    /// Fails on a soundness fault or a leak, and is inconclusive when no pair of completed steps
    /// was compared.
    fn grade(&self, machine: &str) -> Result<(), GateFailure> {
        self.reject_fault(machine)?;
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
    let variants = Variants::new(core, secrets);
    let labels = rule_labels(m, &variants);
    let secret_calls = labels.iter().flatten().any(|c| c.args.len() > 1);
    let runs = match test_runs(core, m, &variants) {
        Ok(runs) => runs,
        Err(fault) => {
            return Ok(TwoRun {
                fault: Some(fault),
                ..TwoRun::default()
            });
        }
    };
    let mut queue: VecDeque<Family> = VecDeque::new();
    for (row, script) in runs {
        let tapes = variants.tapes(m, &row);
        queue.extend((0..=script.len()).map(|n| Family {
            core: 0,
            tapes: tapes.clone(),
            script: script[..n].to_vec(),
            reachability: Reachability::Reached,
        }));
    }
    let rows = public_rows(m, &variants.types);
    let sampled: VecDeque<Family> = (0..prober.cores.len())
        .flat_map(|core| rows.iter().map(move |row| (core, row)))
        .map(|(index, row)| Family {
            core: index,
            tapes: variants.tapes(m, row),
            script: Vec::new(),
            reachability: Reachability::Unreached,
        })
        .collect();
    let mut report = TwoRun::default();
    for mut queue in [queue, sampled] {
        let mut seen = BTreeSet::new();
        let mut families = 0;
        while let Some(family) = queue.pop_front() {
            if (family.runs(None) < 2 && !secret_calls) || families >= MAX_FAMILIES {
                continue;
            }
            families += 1;
            for label in &labels {
                let steps: Vec<(Observed, Option<(String, String)>)> = (0..family
                    .runs(label.as_ref()))
                    .map(|run| prober.step(&family, run, label.as_ref()))
                    .collect();
                let fault = steps.iter().find_map(|(step, _)| match &step.outcome {
                    Outcome::SoundnessFault(reason) => Some(reason.clone()),
                    Outcome::Step(_)
                    | Outcome::Refused(_)
                    | Outcome::Disabled
                    | Outcome::Incomplete => None,
                });
                if fault.is_some() {
                    report.fault = fault;
                    return Ok(report);
                }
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
                    script.push(label.clone().unwrap_or_else(|| automatic_call(fired)));
                    queue.push_back(Family {
                        core: family.core,
                        tapes: family.tapes.clone(),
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
                        decreases_owner: None,
                        requires: None,
                        params: Vec::new(),
                        ret_ty: TypeExpr::Unit,
                        body: Expr::Unit(CoreTy::Unit),
                        type_refs: BTreeSet::new(),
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

    /// Run number `run` of `family`'s calls and then `label` (`None` = the first enabled automatic
    /// rule). A completed step also returns the fired rule and its full configuration.
    fn step(
        &self,
        family: &Family,
        run: usize,
        label: Option<&Call>,
    ) -> (Observed, Option<(String, String)>) {
        let mut hits = BTreeMap::new();
        let automatic: Vec<Call>;
        let candidates = if let Some(l) = label {
            std::slice::from_ref(l)
        } else {
            automatic = self
                .machine
                .rules
                .iter()
                .filter(|r| !is_input_rule(r))
                .map(|r| automatic_call(&r.name))
                .collect();
            &automatic
        };
        for call in candidates {
            let rule = &call.rule;
            let (outcome, coverage) = self.run(family, run, call);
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
                EvalOutcome::SoundnessFault { reason } => Outcome::SoundnessFault(reason),
            };
            return (Observed { outcome, hits }, None);
        }
        let outcome = Outcome::Disabled;
        (Observed { outcome, hits }, None)
    }

    fn run(&self, family: &Family, run: usize, last: &Call) -> (EvalOutcome, RichCaseCoverage) {
        let name = &self.machine.name;
        let trace = CoreTy::Trace(MachineRef::plain(name.clone()));
        let fields = family
            .tapes_of(run)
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
        let body = family
            .calls(Some(last))
            .fold(init, |base, call| Expr::MethodCall {
                base: Box::new(base),
                method: call.rule.clone(),
                args: family.args_of(call, run).0.clone(),
                result_ty: trace.clone(),
            });
        let (core, schema) = &self.cores[family.core];
        eval_test_with_shared_schema(core, &last_step(name, body), schema, &BTreeMap::new())
    }

    /// Rendering of the parts of a configuration whose shape is clean.
    fn public_view(&self, end: &Val) -> String {
        let (Some(shapes), Val::Step(step)) = (self.shapes, end) else {
            return "a configuration".to_owned();
        };
        let StepVal { tapes, state, event, .. } = &**step;
        let tapes: Vec<String> = tapes
            .iter()
            .filter_map(|(k, v)| {
                let shape = shapes.tapes.get(k).cloned().unwrap_or_default();
                Some(format!("{k}: {}", clean_part(v, &shape)?))
            })
            .collect();
        let state = match state.variant_path() {
            Some((_, name)) => {
                clean_part(state, &shapes.payload).unwrap_or_else(|| name.to_owned())
            }
            None => format!("{state:?}"),
        };
        format!("{{{}}} in {state} emitting {event:?}", tapes.join(", "))
    }

    fn describe(
        &self,
        family: &Family,
        label: Option<&Call>,
        (first, a): (usize, &Observed),
        (second, b): (usize, &Observed),
    ) -> String {
        let calls: Vec<&str> = family.script.iter().map(|c| c.rule.as_str()).collect();
        let step = label.map_or("the automatic step", |c| c.rule.as_str());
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
        let mut args = String::new();
        for c in family.calls(label).filter(|c| c.args.len() > 1) {
            let shown = |run| &family.args_of(c, run).1;
            let _ = write!(
                args,
                ", `{}` on {} vs {}",
                c.rule,
                shown(first),
                shown(second)
            );
        }
        format!(
            "after {calls:?}, `{step}` from {:?} vs {:?}{args}: {why}",
            family.tapes_of(first),
            family.tapes_of(second)
        )
    }
}

fn automatic_call(rule: &str) -> Call {
    Call {
        rule: rule.to_owned(),
        args: vec![(Vec::new(), String::new())],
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
        Val::Str(s) => Expr::Str(String::clone(s), CoreTy::Str),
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
        Val::Set(items) => {
            let items = all(&mut items.iter())?;
            let ty = CoreTy::Set(element(items.first()));
            let empty = builtin("Set", "empty", BuiltinOp::SetEmpty, Vec::new(), ty.clone());
            items.into_iter().fold(empty, |set, x| {
                builtin(
                    "Set",
                    "insert",
                    BuiltinOp::SetInsert,
                    vec![set, x],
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
        Val::Struct(sv) => {
            let StructVal { name, fields } = &**sv;
            Expr::StructLit {
                name: name.clone(),
                base: None,
                fields: named(fields)?,
                result_ty: CoreTy::Struct(name.clone(), Vec::new()),
            }
        }
        Val::Ctor(cv) => {
            let CtorVal { enum_name: name, variant, args } = &**cv;
            Expr::QualCall {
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
            }
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: name, variant, fields } = &**csv;
            Expr::CtorStruct {
                enum_name: name.clone(),
                owner: CtorOwner::Enum,
                variant: variant.clone(),
                fields: named(fields)?,
                result_ty: CoreTy::Enum(name.clone(), Vec::new()),
            }
        }
        _ => return None,
    })
}

/// Rendering of the clean parts of `v`, or `None` when all of it is secret.
fn clean_part(v: &Val, shape: &Shape) -> Option<String> {
    if matches!(shape, Shape::Clean) {
        return Some(format!("{v:?}"));
    }
    if matches!(shape, Shape::Secret(_)) {
        return None;
    }
    let part = |v: &Val, s: Shape| clean_part(v, &s).unwrap_or_else(|| "_".to_owned());
    let record = |fields: &BTreeMap<String, Val>, shape: &dyn Fn(&str) -> Shape| {
        let parts: Vec<String> = fields
            .iter()
            .filter_map(|(k, v)| Some(format!("{k}: {}", clean_part(v, &shape(k))?)))
            .collect();
        format!("{{{}}}", parts.join(", "))
    };
    let list = |vs: &mut dyn Iterator<Item = String>| vs.collect::<Vec<_>>().join(", ");
    Some(match v {
        Val::Struct(sv) => {
            let fields = &sv.fields;
            record(fields, &|k| shape.field(k))
        }
        Val::Some(x) => format!("Some({})", part(x, shape.part("Some"))),
        Val::Ok(x) => format!("Ok({})", part(x, shape.part("Ok"))),
        Val::Err(x) => format!("Err({})", part(x, shape.part("Err"))),
        Val::Tuple(a, b) => format!(
            "({}, {})",
            part(a, shape.field("0")),
            part(b, shape.field("1"))
        ),
        Val::List(xs) => format!(
            "[{}]",
            list(&mut xs.iter().map(|x| part(x, shape.field(ELEMENT))))
        ),
        Val::Set(xs) => format!("{} element(s)", xs.len()),
        Val::Map(m) if shape.field(KEY).is_secret() => format!("{} entries", m.len()),
        Val::Map(m) => format!(
            "{{{}}}",
            list(
                &mut m
                    .iter()
                    .map(|(k, v)| format!("{k:?}: {}", part(v, shape.field(VALUE))))
            )
        ),
        Val::Ctor(cv) => {
            let CtorVal { variant: name, args, .. } = &**cv;
            format!(
                "{name}({})",
                list(
                    &mut args
                        .iter()
                        .enumerate()
                        .map(|(i, x)| part(x, shape.part(&format!("{name}.{i}"))))
                )
            )
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { variant: name, fields, .. } = &**csv;
            format!(
                "{name} {}",
                record(fields, &|k| shape.part(&format!("{name}.{k}")))
            )
        }
        Val::None => "None".to_owned(),
        _ => return None,
    })
}

fn inputs(r: &RuleDecl) -> Vec<(&str, &TypeExpr)> {
    r.input
        .iter()
        .chain(&r.extra_inputs)
        .map(|(n, ty)| (n.as_str(), ty))
        .collect()
}

/// `None` for the automatic step, then every callable rule with sampled public arguments.
fn rule_labels(m: &CoreMachine, variants: &Variants<'_>) -> Vec<Option<Call>> {
    let mut labels = Vec::new();
    if m.rules.iter().any(|r| !is_input_rule(r)) {
        labels.push(None);
    }
    for r in m.rules.iter().filter(|r| is_input_rule(r)) {
        let columns: Vec<Vec<Val>> = inputs(r)
            .iter()
            .map(|(_, ty)| {
                let mut values = variants.types.samples(ty, SAMPLE_DEPTH, SAMPLES_PER_TYPE);
                values.retain(|v| literal(v).is_some());
                values
            })
            .collect();
        for args in rows(&columns, MAX_ARG_ROWS) {
            labels.push(Some(Call {
                rule: r.name.clone(),
                args: variants.args(r, &args),
            }));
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

/// Values with distinct secrets and equal public parts.
struct Variants<'a> {
    core: &'a CoreProgram,
    secrets: &'a BTreeSet<String>,
    types: TypeGen<'a>,
}

impl<'a> Variants<'a> {
    fn new(core: &'a CoreProgram, secrets: &'a BTreeSet<String>) -> Self {
        Self {
            core,
            secrets,
            types: TypeGen::new(core),
        }
    }

    fn tapes(&self, m: &CoreMachine, row: &BTreeMap<String, Val>) -> Vec<BTreeMap<String, Val>> {
        let slots: Vec<(&str, &TypeExpr)> =
            m.tapes.iter().map(|t| (t.name.as_str(), &t.ty)).collect();
        let values: Option<Vec<Val>> = slots.iter().map(|(n, _)| row.get(*n).cloned()).collect();
        let Some(values) = values else {
            return vec![row.clone()];
        };
        self.of(&slots, &values)
            .into_iter()
            .map(|vs| slots.iter().map(|(n, _)| (*n).to_owned()).zip(vs).collect())
            .collect()
    }

    fn args(&self, r: &RuleDecl, args: &[Val]) -> Vec<(Vec<Expr>, String)> {
        self.of(&inputs(r), args)
            .iter()
            .filter_map(|vs| {
                let exprs = vs.iter().map(literal).collect::<Option<Vec<_>>>()?;
                Some((exprs, format!("{vs:?}")))
            })
            .collect()
    }

    /// Copies of the declared `slots` holding `row`, which is the first copy. A secret takes the
    /// sampled values of its type and the public values it can be compared with.
    fn of(&self, slots: &[(&str, &TypeExpr)], row: &[Val]) -> Vec<Vec<Val>> {
        let mut public: Vec<(TypeExpr, Val)> = Vec::new();
        let mut leaves = 0;
        for ((name, ty), v) in slots.iter().zip(row) {
            self.for_each_leaf(ty, name, &mut v.clone(), &mut |ty, v, secret| {
                if secret {
                    leaves += 1;
                } else {
                    public.push((ty.clone(), v.clone()));
                }
            });
        }
        let mut out = vec![row.to_vec()];
        for spread in 0..leaves.min(2) {
            for pick in 0..SECRET_VARIANTS {
                let mut variant = row.to_vec();
                let mut leaf = 0;
                for ((name, ty), v) in slots.iter().zip(&mut variant) {
                    self.for_each_leaf(ty, name, v, &mut |ty, v, secret| {
                        if !secret {
                            return;
                        }
                        let mut values: Vec<Val> = public
                            .iter()
                            .filter(|(other, _)| other == ty)
                            .map(|(_, v)| v.clone())
                            .collect();
                        values.extend(self.types.samples(ty, SAMPLE_DEPTH, SECRET_VARIANTS));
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

    /// Visits the outermost secret values of `v` and every part that holds no secret, with the
    /// same naming of secrets as [`initial_shape`]. A set or map keeps its size.
    fn for_each_leaf(
        &self,
        ty: &TypeExpr,
        path: &str,
        value: &mut Val,
        visit: &mut dyn FnMut(&TypeExpr, &mut Val, bool),
    ) {
        let name = path.rsplit('.').next().unwrap_or(path);
        if secret_name(self.secrets, path, name).is_some() {
            visit(ty, value, true);
            return;
        }
        if reachable_secrets(self.core, ty, self.secrets).is_empty() {
            visit(ty, value, false);
        }
        match (ty, value) {
            (TypeExpr::Option(t), Val::Some(x))
            | (TypeExpr::Result(t, _), Val::Ok(x))
            | (TypeExpr::Result(_, t), Val::Err(x)) => self.for_each_leaf(t, path, x, visit),
            (TypeExpr::Tuple(left, right, _), Val::Tuple(x, y)) => {
                self.for_each_leaf(left, path, x, visit);
                self.for_each_leaf(right, path, y, visit);
            }
            (TypeExpr::List(t), Val::List(xs)) => {
                let mut items = xs.to_vec();
                for x in &mut items {
                    self.for_each_leaf(t, path, x, visit);
                }
                *xs = items.into();
            }
            (TypeExpr::Set(t), Val::Set(xs)) => {
                let mut items: Vec<Val> = xs.iter().cloned().collect();
                for x in &mut items {
                    self.for_each_leaf(t, path, x, visit);
                }
                let changed: BTreeSet<Val> = items.into_iter().collect();
                if changed.len() == xs.len() {
                    *xs = Arc::new(changed);
                }
            }
            (TypeExpr::Map(key_ty, item_ty), Val::Map(map)) => {
                let mut entries: Vec<(Val, Val)> = map
                    .iter()
                    .map(|(key, item)| (key.clone(), item.clone()))
                    .collect();
                for (key, item) in &mut entries {
                    self.for_each_leaf(key_ty, path, key, visit);
                    self.for_each_leaf(item_ty, path, item, visit);
                }
                let changed: BTreeMap<Val, Val> = entries.into_iter().collect();
                if changed.len() == map.len() {
                    *map = Arc::new(changed);
                }
            }
            (TypeExpr::Named(name, args), Val::Struct(sv)) => {
                let values = &mut Arc::make_mut(sv).fields;
                if let Some(s) = self.core.structs.iter().find(|s| &s.name == name) {
                    self.field_leaves(&s.fields, (&s.generic_param_names(), args), path, values, visit);
                }
            }
            (TypeExpr::Named(name, args), Val::Ctor(cv)) => {
                let CtorVal { variant, args: values, .. } = Arc::make_mut(cv);
                if let Some((VariantKind::Tuple(tys), params)) = self.variant(name, variant) {
                    for (ty, v) in tys.iter().zip(values) {
                        self.for_each_leaf(&member_type(ty, &params, args), path, v, visit);
                    }
                }
            }
            (TypeExpr::Named(name, args), Val::CtorStruct(csv)) => {
                let CtorStructVal { variant, fields: values, .. } = Arc::make_mut(csv);
                if let Some((VariantKind::Struct(fields), params)) = self.variant(name, variant) {
                    self.field_leaves(fields, (&params, args), path, values, visit);
                }
            }
            _ => {}
        }
    }

    fn variant(&self, name: &str, variant: &str) -> Option<(&'a VariantKind, Vec<String>)> {
        let e = self.core.enums.iter().find(|e| e.name == name)?;
        let v = e.variants.iter().find(|v| v.name == variant)?;
        Some((&v.kind, e.generic_param_names()))
    }

    fn field_leaves(
        &self,
        fields: &[FieldDecl],
        (params, args): (&[String], &[TypeExpr]),
        path: &str,
        values: &mut BTreeMap<String, Val>,
        f: &mut dyn FnMut(&TypeExpr, &mut Val, bool),
    ) {
        for fd in fields {
            if let Some(v) = values.get_mut(&fd.name) {
                let ty = member_type(&fd.ty, params, args);
                self.for_each_leaf(&ty, &field_path(path, &fd.name), v, f);
            }
        }
    }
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
type TestRun = (BTreeMap<String, Val>, Vec<Call>);

/// The [`TestRun`] of every closed run of `m` in the tests of `core`, or the first soundness fault
/// of evaluating one.
fn test_runs(
    core: &CoreProgram,
    m: &CoreMachine,
    variants: &Variants<'_>,
) -> Result<Vec<TestRun>, String> {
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
    let evaluate = |test: &TestDecl| -> Result<Option<Val>, String> {
        match eval_test_with_shared_schema(core, test, &schema, &BTreeMap::new()).0 {
            EvalOutcome::Finished(v) => Ok(Some(v)),
            EvalOutcome::Refused(_) | EvalOutcome::Incomplete { .. } => Ok(None),
            EvalOutcome::SoundnessFault { reason } => Err(reason),
        }
    };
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
        let mut calls = Vec::new();
        for (name, args) in script {
            let Some(r) = m.rules.iter().find(|r| r.name == name) else {
                break;
            };
            let mut values = Some(Vec::new());
            for body in args.iter().cloned() {
                let value = evaluate(&TestDecl {
                    name: "probe".to_owned(),
                    hook_binds: Vec::new(),
                    body,
                })?;
                values = values.zip(value).map(|(mut values, value)| {
                    values.push(value);
                    values
                });
            }
            let mut varied = values.map_or_else(Vec::new, |vs| variants.args(r, &vs));
            if varied.is_empty() {
                varied.push((args, String::new()));
            }
            calls.push(Call {
                rule: name,
                args: varied,
            });
        }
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
        if let Some(Val::Step(step)) = evaluate(&last_step(&m.name, init))? {
            out.push((Arc::unwrap_or_clone(step).tapes, calls));
        }
    }
    Ok(out)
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
/// `Some(Ok(_))` when `unsat` over a fully encoded disclosure, `Some(Err(_))` when a `sat`
/// model replays in `CoreEval` to two different disclosures or to a soundness fault, and `None` when Z3 is unavailable,
/// the disclosure is outside the fragment, or the answer is inconclusive.
pub(super) fn disclosure_sensitivity_smt(
    core: &CoreProgram,
    claim: &CtClaim,
) -> Option<Result<String, DisclosureFailure>> {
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
                    vec![Val::structure(sname.clone(), fields)],
                    &BTreeMap::new(),
                );
                outcomes.push(out);
            }
            match (&outcomes[0], &outcomes[1]) {
                (EvalOutcome::Finished(a), EvalOutcome::Finished(b)) if a != b => {
                    Some(Err(DisclosureFailure::Varies(format!(
                        "Z3 model s1={} ↦ {a:?} vs s2={} ↦ {b:?}",
                        rendered[0], rendered[1]
                    ))))
                }
                (EvalOutcome::SoundnessFault { reason }, _)
                | (_, EvalOutcome::SoundnessFault { reason }) => {
                    Some(Err(DisclosureFailure::SoundnessFault(reason.clone())))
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
        let Some(Err(DisclosureFailure::Varies(witness))) = leaky else {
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
    fn a_fault_is_a_defect_of_the_toolchain() {
        use crate::lang::compare::soundness_fault_tests::{FAULTY, with_fault};
        let spec = vault(&format!("touch(s.nonce) }}\n{FAULTY}fn other() -> U64 {{ 1"));
        assert_eq!(super::super::secret_sensitivity(&spec, &claim()), Some(Ok(4)));
        let core = with_fault(&spec);
        assert!(matches!(
            super::super::secret_sensitivity(&core, &claim()),
            Some(Err(DisclosureFailure::SoundnessFault(_)))
        ));
        let f = q6_failure(&core, &claim());
        assert_eq!(f.blame, BlameTarget::Toolchain, "{f}");
        assert!(f.detail.contains("soundness fault"), "{f}");

        let core = with_fault(&checker(FAULTY, TAPES, &EQUALITY.replace("k == g", "k == touch(g)")));
        let report = two_run_of(&core, None);
        let f = report.reject_fault("Checker").expect_err("a probe with a fault");
        assert_eq!(f.blame, BlameTarget::Toolchain, "{f}");
        if crate::lang::prove::z3_available() {
            let f = q6_failure(&core, &machine_claim());
            assert_eq!(f.blame, BlameTarget::Toolchain, "{f}");
        }
    }

    #[test]
    fn a_step_with_a_fault_equals_no_step() {
        let step = |outcome| Observed {
            outcome,
            hits: BTreeMap::new(),
        };
        let fault = step(Outcome::SoundnessFault("r".to_owned()));
        for other in [&fault, &step(Outcome::Incomplete), &step(Outcome::Disabled)] {
            for (a, b) in [(&fault, other), (other, &fault)] {
                let mut report = TwoRun::default();
                assert!(!report.record(a, b));
                let f = report.reject_fault("M").expect_err("a fault");
                assert_eq!(f.blame, BlameTarget::Toolchain, "{f}");
            }
        }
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
    fn q6_never_passes_when_no_pair_of_runs_is_compared() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        for (what, tapes, body, kind) in [
            (
                "no secret input",
                "guess: U64, ok: Bool",
                "    rule check() {\n        guess: g,\n        ok: _ => g == 0,\n    }",
                FailureKind::Violation,
            ),
            (
                "no enabled rule",
                TAPES,
                "    rule check() {\n        key: k,\n        guess: g,\n        ok: _ => k == g,\n    } where {\n        requires false;\n    }",
                FailureKind::Inconclusive,
            ),
        ] {
            let f = q6_failure(&checker("", tapes, body), &machine_claim());
            assert_eq!(f.kind, kind, "{what}: {f}");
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

    fn ct(core: &CoreProgram) -> Result<usize, GateFailure> {
        ct_machine(core, "Checker", &claim().secrets, &mut BTreeSet::new())
    }

    fn assert_leak(what: &str, core: &CoreProgram) {
        let f = ct(core).expect_err(what);
        assert_eq!(f.blame, BlameTarget::ImplCode, "{what}: {f}");
        assert!(f.detail.contains("BranchOnSecret"), "{what}: {f}");
        let report = two_run_of(core, None);
        assert!(report.leak.is_some(), "{what}: {report:?}");
    }

    /// Asserts a leak that only the shape analysis is known to find: the sampled secrets of the
    /// two-run probe need not include the value that shows it.
    fn assert_static_leak(what: &str, core: &CoreProgram) {
        let f = ct(core).expect_err(what);
        assert_eq!(f.blame, BlameTarget::ImplCode, "{what}: {f}");
        assert!(f.detail.contains("BranchOnSecret"), "{what}: {f}");
    }

    const HOLDERS: &str = "pub enum Slot { Empty, Full(Vault), Named { inner: Vault } }\n\
        pub struct Cell<T> { val: T }";

    #[test]
    fn a_secret_inside_a_container_tape_is_a_leak() {
        for (what, tape, pat, field) in [
            ("option", "Option<Vault>", "Option::Some(v)", "v"),
            ("result ok", "Result<Vault, U8>", "Result::Ok(v)", "v"),
            ("result err", "Result<U8, Vault>", "Result::Err(v)", "v"),
            ("list", "List<Vault>", "[v, rest @ ..]", "v"),
            (
                "nested",
                "Option<List<Vault>>",
                "Option::Some([v, rest @ ..])",
                "v",
            ),
            ("tuple", "(U8, Vault)", "(n, v)", "v"),
            ("enum tuple", "Slot", "Slot::Full(v)", "v"),
            ("enum struct", "Slot", "Slot::Named { inner: v }", "v"),
            ("generic struct", "Cell<Vault>", "v", "v.val"),
        ] {
            let rule = |field: &str, secret: &str| {
                format!(
                    "    rule check() {{\n        prev: {pat},\n        ok: _ => if ({field}.{secret} == 0) {{ true }} else {{ false }},\n    }}"
                )
            };
            let tapes = format!("prev: {tape}, ok: Bool");
            assert_leak(what, &checker(HOLDERS, &tapes, &rule(field, "key")));
            let public = ct(&checker(HOLDERS, &tapes, &rule(field, "nonce")));
            assert!(public.is_ok(), "{what} on a public field: {public:?}");
        }
    }

    #[test]
    fn secret_map_values_and_set_keys_are_tainted() {
        let core = checker(HOLDERS, TAPES, EQUALITY);
        let vault = || Box::new(TypeExpr::Named("Vault".to_owned(), Vec::new()));
        for ty in [
            TypeExpr::Map(Box::new(TypeExpr::U8), vault()),
            TypeExpr::Map(vault(), Box::new(TypeExpr::U8)),
            TypeExpr::Set(vault()),
        ] {
            let secrets = claim().secrets;
            let shape = initial_shape(&core, &ty, "m", &secrets, &mut BTreeSet::new());
            assert_eq!(shape.origins(), secrets, "{ty:?}");
            let variants = Variants::new(&core, &secrets);
            let varied = variants
                .types
                .samples(&ty, SAMPLE_DEPTH, 8)
                .iter()
                .any(|v| variants.of(&[("m", &ty)], std::slice::from_ref(v)).len() > 1);
            assert!(varied, "{ty:?}");
        }
    }

    #[test]
    fn a_recursive_type_that_holds_a_secret_is_tainted() {
        let core = checker(
            "pub enum Chain { End, Link(Vault, Chain) }",
            TAPES,
            EQUALITY,
        );
        let ty = TypeExpr::Named("Chain".to_owned(), Vec::new());
        let shape = initial_shape(&core, &ty, "c", &claim().secrets, &mut BTreeSet::new());
        let inner = shape.part("Link.1");
        assert!(matches!(inner, Shape::Secret(_)), "{shape:?}");
        assert!(
            !shape.part("Link.0").field("nonce").is_secret(),
            "{shape:?}"
        );
    }

    #[test]
    fn a_secret_inside_a_rule_input_is_a_leak() {
        let load = |ty: &str, cond: &str| {
            let body = format!(
                "    rule load(v: {ty}) {{\n        ok: _ => if ({cond}) {{ true }} else {{ false }},\n    }}"
            );
            checker(HOLDERS, "ok: Bool", &body)
        };
        assert_leak("struct input", &load("Vault", "v.key == 0"));
        assert_leak("generic input", &load("Cell<Vault>", "v.val.key == 0"));
        let public = ct(&load("Vault", "v.nonce == 0"));
        assert!(public.is_ok(), "{public:?}");

        let named = checker(
            "",
            "ok: Bool",
            "    rule load(key: U64) {\n        ok: _ => if (key == 0) { true } else { false },\n    }",
        );
        assert_leak("input named by the claim", &named);
        let second = checker(
            "",
            "ok: Bool",
            "    rule load(n: U64, v: Vault) {\n        ok: _ => if (v.key == n) { true } else { false },\n    }",
        );
        assert_leak("second input", &second);
    }

    #[test]
    fn a_secret_input_stored_by_one_rule_and_tested_by_another_is_a_leak() {
        let body = |field: &str| {
            format!(
                "    rule load(v: Vault) {{\n        prev: _ => Option::Some(v),\n    }}\n    rule check() {{\n        prev: Option::Some(v),\n        ok: _ => if (v.{field} == 0) {{ true }} else {{ false }},\n    }}"
            )
        };
        let tapes = "prev: Option<Vault>, ok: Bool";
        assert_leak("stored input", &checker("", tapes, &body("key")));
        let public = ct(&checker("", tapes, &body("nonce")));
        assert!(public.is_ok(), "{public:?}");
    }

    #[test]
    fn a_tested_run_with_secret_arguments_is_reachable() {
        let core = checker(
            "test t { Checker::init({ ok: false }).load(new Vault { key: 5, nonce: 1 }) }",
            "ok: Bool",
            "    rule load(v: Vault) {\n        ok: _ => if (v.key == 0) { true } else { false },\n    }",
        );
        let leak = two_run_of(&core, None).leak.expect("leak");
        assert_eq!(leak.reachability, Reachability::Reached, "{leak}");
        assert!(leak.detail.contains("`load` on "), "{leak}");
    }

    #[test]
    fn a_secret_inside_a_typestate_payload_is_a_leak() {
        let body = |field: &str| {
            format!(
                "    states {{ Idle, Holding(Vault) }}\n    rule load(v: Vault): Idle -> Holding(v) {{\n    }}\n    rule check(): Holding(v) -> Idle {{\n        ok: _ => if (v.{field} == 0) {{ true }} else {{ false }},\n    }}"
            )
        };
        assert_leak("payload", &checker("", "ok: Bool", &body("key")));
        let public = ct(&checker("", "ok: Bool", &body("nonce")));
        assert!(public.is_ok(), "{public:?}");
    }

    #[test]
    fn a_tape_pattern_that_compares_with_a_secret_is_a_leak() {
        let core = checker(
            "",
            TAPES,
            "    rule check() {\n        key: k,\n        guess: k,\n        ok: _ => true,\n    }",
        );
        assert_leak("equality pattern", &core);
    }

    #[test]
    fn an_unbound_variable_is_an_error() {
        let core = checker("", TAPES, EQUALITY);
        let mut flow = Flow::new(&core, FlowMode::ConstantTime, "rule::t".to_owned());
        let ghost = VarId {
            id: 99,
            name_hint: "ghost".to_owned(),
        };
        let f = flow
            .eval(&Expr::Var(ghost, CoreTy::Bool))
            .expect_err("unbound");
        assert!(f.detail.contains("`ghost`"), "{f}");
    }

    /// A fold that moves a secret through `fields` accumulator fields, one per round.
    fn shifting_fold(fields: usize) -> CoreProgram {
        let list = |f: &dyn Fn(usize) -> String| (0..fields).map(f).collect::<Vec<_>>().join(", ");
        let decl = list(&|i| format!("f{i}: U64"));
        let zero = list(&|i| format!("f{i}: 0"));
        let shift = list(&|i| match i {
            0 => "f0: k".to_owned(),
            _ => format!("f{i}: acc.f{}", i - 1),
        });
        checker(
            &format!("pub struct Row {{ {decl} }}"),
            "key: U64, xs: List<U64>, ok: Bool",
            &format!(
                "    rule check() {{\n        key: k,\n        xs: l,\n        ok: _ => if (List::fold(l, new Row {{ {zero} }}, |acc, x| new Row {{ {shift} }}).f{} == 0) {{ true }} else {{ false }},\n    }}",
                fields - 1
            ),
        )
    }

    #[test]
    fn a_fold_is_analysed_to_its_fixed_point_or_is_inconclusive() {
        let f = ct(&shifting_fold(12)).expect_err("the secret reaches the last field");
        assert!(f.detail.contains("BranchOnSecret"), "{f}");
        let f = ct(&shifting_fold(FOLD_FIXPOINT_ROUNDS + 4)).expect_err("round cap");
        assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");
        assert!(f.detail.contains("did not reach a fixed point"), "{f}");
    }

    #[test]
    fn a_secret_carried_by_a_propagated_error_is_a_leak() {
        let relay = |body: &str| {
            checker(
                &format!(
                    "fn seal(k: U64) -> Result<U64, U64> {{ Result::Err(U64::wrapping_add(k, 7)) }}\n\
                     fn relay(k: U64) -> Result<U64, U64> {{ let v = seal(k)?; Result::Ok(v) }}\n\
                     fn relay_twice(k: U64) -> Result<U64, U64> {{ let v = relay(k)?; Result::Ok(v) }}\n\
                     fn hit(k: U64) -> Bool {{ {body} }}"
                ),
                "key: U64, ok: Bool",
                "    rule check() {\n        key: k,\n        ok: _ => hit(k),\n    }",
            )
        };
        for f in ["relay", "relay_twice"] {
            let leaky = relay(&format!(
                "match {f}(k) {{ Result::Ok(_) => false, Result::Err(e) => if (e == 1000) {{ true }} else {{ false }} }}"
            ));
            assert_static_leak(f, &leaky);
        }
        let public = relay("match relay(k) { Result::Ok(_) => false, Result::Err(e) => e == 1000 }");
        assert!(ct(&public).is_ok(), "{:?}", ct(&public));
    }

    #[test]
    fn an_early_return_under_a_secret_condition_reaches_the_disclosure() {
        let core = crate::lang::elaborate_spec(
            "pub struct Vault { key: U64, nonce: U64 }\n\
             pub fn stop() -> Result<U64, U64> { Result::Err(1) }\n\
             pub fn probe(s: Vault) -> Result<U64, U64> { let v = if (s.key == 0) { stop()? } else { 0 }; Result::Ok(s.nonce) }\n\
             pub transparent fn disclosed(s: Vault) -> U64 { match probe(s) { Result::Ok(n) => n, Result::Err(e) => e } }\n",
        )
        .expect("source");
        let shape = disclosure_flow(&core, &claim(), &mut BTreeSet::new()).expect("flow");
        assert_eq!(shape.origins(), claim().secrets);
    }

    #[test]
    fn a_quantifier_that_a_secret_element_can_stop_is_a_leak() {
        for quantifier in ["forall d in ds. d != 1000", "exists d in ds. d == 1000"] {
            let core = checker(
                "",
                TAPES,
                &format!(
                    "    rule check() {{\n        key: k,\n        guess: g,\n        ok: _ => {{ let ds = [U64::wrapping_add(k, 7), g]; ({quantifier}) }},\n    }}"
                ),
            );
            assert_static_leak(quantifier, &core);
        }
        let public = checker(
            "",
            TAPES,
            "    rule check() {\n        key: k,\n        guess: g,\n        ok: _ => { let ds = [g, 3]; (forall d in ds. d != 1000) == (k == g) },\n    }",
        );
        assert!(ct(&public).is_ok(), "{:?}", ct(&public));
    }

    #[test]
    fn a_secret_that_reaches_an_emitted_event_is_a_leak() {
        let emitting = |event: &str| {
            crate::lang::elaborate_spec(&format!(
                "pub enum Ev {{ Hit(Bool) }}\n\
                 pub machine Checker emits Ev {{\n    tapes {{ {TAPES} }}\n    rule check() {{\n        key: k,\n        guess: g,\n        ok: _ => k == g,\n    }} where {{\n        emit Ev::Hit({event});\n    }}\n}}\n"
            ))
            .expect("source")
        };
        let leaky = emitting("U64::wrapping_add(k, 7) == 1000");
        assert_static_leak("emit", &leaky);
        let f = ct(&leaky).expect_err("leak");
        assert!(f.detail.contains("emitted event"), "{f}");
        let public = emitting("U64::wrapping_add(g, 7) == 1000");
        assert!(ct(&public).is_ok(), "{:?}", ct(&public));
    }

    #[test]
    fn q6_requires_every_secret_in_the_disclosure_and_in_the_machine() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        let program = |tape: &str| {
            crate::lang::elaborate_spec(&format!(
                "pub struct Creds {{ pin: U64, salt: U64 }}\n\
                 pub struct Vault {{ creds: Creds, nonce: U64 }}\n\
                 pub transparent fn disclosed(s: Vault) -> U64 {{ s.nonce }}\n\
                 pub machine Checker {{\n    tapes {{ {tape}, own: U64, ok: Bool }}\n    rule check() {{\n        own: o,\n        ok: _ => o == 0,\n    }}\n}}\n"
            ))
            .expect("source")
        };
        let claim = |secret: &str| CtClaim {
            secrets: BTreeSet::from([secret.to_owned()]),
            ..machine_claim()
        };
        let nested = program("v: Vault");
        for (secret, side) in [
            ("creds.pin", "of machine"),
            ("v.creds.pin", "of disclosure"),
            ("own", "of disclosure"),
        ] {
            let f = q6_failure(&nested, &claim(secret));
            assert_eq!(f.witness.as_deref(), Some(secret), "{f}");
            assert!(f.detail.contains(side), "{secret}: {f}");
        }
        for (core, secret) in [(nested, "pin"), (program("creds: Creds"), "creds.pin")] {
            let r = super::super::q6_ct_canaries(&core, Some(&claim(secret)));
            assert!(r.is_ok(), "{secret}: {r:?}");
        }
    }
}
