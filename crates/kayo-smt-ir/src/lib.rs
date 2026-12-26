#![forbid(unsafe_code)]
//! Close typed expressions over SSA inputs before the borrowed type table expires.
//! Arithmetic follows the runtime tag of each operand. In particular, contextual
//! typing alone does not narrow a literal. Only runtime coercion sites do that.
//! The emitter below this boundary can see only closed expressions and queries.

use kayo_lang_core::lang::core_ir::CoreTy as Ty;
use kayo_lang_core::lang::core_ir::{
    BinOp, Expr, FieldPat, LawBody, Param, Pat, RuleDecl, StatePat, TypeExpr, UnOp, WhereClause,
};
use kayo_lang_core::lang::core_ir::{
    ConstNatExpr, CoreGenericArg, CoreGenericParam, CoreMachine, CoreProgram, FloatWidth, FnEffects,
    IntWidth, OverlapSummary,
};
use std::collections::BTreeMap;

mod emit;
#[doc(hidden)]
pub mod prims;
#[doc(hidden)]
pub mod properties;
use kayo_lang_core::lang::core_ir::BuiltinOp as B;
use FloatWidth as FW;
use IntWidth as W;
use SmtExpr as E;
#[doc(hidden)]
pub use emit::{Z3_DEFAULT_RLIMIT, Z3_ENC_VERSION};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmtSort {
    Bool,
    Int(W),
    Float(FW),
}

impl SmtSort {
    const fn int_width(self) -> Option<W> {
        match self {
            Self::Int(w) => Some(w),
            Self::Bool | Self::Float(_) => None,
        }
    }

    const fn float_width(self) -> Option<FW> {
        match self {
            Self::Float(w) => Some(w),
            Self::Bool | Self::Int(_) => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmtFloatUnaryOp {
    FromBits,
    ToBits,
    IsNaN,
    IsInfinite,
    Neg,
    Abs,
    Sqrt,
    ToF64,
    ToF32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmtFloatBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    IeeeEq,
    IeeeLt,
    IeeeLe,
    IeeeGt,
    IeeeGe,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SmtVarId(usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmtBoolOp {
    And,
    Or,
    Implies,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmtCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmtArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    TruncDiv,
    TruncRem,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmtBvOp {
    Clz,
    Ctz,
    Popcnt,
    Rotl,
    Rotr,
    LtS,
    LeS,
    GtS,
    GeS,
    DivS,
    RemS,
    ShrSMasked,
    ShrSSat,
    Sext,
}

impl SmtBvOp {
    const fn of(op: B) -> Option<(Self, Mode)> {
        Some(match op {
            B::IntClz(_) => (Self::Clz, Mode::Wrapping),
            B::IntCtz(_) => (Self::Ctz, Mode::Wrapping),
            B::IntPopcnt(_) => (Self::Popcnt, Mode::Wrapping),
            B::IntRotl(_) => (Self::Rotl, Mode::Wrapping),
            B::IntRotr(_) => (Self::Rotr, Mode::Wrapping),
            B::IntLtS(_) => (Self::LtS, Mode::Wrapping),
            B::IntLeS(_) => (Self::LeS, Mode::Wrapping),
            B::IntGtS(_) => (Self::GtS, Mode::Wrapping),
            B::IntGeS(_) => (Self::GeS, Mode::Wrapping),
            B::IntDivS(_) => (Self::DivS, Mode::Checked),
            B::IntRemS(_) => (Self::RemS, Mode::Checked),
            B::IntCheckedDivS(_) => (Self::DivS, Mode::Optional),
            B::IntCheckedRemS(_) => (Self::RemS, Mode::Optional),
            B::IntShrSMasked(_) => (Self::ShrSMasked, Mode::Wrapping),
            B::IntShrSSat(_) => (Self::ShrSSat, Mode::Wrapping),
            B::IntSext(_) => (Self::Sext, Mode::Checked),
            _ => return None,
        })
    }

    const fn is_comparison(self) -> bool {
        matches!(self, Self::LtS | Self::LeS | Self::GtS | Self::GeS)
    }

    const fn arity(self) -> usize {
        match self {
            Self::Clz | Self::Ctz | Self::Popcnt => 1,
            _ => 2,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Checked,
    Wrapping,
    Optional,
}
#[derive(Clone, Debug, PartialEq, Eq)]
enum SmtOption {
    None(W),
    Some(Box<SmtExpr>),
    Payload(Box<SmtExpr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SmtExpr {
    Var(SmtVarId, SmtSort),
    IntLit(String, IntWidth),
    FloatLit(FloatWidth, u64),
    BoolLit(bool),
    Outcome(Vec<SmtExpr>),
    Exists(Vec<(SmtVarId, SmtSort)>, Box<SmtExpr>),
    Bits(BinOp, W, Box<SmtExpr>, Box<SmtExpr>),
    Not(Box<SmtExpr>),
    BoolBin(SmtBoolOp, Box<SmtExpr>, Box<SmtExpr>),
    Cmp(SmtCmpOp, Box<SmtExpr>, Box<SmtExpr>),
    Arith(Mode, SmtArithOp, IntWidth, Box<SmtExpr>, Box<SmtExpr>),
    FloatUnary(SmtFloatUnaryOp, FloatWidth, Box<SmtExpr>),
    FloatBin(SmtFloatBinOp, FloatWidth, Box<SmtExpr>, Box<SmtExpr>),
    Apply(usize, SmtSort, Vec<SmtExpr>),
    Optional(SmtOption),
    Coerce(IntWidth, IntWidth, Box<SmtExpr>),
    Ite(Box<SmtExpr>, Box<SmtExpr>, Box<SmtExpr>),
    Let(SmtVarId, SmtSort, Box<SmtExpr>, Box<SmtExpr>),
    Bv(Mode, SmtBvOp, W, Vec<SmtExpr>),
    /// `undef(label)`: a check that always fails, and an arbitrary value of the result sort.
    Undef(String, Box<SmtExpr>),
    /// A partial value: `value` denotes only where `defined` holds. The encoder asserts
    /// `(=> path defined)` at the position where the node is reached, so a `?` under a
    /// short-circuit or a conditional branch constrains only that branch.
    Partial {
        value: Box<SmtExpr>,
        defined: Box<SmtExpr>,
    },
}

/// Arithmetic mode and operator of a width-qualified arithmetic builtin.
const fn arith_builtin(op: B) -> Option<(Mode, SmtArithOp)> {
    Some(match op {
        B::IntCheckedDiv(_) => (Mode::Optional, SmtArithOp::Div),
        B::IntCheckedRem(_) => (Mode::Optional, SmtArithOp::Rem),
        B::IntTruncDiv(_) => (Mode::Checked, SmtArithOp::TruncDiv),
        B::IntTruncRem(_) => (Mode::Checked, SmtArithOp::TruncRem),
        B::IntWrappingAdd(_) => (Mode::Wrapping, SmtArithOp::Add),
        B::IntWrappingSub(_) => (Mode::Wrapping, SmtArithOp::Sub),
        B::IntWrappingMul(_) => (Mode::Wrapping, SmtArithOp::Mul),
        _ => return None,
    })
}

fn scalar(ty: &TypeExpr) -> Result<SmtSort, ()> {
    use TypeExpr as T;
    match ty {
        T::Bool => Ok(SmtSort::Bool),
        T::Int | T::U8 | T::U16 | T::U32 | T::U64 | T::I64 | T::U256 => {
            Ok(SmtSort::Int(W::from_type(ty)))
        }
        T::F32 => Ok(SmtSort::Float(FW::F32)),
        T::F64 => Ok(SmtSort::Float(FW::F64)),
        T::Unit
        | T::Bytes
        | T::Str
        | T::Option(..)
        | T::Result(..)
        | T::List(..)
        | T::Trace(..)
        | T::Map(..)
        | T::Set(..)
        | T::Pool(..)
        | T::Tuple(..)
        | T::Named(..)
        | T::ConstNat(..)
        | T::MachineStates(..) => Err(()),
    }
}

impl E {
    fn sort(&self) -> SmtSort {
        match self {
            Self::Var(_, s) | Self::Apply(_, s, _) => *s,
            Self::Bits(_, w, ..)
            | Self::IntLit(_, w)
            | Self::Arith(_, _, w, ..)
            | Self::Optional(SmtOption::None(w))
            | Self::Coerce(_, w, _) => SmtSort::Int(*w),
            Self::FloatLit(fw, _) => SmtSort::Float(*fw),
            Self::FloatUnary(op, fw, _) => match op {
                SmtFloatUnaryOp::ToBits => SmtSort::Int(match fw {
                    FW::F32 => W::U32,
                    FW::F64 => W::U64,
                }),
                SmtFloatUnaryOp::IsNaN | SmtFloatUnaryOp::IsInfinite => SmtSort::Bool,
                SmtFloatUnaryOp::FromBits
                | SmtFloatUnaryOp::Neg
                | SmtFloatUnaryOp::Abs
                | SmtFloatUnaryOp::Sqrt => SmtSort::Float(*fw),
                SmtFloatUnaryOp::ToF64 => SmtSort::Float(FW::F64),
                SmtFloatUnaryOp::ToF32 => SmtSort::Float(FW::F32),
            },
            Self::FloatBin(op, fw, ..) => match op {
                SmtFloatBinOp::Add
                | SmtFloatBinOp::Sub
                | SmtFloatBinOp::Mul
                | SmtFloatBinOp::Div
                | SmtFloatBinOp::Rem => SmtSort::Float(*fw),
                SmtFloatBinOp::IeeeEq
                | SmtFloatBinOp::IeeeLt
                | SmtFloatBinOp::IeeeLe
                | SmtFloatBinOp::IeeeGt
                | SmtFloatBinOp::IeeeGe => SmtSort::Bool,
            },
            Self::Optional(SmtOption::Some(e) | SmtOption::Payload(e)) | Self::Undef(_, e) => {
                e.sort()
            }
            Self::Outcome(_) => SmtSort::Int(W::Int),
            Self::Exists(..)
            | Self::BoolLit(_)
            | Self::Not(_)
            | Self::BoolBin(..)
            | Self::Cmp(..) => SmtSort::Bool,
            Self::Ite(_, t, _) | Self::Let(_, _, _, t) | Self::Partial { value: t, .. } => {
                t.sort()
            }
            Self::Bv(_, op, w, _) => {
                if op.is_comparison() {
                    SmtSort::Bool
                } else {
                    SmtSort::Int(*w)
                }
            }
        }
    }
    fn width(&self) -> Option<W> {
        self.sort().int_width()
    }
    fn coerce(self, ty: &TypeExpr) -> Option<Self> {
        if let TypeExpr::Option(inner) = ty {
            return (scalar(inner).ok()? == self.sort()).then_some(self);
        }
        let dst = scalar(ty).ok()?;
        if self.sort() == dst {
            return Some(self);
        }
        let (SmtSort::Int(src), SmtSort::Int(dst)) = (self.sort(), dst) else {
            return None;
        };
        Some(Self::Coerce(src, dst, self.into()))
    }
    fn equal(self, rhs: Self) -> Self {
        Self::Cmp(SmtCmpOp::Eq, self.into(), rhs.into())
    }
    fn variable(id: SmtVarId, s: SmtSort) -> Self {
        match s {
            SmtSort::Bool => Self::Var(id, SmtSort::Int(W::U8)).equal(Self::IntLit("1".into(), W::U8)),
            other => Self::Var(id, other),
        }
    }
    fn bind(self, id: SmtVarId, body: Self) -> Self {
        let sort = self.sort();
        match sort {
            SmtSort::Bool => {
                let v = Self::Ite(
                    self.into(),
                    Self::IntLit("1".into(), W::U8).into(),
                    Self::IntLit("0".into(), W::U8).into(),
                );
                Self::Let(id, SmtSort::Int(W::U8), v.into(), body.into())
            }
            other => Self::Let(id, other, self.into(), body.into()),
        }
    }
    fn binary(op: BinOp, mut a: Self, mut b: Self) -> Option<Self> {
        use BinOp as B;
        let (sa, sb) = (a.sort(), b.sort());
        if let (SmtSort::Float(fa), SmtSort::Float(fb)) = (sa, sb) {
            if fa != fb {
                return None;
            }
            let (a, b) = (a.into(), b.into());
            return Some(match op {
                B::Add => Self::FloatBin(SmtFloatBinOp::Add, fa, a, b),
                B::Sub => Self::FloatBin(SmtFloatBinOp::Sub, fa, a, b),
                B::Mul => Self::FloatBin(SmtFloatBinOp::Mul, fa, a, b),
                B::Div => Self::FloatBin(SmtFloatBinOp::Div, fa, a, b),
                B::Rem => Self::FloatBin(SmtFloatBinOp::Rem, fa, a, b),
                B::Eq => Self::Cmp(SmtCmpOp::Eq, a, b),
                B::Ne => Self::Cmp(SmtCmpOp::Ne, a, b),
                B::Lt => Self::Cmp(SmtCmpOp::Lt, a, b),
                B::Le => Self::Cmp(SmtCmpOp::Le, a, b),
                B::Gt => Self::Cmp(SmtCmpOp::Gt, a, b),
                B::Ge => Self::Cmp(SmtCmpOp::Ge, a, b),
                _ => return None,
            });
        }
        if sa.float_width().is_some() || sb.float_width().is_some() {
            return None;
        }
        let (x, y) = (sa.int_width(), sb.int_width());
        if x.is_none() != y.is_none() {
            return None;
        }
        if !matches!(op, B::Eq | B::Ne) && (x == Some(W::U256) || y == Some(W::U256)) {
            a = a.coerce(&TypeExpr::U256)?;
            b = b.coerce(&TypeExpr::U256)?;
        }
        let width = a.width().zip(b.width()).map(|(l, r)| l.binary(r));
        let (a, b) = (a.into(), b.into());
        Some(match op {
            B::Add => Self::Arith(Mode::Checked, SmtArithOp::Add, width?, a, b),
            B::Sub => Self::Arith(Mode::Checked, SmtArithOp::Sub, width?, a, b),
            B::Mul => Self::Arith(Mode::Checked, SmtArithOp::Mul, width?, a, b),
            B::Div => Self::Arith(Mode::Checked, SmtArithOp::Div, width?, a, b),
            B::Rem => Self::Arith(Mode::Checked, SmtArithOp::Rem, width?, a, b),
            B::Eq => Self::Cmp(SmtCmpOp::Eq, a, b),
            B::Ne => Self::Cmp(SmtCmpOp::Ne, a, b),
            B::Lt => Self::Cmp(SmtCmpOp::Lt, a, b),
            B::Le => Self::Cmp(SmtCmpOp::Le, a, b),
            B::Gt => Self::Cmp(SmtCmpOp::Gt, a, b),
            B::Ge => Self::Cmp(SmtCmpOp::Ge, a, b),
            B::And => Self::BoolBin(SmtBoolOp::And, a, b),
            B::Or => Self::BoolBin(SmtBoolOp::Or, a, b),
            B::Implies => Self::BoolBin(SmtBoolOp::Implies, a, b),
            B::BitAnd | B::BitOr | B::BitXor
                if matches!(width?, W::U8 | W::U16 | W::U32 | W::U64 | W::U256) =>
            {
                Self::Bits(op, width?, a, b)
            }
            _ => return None,
        })
    }
}

#[doc(hidden)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Query {
    functions: Vec<(String, Vec<SmtSort>, SmtSort)>,
    inputs: Vec<(SmtVarId, SmtSort)>,
    guards: Vec<E>,
    updates: Vec<(Option<E>, E)>,
    goal: Option<E>,
}

#[doc(hidden)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Plan {
    pub digest: String,
    pub laws: Vec<Law>,
    pub pairs: Vec<Pair>,
    pub bounds: Vec<(String, Query)>,
    pub unsupported_bounds: Vec<String>,
}
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Law {
    pub name: String,
    pub cases: Option<Vec<(String, Query)>>,
}
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pair {
    pub machine: String,
    pub a: String,
    pub b: String,
    pub query: Option<Query>,
    pub abstracted: bool,
    pub syntactic_disjoint: bool,
}

#[derive(Clone, PartialEq, Eq)]
enum Binding {
    Scalar(E),
    Tape(String),
    Snapshot(BTreeMap<String, E>),
}
type Scope = BTreeMap<u32, Binding>;
type Tapes = BTreeMap<String, Binding>;

impl Binding {
    fn expr(&self) -> Option<E> {
        match self {
            Self::Scalar(e) => Some(e.clone()),
            Self::Tape(_) | Self::Snapshot(_) => None,
        }
    }
}

struct Observations<'a> {
    effects: &'a BTreeMap<String, FnEffects>,
}

#[expect(clippy::struct_excessive_bools, reason = "independent SMT lowering mode flags")]
struct Lower<'a> {
    core: &'a CoreProgram,
    query: Query,
    next: usize,
    fuel: usize,
    shared: Option<BTreeMap<String, E>>,
    allow_bitwise: bool,
    projected_pattern: bool,
    ignore_emit: bool,
    abstract_non_scalar: bool,
    observations: Option<Observations<'a>>,
    /// Value of every const parameter in scope.
    nats: BTreeMap<String, E>,
}

impl<'a> Lower<'a> {
    fn new(core: &'a CoreProgram) -> Self {
        Self {
            core,
            query: Query::default(),
            next: 0,
            fuel: 4096,
            observations: None,
            shared: None,
            allow_bitwise: false,
            projected_pattern: false,
            ignore_emit: false,
            abstract_non_scalar: false,
            nats: BTreeMap::new(),
        }
    }

    /// Context for one rule-overlap pair: both rules read the same pre-state, so state payload
    /// inputs are shared (keyed by variant) instead of minted per rule.
    fn pair(core: &'a CoreProgram) -> Self {
        let mut ctx = Self::new(core);
        ctx.shared = Some(BTreeMap::new());
        ctx.ignore_emit = true;
        ctx.observations = Some(Observations {
            effects: &core.fn_effects,
        });
        ctx
    }
    fn fresh(&mut self) -> SmtVarId {
        self.next += 1;
        SmtVarId(self.next)
    }
    fn input(&mut self, ty: &TypeExpr) -> Option<E> {
        let w = scalar(ty).ok()?;
        let id = self.fresh();
        self.query.inputs.push((id, w));
        Some(E::variable(id, w))
    }
    fn params(&mut self, params: &[Param]) -> Option<Scope> {
        params
            .iter()
            .map(|p| Some((p.id, Binding::Scalar(self.input(&p.ty)?))))
            .collect()
    }

    /// Declares every const parameter of `params` as an input of at least its minimum.
    fn const_params(&mut self, params: &[CoreGenericParam]) -> Option<()> {
        for p in params {
            if let CoreGenericParam::ConstNat { name, min } = p {
                let n = self.input(&TypeExpr::Int)?;
                let min = E::IntLit(min.to_string(), W::Int);
                self.query
                    .guards
                    .push(E::Cmp(SmtCmpOp::Ge, n.clone().into(), min.into()));
                self.nats.insert(name.clone(), n);
            }
        }
        Some(())
    }

    /// The linear form `e` over the const parameters in scope.
    fn const_nat(&self, e: &ConstNatExpr) -> Option<E> {
        let lit = |n: i64| E::IntLit(n.to_string(), W::Int);
        let mut sum = lit(e.constant());
        for (name, coeff) in e.terms() {
            let n = self.nats.get(name)?.clone();
            sum = E::binary(BinOp::Add, sum, E::binary(BinOp::Mul, lit(*coeff), n)?)?;
        }
        Some(sum)
    }

    /// Values of the const parameters of `f` applied to `args`; `None` when `args` does not have
    /// one argument of the declared kind for every const parameter.
    fn const_args(
        &self,
        f: &kayo_lang_core::lang::core_ir::FnDecl,
        args: &[CoreGenericArg],
    ) -> Option<BTreeMap<String, E>> {
        if !f.generic_params.iter().any(CoreGenericParam::is_const_nat) {
            return Some(BTreeMap::new());
        }
        if args.len() != f.generic_params.len() {
            return None;
        }
        let consts = f.generic_params.iter().zip(args).filter(|(p, _)| p.is_const_nat());
        consts
            .map(|(p, arg)| match arg {
                CoreGenericArg::Nat(e) => Some((p.name().to_owned(), self.const_nat(e)?)),
                CoreGenericArg::Type(_) => None,
            })
            .collect()
    }

    fn application(&mut self, name: String, args: Vec<E>, sort: SmtSort) -> Option<E> {
        self.observations.as_ref()?;
        let sig = (name, args.iter().map(E::sort).collect(), sort);
        let functions = &mut self.query.functions;
        let id = functions.iter().position(|f| *f == sig).unwrap_or_else(|| {
            functions.push(sig);
            functions.len() - 1
        });
        Some(E::Apply(id, sort, args))
    }

    fn observe(
        &mut self,
        name: String,
        args: &[Expr],
        ret: &TypeExpr,
        env: &Scope,
        depth: usize,
    ) -> Option<E> {
        self.observations.as_ref()?;
        let inputs = args
            .iter()
            .map(|arg| self.lower_to_smt_ir(arg, env, depth + 1))
            .collect::<Option<Vec<_>>>()?;
        let width = match scalar(ret) {
            Ok(w) => w,
            Err(()) if self.abstract_non_scalar => SmtSort::Int(W::Int),
            Err(()) => return None,
        };
        self.application(name, inputs, width)
    }

    fn inline(
        &mut self,
        f: &kayo_lang_core::lang::core_ir::FnDecl,
        result: &Ty,
        nats: BTreeMap<String, E>,
        args: &[Expr],
        env: &Scope,
        depth: usize,
    ) -> Option<E> {
        if f.decreases.is_some() || f.requires.is_some() {
            return None;
        }
        let instantiated = result.repr()?;
        let generic =
            matches!(&f.ret_ty,TypeExpr::Named(n,ts) if ts.is_empty() && f.has_generic_param(n));
        let ret = if generic {
            self.observations.as_ref()?;
            scalar(&instantiated).ok()?;
            &instantiated
        } else {
            &f.ret_ty
        };
        if f.params
            .iter()
            .any(|p| scalar(&p.ty).is_err() && !(generic && p.ty == f.ret_ty))
        {
            return None;
        }
        let mut scope = Scope::new();
        let mut bindings = Vec::new();
        for (p, arg) in f.params.iter().zip(args) {
            let raw = self.lower_to_smt_ir(arg, env, depth)?;
            let val = if generic && p.ty == f.ret_ty {
                if raw.sort() != scalar(ret).ok()? {
                    return None;
                }
                raw
            } else {
                raw.coerce(&p.ty)?
            };
            let id = self.fresh();
            scope.insert(p.id, Binding::Scalar(E::variable(id, val.sort())));
            bindings.push((id, val));
        }
        let caller = std::mem::replace(&mut self.nats, nats);
        let raw = self.lower_to_smt_ir(&f.body, &scope, depth);
        self.nats = caller;
        let raw = raw?;
        if generic && raw.sort() != scalar(ret).ok()? {
            return None;
        }
        let mut body = raw.coerce(ret)?;
        for (id, val) in bindings.into_iter().rev() {
            body = val.bind(id, body);
        }
        Some(body)
    }

    fn float_op(&mut self, op: B, args: &[Expr], env: &Scope, depth: usize) -> Option<E> {
        let (uop, fw) = match op {
            B::FloatFromBits(w) => (SmtFloatUnaryOp::FromBits, w),
            B::FloatToBits(w) => (SmtFloatUnaryOp::ToBits, w),
            B::FloatIsNaN(w) => (SmtFloatUnaryOp::IsNaN, w),
            B::FloatIsInfinite(w) => (SmtFloatUnaryOp::IsInfinite, w),
            B::FloatNeg(w) => (SmtFloatUnaryOp::Neg, w),
            B::FloatAbs(w) => (SmtFloatUnaryOp::Abs, w),
            B::FloatSqrt(w) => (SmtFloatUnaryOp::Sqrt, w),
            B::FloatCast(FW::F32, FW::F64) => (SmtFloatUnaryOp::ToF64, FW::F32),
            B::FloatCast(FW::F64, FW::F32) => (SmtFloatUnaryOp::ToF32, FW::F64),
            _ => {
                let (bop, fw) = match op {
                    B::FloatAdd(w) => (SmtFloatBinOp::Add, w),
                    B::FloatSub(w) => (SmtFloatBinOp::Sub, w),
                    B::FloatMul(w) => (SmtFloatBinOp::Mul, w),
                    B::FloatDiv(w) => (SmtFloatBinOp::Div, w),
                    B::FloatRem(w) => (SmtFloatBinOp::Rem, w),
                    B::FloatIeeeEq(w) => (SmtFloatBinOp::IeeeEq, w),
                    B::FloatIeeeLt(w) => (SmtFloatBinOp::IeeeLt, w),
                    B::FloatIeeeLe(w) => (SmtFloatBinOp::IeeeLe, w),
                    B::FloatIeeeGt(w) => (SmtFloatBinOp::IeeeGt, w),
                    B::FloatIeeeGe(w) => (SmtFloatBinOp::IeeeGe, w),
                    _ => return None,
                };
                let [a, b] = args else { return None };
                let la = self.lower_to_smt_ir(a, env, depth)?;
                let lb = self.lower_to_smt_ir(b, env, depth)?;
                if la.sort() != SmtSort::Float(fw) || lb.sort() != SmtSort::Float(fw) {
                    return None;
                }
                return Some(E::FloatBin(bop, fw, la.into(), lb.into()));
            }
        };
        let [a] = args else { return None };
        let la = self.lower_to_smt_ir(a, env, depth)?;
        let expected_arg = match uop {
            SmtFloatUnaryOp::FromBits => SmtSort::Int(match fw {
                FW::F32 => W::U32,
                FW::F64 => W::U64,
            }),
            _ => SmtSort::Float(fw),
        };
        let la = if uop == SmtFloatUnaryOp::FromBits {
            la.coerce(&match fw {
                FW::F32 => TypeExpr::U32,
                FW::F64 => TypeExpr::U64,
            })?
        } else {
            if la.sort() != expected_arg {
                return None;
            }
            la
        };
        Some(E::FloatUnary(uop, fw, la.into()))
    }

    fn width_op(&mut self, op: B, args: &[Expr], env: &Scope, depth: usize) -> Option<E> {
        if let Some(e) = self.float_op(op, args, env, depth) {
            return Some(e);
        }
        if let Some((bv, mode)) = SmtBvOp::of(op) {
            let w = op.width()?;
            if !w.supports_fixed_width_bits() || args.len() != bv.arity() {
                return None;
            }
            let mut lowered = Vec::with_capacity(args.len());
            for (i, arg) in args.iter().enumerate() {
                let raw = self.lower_to_smt_ir(arg, env, depth)?;
                let target = if bv == SmtBvOp::Sext && i == 1 {
                    TypeExpr::U32
                } else {
                    w.to_type_expr()
                };
                lowered.push(raw.coerce(&target)?);
            }
            return Some(E::Bv(mode, bv, w, lowered));
        }
        let [a, b] = args else { return None };
        let w = op.width()?;
        let (mode, op) = arith_builtin(op)?;
        let mut a = self.lower_to_smt_ir(a, env, depth)?;
        let mut b = self.lower_to_smt_ir(b, env, depth)?;
        if w == W::U256 {
            a = a.coerce(&TypeExpr::U256)?;
            b = b.coerce(&TypeExpr::U256)?;
        } else if a.width()? == W::U256 || b.width()? == W::U256 {
            return None;
        }
        Some(E::Arith(mode, op, w, a.into(), b.into()))
    }

    #[expect(clippy::too_many_lines)]
    fn lower_to_smt_ir(&mut self, expr: &Expr, env: &Scope, depth: usize) -> Option<E> {
        if depth > 48 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;

        let ty = expr.ty();
        let numeric_option = matches!(ty, Ty::Option(inner) if matches!(**inner, Ty::Int(_)));
        if !numeric_option
            && self.observations.is_none()
            && !matches!(ty, Ty::Int(_) | Ty::Float(_) | Ty::Bool)
        {
            return None;
        }
        let depth = depth + 1;
        let result = match expr {
            Expr::Str(s, _) => {
                return self.application(format!("str:{s}"), vec![], SmtSort::Int(W::Int));
            }
            Expr::BigInt(n, _) => E::IntLit(
                n.clone(),
                if let Ty::Int(w) = ty { *w } else { return None },
            ),
            Expr::Int(n, _) => E::IntLit(
                n.to_string(),
                if let Ty::Int(w) = ty { *w } else { return None },
            ),
            Expr::Float(w, bits, _) => E::FloatLit(*w, *bits),
            Expr::Some(x, _) => {
                if !numeric_option {
                    return None;
                }
                E::Optional(SmtOption::Some(self.lower_to_smt_ir(x, env, depth)?.into()))
            }
            Expr::None(_) if self.abstract_non_scalar => {
                return self.application("opt:none".to_owned(), vec![], SmtSort::Int(W::Int));
            }
            Expr::None(_) => {
                let Ty::Option(inner) = ty else { return None };
                let Ty::Int(w) = **inner else { return None };
                E::Optional(SmtOption::None(w))
            }
            Expr::Bool(v, _) => E::BoolLit(*v),
            Expr::Var(n, _) => {
                let v = env.get(&n.id)?;
                if let Binding::Tape(t) = v {
                    if matches!(ty, Ty::Option(_)) && !self.abstract_non_scalar {
                        return None;
                    }
                    return self.application(format!("tape:{t}"), vec![], SmtSort::Int(W::Int));
                }
                v.expr()?
            }
            Expr::Const(n, _) => {
                let kayo_lang_core::lang::core_ir::CoreConst { ty, value, .. } =
                    self.core.consts.iter().find(|c| c.name == *n)?;
                self.lower_to_smt_ir(value, &Scope::new(), depth)?
                    .coerce(ty)?
            }
            Expr::Coerce { src, value, .. } => self
                .lower_to_smt_ir(value, env, depth)?
                .coerce(&src.repr())?
                .coerce(&ty.repr()?)?,
            Expr::Field { base, field, .. } => {
                if let Expr::Field {
                    base: inner_base,
                    field: mid,
                    ..
                } = base.as_ref()
                    && let Expr::Var(name, _) = inner_base.as_ref()
                    && let Some(Binding::Snapshot(tapes)) = env.get(&name.id)
                    && mid == "tapes"
                {
                    tapes.get(field)?.clone()
                } else if self.abstract_non_scalar {
                    let b = self.lower_to_smt_ir(base, env, depth)?;
                    let sort = ty
                        .repr()
                        .and_then(|t| scalar(&t).ok())
                        .unwrap_or(SmtSort::Int(W::Int));
                    return self.application(format!("field:{field}"), vec![b], sort);
                } else {
                    return None;
                }
            }
            Expr::Unary { op, expr, .. } => {
                let a = self.lower_to_smt_ir(expr, env, depth)?;
                match op {
                    UnOp::Not => E::Not(a.into()),
                    UnOp::Neg => {
                        if let Some(fw) = a.sort().float_width() {
                            E::FloatUnary(SmtFloatUnaryOp::Neg, fw, a.into())
                        } else {
                            if a.width() == Some(W::U256) {
                                return None;
                            }
                            E::binary(BinOp::Sub, E::IntLit("0".into(), W::Int), a)?
                        }
                    }
                }
            }
            Expr::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne),
                lhs,
                rhs,
                ..
            } if self.abstract_non_scalar
                && (matches!(lhs.as_ref(), Expr::None(_))
                    || matches!(rhs.as_ref(), Expr::None(_))) =>
            {
                let other = if matches!(lhs.as_ref(), Expr::None(_)) {
                    rhs
                } else {
                    lhs
                };
                let ov = self.lower_to_smt_ir(other, env, depth)?;
                let is_some = self.application("opt:some".to_owned(), vec![ov], SmtSort::Bool)?;
                return Some(if *op == BinOp::Eq {
                    E::Not(is_some.into())
                } else {
                    is_some
                });
            }
            Expr::Binary {
                op: BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor,
                ..
            } if !self.allow_bitwise => return None,
            Expr::Binary { op, lhs, rhs, .. } => E::binary(
                *op,
                self.lower_to_smt_ir(lhs, env, depth)?,
                self.lower_to_smt_ir(rhs, env, depth)?,
            )?,
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                let c = self.lower_to_smt_ir(cond, env, depth)?;
                let t = self.lower_to_smt_ir(then_br, env, depth)?;
                let e = self.lower_to_smt_ir(else_br, env, depth)?;
                if t.sort() != e.sort() {
                    return None;
                }
                E::Ite(c.into(), t.into(), e.into())
            }
            Expr::IsPat { expr, pat, .. } => {
                if !matches!(pat, Pat::Some(..) | Pat::None) {
                    return None;
                }
                let value = self.lower_to_smt_ir(expr, env, depth)?;
                let id = self.fresh();
                let var = Binding::Scalar(E::variable(id, value.sort()));
                let start = self.query.guards.len();
                self.pattern(pat, &var, &mut Scope::new())?;
                let test = self
                    .query
                    .guards
                    .split_off(start)
                    .into_iter()
                    .reduce(|a, b| E::BoolBin(SmtBoolOp::And, a.into(), b.into()))?;
                value.bind(id, test)
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                if self.abstract_non_scalar
                    && let Some(e) = self.lower_abstract_match(scrutinee, arms, ty, env, depth)
                {
                    return Some(e);
                }
                let value = self.lower_to_smt_ir(scrutinee, env, depth)?;
                let id = self.fresh();
                let var = Binding::Scalar(E::variable(id, value.sort()));
                let mut result: Option<E> = None;
                for (pat, arm) in arms.iter().rev() {
                    let mut bindings = Scope::new();
                    let start = self.query.guards.len();
                    self.pattern(pat, &var, &mut bindings)?;
                    let tests = self.query.guards.split_off(start);
                    let mut scope = env.clone();
                    scope.extend(bindings);
                    let branch = self.lower_to_smt_ir(arm, &scope, depth)?;
                    result = Some(if let Some(other) = result {
                        if other.sort() != branch.sort() {
                            return None;
                        }
                        let test = tests
                            .into_iter()
                            .reduce(|a, b| E::BoolBin(SmtBoolOp::And, a.into(), b.into()))
                            .unwrap_or(E::BoolLit(true));
                        E::Ite(test.into(), branch.into(), other.into())
                    } else {
                        let exhaustive_option = matches!(arms.as_slice(),
                            [(Pat::Some(x), _), (Pat::None, _)] |
                            [(Pat::None, _), (Pat::Some(x), _)]
                            if matches!(**x, Pat::Bind(..) | Pat::Wild));
                        if !tests.is_empty() && !exhaustive_option {
                            return None;
                        }
                        branch
                    });
                }
                value.bind(id, result?)
            }
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => {
                let mut val = self.lower_to_smt_ir(value, env, depth)?;
                if let Some(ann) = ty {
                    val = val.coerce(ann)?;
                }
                let mut scope = env.clone();
                let id = self.fresh();
                if let Pat::Bind(n) = pat {
                    scope.insert(n.id, Binding::Scalar(E::variable(id, val.sort())));
                } else if !matches!(pat, Pat::Wild) {
                    return None;
                }
                val.bind(id, self.lower_to_smt_ir(body, &scope, depth)?)
            }
            Expr::Call {
                callee,
                generic_args,
                args,
                ..
            } => {
                let f = self.core.fns.iter().find(|f| &f.name == callee)?;
                if f.params.len() != args.len() {
                    return None;
                }
                if !f.is_partial
                    && !self.abstract_non_scalar
                    && let Some(nats) = self.const_args(f, generic_args)
                    && let Some(body) = self.inline(f, ty, nats, args, env, depth)
                {
                    return Some(body);
                }
                if f.is_partial && !self.abstract_non_scalar {
                    return None;
                }
                if self.observations.as_ref()?.effects.get(callee)?.uses_hooks {
                    return None;
                }
                // An uninterpreted application is keyed by name, which does not distinguish the
                // instances of a function that depends on the value of its const arguments.
                if f.generic_params.iter().any(CoreGenericParam::is_const_nat) {
                    return None;
                }
                if !f.generic_params.is_empty() {
                    let TypeExpr::Named(param, ts) = &f.ret_ty else {
                        return None;
                    };
                    if !ts.is_empty() || !f.has_generic_param(param) {
                        return None;
                    }
                    let width = scalar(&ty.repr()?).ok()?;
                    let mut inputs = vec![];
                    let mut instantiated = false;
                    for (p, arg) in f.params.iter().zip(args) {
                        let input = self.lower_to_smt_ir(arg, env, depth)?;
                        if p.ty == f.ret_ty {
                            if input.sort() != width {
                                return None;
                            }
                            instantiated = true;
                        } else {
                            scalar(&p.ty).ok()?;
                        }
                        inputs.push(input);
                    }
                    if !instantiated {
                        return None;
                    }
                    return self.application(format!("fn:{callee}"), inputs, width);
                }
                return self.observe(format!("fn:{callee}"), args, &f.ret_ty, env, depth);
            }
            Expr::QualCall { target, .. }
                if let Some(label) = kayo_lang_core::lang::resolve::undef_label(target) =>
            {
                let value = match ty {
                    Ty::Int(w) => E::IntLit("0".into(), *w),
                    Ty::Bool => E::BoolLit(false),
                    Ty::Float(w) => E::FloatLit(*w, 0),
                    Ty::Option(inner) if let Ty::Int(w) = **inner => {
                        E::Optional(SmtOption::None(w))
                    }
                    _ => return None,
                };
                E::Undef(label.to_owned(), value.into())
            }
            Expr::QualCall {
                ns,
                op,
                builtin,
                args,
                ..
            } => {
                let Some(code) = *builtin else {
                    if self.abstract_non_scalar {
                        let es = args.as_deref().unwrap_or(&[]);
                        let inputs = es
                            .iter()
                            .map(|arg| self.lower_to_smt_ir(arg, env, depth + 1))
                            .collect::<Option<Vec<_>>>()?;
                        return self.application(
                            format!("ctor:{ns}::{op}"),
                            inputs,
                            SmtSort::Int(W::Int),
                        );
                    }
                    return None;
                };
                let args = args.as_deref()?;
                if matches!(
                    code,
                    B::StrLen
                        | B::ListLen
                        | B::BytesLen
                        | B::StrSlice
                        | B::StrConcat
                        | B::StrStartsWith
                        | B::StrEndsWith
                        | B::StrByteAt
                        | B::MapContains
                        | B::SetContains
                        | B::BytesGet
                        | B::BytesGetOr
                ) || (self.abstract_non_scalar
                    && matches!(
                        code,
                        B::BytesEmpty
                            | B::MapGet
                            | B::MapGetOr
                            | B::ListGet
                            | B::ListGetOr
                            | B::ListTake
                            | B::ListDrop
                            | B::ListReverse
                            | B::ListConcat
                            | B::BytesSlice
                            | B::BytesConcat
                    ))
                {
                    return self.observe(format!("std:{ns}::{op}"), args, &ty.repr()?, env, depth);
                }
                if let B::IntCast(src, dst) = code
                    && let [a] = args
                {
                    return self
                        .lower_to_smt_ir(a, env, depth)?
                        .coerce(&src.repr())?
                        .coerce(&dst.repr());
                }
                self.width_op(code, args, env, depth)?
            }
            Expr::List(es, _) if self.abstract_non_scalar && es.is_empty() => {
                return self.application("list:empty".to_owned(), vec![], SmtSort::Int(W::Int));
            }
            Expr::Try(inner, _, _) if self.abstract_non_scalar => {
                return self.lower_abstract_try(inner, ty, env, depth);
            }
            Expr::Tuple(a, b, _) if self.abstract_non_scalar => {
                let la = self.lower_to_smt_ir(a, env, depth)?;
                let lb = self.lower_to_smt_ir(b, env, depth)?;
                return self.application("tuple2".to_owned(), vec![la, lb], SmtSort::Int(W::Int));
            }
            Expr::ConstParam { name, .. } => self.nats.get(name)?.clone(),
            Expr::Unit(..)
            | Expr::Tuple(..)
            | Expr::Quantifier { .. }
            | Expr::Ok(..)
            | Expr::Err(..)
            | Expr::MachineInit { .. }
            | Expr::MachineRun { .. }
            | Expr::ListFold { .. }
            | Expr::CtorStruct { .. }
            | Expr::StructLit { .. }
            | Expr::List(..)
            | Expr::ListCons { .. }
            | Expr::MethodCall { .. }
            | Expr::Try(..)
            | Expr::Assert { .. }
            | Expr::TemporalMatch { .. } => return None,
        };
        ((result.sort() != SmtSort::Bool) != matches!(ty, Ty::Bool)).then_some(result)
    }

    fn tapes(&mut self, m: &CoreMachine) -> Option<Tapes> {
        let mut env = Tapes::new();
        for t in &m.tapes {
            let v = if let Some(v) = self.input(&t.ty) {
                Binding::Scalar(v)
            } else if self.observations.is_some() {
                Binding::Tape(t.name.clone())
            } else {
                return None;
            };
            env.insert(t.name.clone(), v);
        }
        Some(env)
    }
    /// A `VarId` already bound in the same head or pattern is a non-linear occurrence: it
    /// constrains equality instead of rebinding.
    fn bind_or_guard(&mut self, id: u32, v: Binding, bindings: &mut Scope) -> Option<()> {
        if let Some(prev) = bindings.get(&id) {
            let (a, b) = (prev.expr()?, v.expr()?);
            if a.sort() != b.sort() {
                return None;
            }
            self.query.guards.push(a.equal(b));
        } else {
            bindings.insert(id, v);
        }
        Some(())
    }
    fn pattern(&mut self, p: &Pat, v: &Binding, bindings: &mut Scope) -> Option<()> {
        match p {
            Pat::EqVar(n) => {
                let prev = bindings.get(&n.id)?;
                if prev.expr()?.sort() != v.expr()?.sort() {
                    return None;
                }
                self.query.guards.push(prev.expr()?.equal(v.expr()?));
            }
            Pat::Bind(n) => {
                bindings.insert(n.id, v.clone());
            }
            Pat::At(n, inner) => {
                self.bind_or_guard(n.id, v.clone(), bindings)?;
                self.pattern(inner, v, bindings)?;
            }
            Pat::BigZ(n) => self
                .query
                .guards
                .push(v.expr()?.equal(E::IntLit(n.to_string(), W::Int))),
            Pat::U256(n) => self
                .query
                .guards
                .push(v.expr()?.equal(E::IntLit(n.to_dec_string(), W::Int))),
            Pat::Int(n) => self
                .query
                .guards
                .push(v.expr()?.equal(E::IntLit(n.to_string(), W::Int))),
            Pat::Float(fw, bits) => self
                .query
                .guards
                .push(v.expr()?.equal(E::FloatLit(*fw, *bits))),
            Pat::Bool(b) => self.query.guards.push(v.expr()?.equal(E::BoolLit(*b))),
            Pat::Wild => {}
            Pat::Some(_) | Pat::None => {
                let value = v.expr()?;
                let absent = value
                    .clone()
                    .equal(E::Optional(SmtOption::None(value.width()?)));
                if let Pat::Some(inner) = p {
                    self.query.guards.push(E::Not(absent.into()));
                    let payload = E::Optional(SmtOption::Payload(value.into()));
                    self.pattern(inner, &Binding::Scalar(payload), bindings)?;
                } else {
                    self.query.guards.push(absent);
                }
            }
            Pat::Str(..)
            | Pat::Or(..)
            | Pat::Ok(..)
            | Pat::Err(..)
            | Pat::Tuple(..)
            | Pat::Ctor { .. }
            | Pat::CtorStruct { .. }
            | Pat::Struct { .. }
            | Pat::Bits(..)
            | Pat::ListEmpty
            | Pat::ListSingle(..)
            | Pat::ListCons { .. } => return None,
        }
        Some(())
    }

    fn state(&mut self, m: &CoreMachine, p: &StatePat, scope: &mut Scope) -> Option<()> {
        match p {
            StatePat::Unit(_) => {}
            StatePat::Tuple(name, ps) => {
                let types = m.state_tuple(name);
                if ps.len() != types.len() {
                    return None;
                }
                for (i, (pat, ty)) in ps.iter().zip(types).enumerate() {
                    let v = Binding::Scalar(self.shared_input(state_payload_key(name, i), ty)?);
                    self.pattern(pat, &v, scope)?;
                }
            }
            StatePat::Struct(name, fields) => {
                for field in fields {
                    let key = match field {
                        FieldPat::Named(n, _) => n,
                        FieldPat::Shorthand(n) => &n.name_hint,
                        FieldPat::Rest => continue,
                    };
                    let f = m.state_fields(name).iter().find(|f| f.name == *key)?;
                    let v = Binding::Scalar(self.shared_input(state_payload_key(name, key), &f.ty)?);
                    if let FieldPat::Named(_, pat) = field {
                        self.pattern(pat, &v, scope)?;
                    } else if let FieldPat::Shorthand(n) = field
                        && scope.insert(n.id, v).is_some()
                    {
                        return None;
                    }
                }
            }
        }
        Some(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive projection of structured core patterns into uninterpreted SMT terms"
    )]
    fn bind_projected_pattern(
        &mut self,
        pat: &Pat,
        ty: &TypeExpr,
        path: &str,
        bindings: &mut Scope,
    ) {
        let ty = ty.unrestricted();
        match pat {
            Pat::Bind(v) => {
                let sort = scalar(ty).unwrap_or(SmtSort::Int(W::Int));
                if let Some(e) = self.application(path.to_owned(), vec![], sort) {
                    bindings.insert(v.id, Binding::Scalar(e));
                }
            }
            Pat::At(v, inner) => {
                let sort = scalar(ty).unwrap_or(SmtSort::Int(W::Int));
                if let Some(e) = self.application(path.to_owned(), vec![], sort) {
                    let _ = self.bind_or_guard(v.id, Binding::Scalar(e), bindings);
                }
                self.bind_projected_pattern(inner, ty, path, bindings);
            }
            Pat::Bool(b) => {
                if let Some(e) = self.application(path.to_owned(), vec![], SmtSort::Bool) {
                    self.query.guards.push(e.equal(E::BoolLit(*b)));
                }
            }
            Pat::Int(n) => {
                if let Ok(sort) = scalar(ty)
                    && let Some(w) = sort.int_width()
                    && let Some(e) = self.application(path.to_owned(), vec![], sort)
                {
                    self.query.guards.push(e.equal(E::IntLit(n.to_string(), w)));
                }
            }
            p @ (Pat::BigZ(_) | Pat::U256(_)) => {
                let s = p.big_decimal().unwrap_or_default();
                if let Ok(sort) = scalar(ty)
                    && let Some(w) = sort.int_width()
                    && let Some(e) = self.application(path.to_owned(), vec![], sort)
                {
                    self.query.guards.push(e.equal(E::IntLit(s, w)));
                }
            }
            Pat::Some(inner) => {
                if let TypeExpr::Option(t) = ty {
                    self.bind_projected_pattern(inner, t, &format!("{path}.some"), bindings);
                }
            }
            Pat::Ok(inner) => {
                if let TypeExpr::Result(t, _) = ty {
                    self.bind_projected_pattern(inner, t, &format!("{path}.ok"), bindings);
                }
            }
            Pat::Err(inner) => {
                if let TypeExpr::Result(_, t) = ty {
                    self.bind_projected_pattern(inner, t, &format!("{path}.err"), bindings);
                }
            }
            Pat::Tuple(a, b) => {
                if let TypeExpr::Tuple(ta, tb, _) = ty {
                    self.bind_projected_pattern(a, ta, &format!("{path}.0"), bindings);
                    self.bind_projected_pattern(b, tb, &format!("{path}.1"), bindings);
                }
            }
            Pat::ListSingle(el) => {
                if let TypeExpr::List(t) = ty {
                    self.bind_projected_pattern(el, t, &format!("{path}.0"), bindings);
                }
            }
            Pat::ListCons { head, tail } => {
                if let TypeExpr::List(t) = ty {
                    self.bind_projected_pattern(head, t, &format!("{path}.0"), bindings);
                    self.bind_projected_pattern(tail, ty, &format!("{path}.tl"), bindings);
                }
            }
            Pat::Struct { name, fields } => {
                let sname = name.as_deref().or(match ty {
                    TypeExpr::Named(n, _) => Some(n.as_str()),
                    _ => None,
                });
                if let Some(sn) = sname
                    && let Some(sdecl) = self.core.structs.iter().find(|s| s.name == sn)
                {
                    for fp in fields {
                        match fp {
                            FieldPat::Named(k, p) => {
                                if let Some(fd) = sdecl.fields.iter().find(|f| f.name == *k) {
                                    self.bind_projected_pattern(
                                        p,
                                        &fd.ty,
                                        &format!("{path}.{k}"),
                                        bindings,
                                    );
                                }
                            }
                            FieldPat::Shorthand(v) => {
                                if let Some(fd) =
                                    sdecl.fields.iter().find(|f| f.name == v.name_hint)
                                {
                                    let sort = scalar(&fd.ty).unwrap_or(SmtSort::Int(W::Int));
                                    if let Some(e) = self.application(
                                        format!("{path}.{}", v.name_hint),
                                        vec![],
                                        sort,
                                    ) {
                                        bindings.insert(v.id, Binding::Scalar(e));
                                    }
                                }
                            }
                            FieldPat::Rest => {}
                        }
                    }
                }
            }
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => {
                if args.is_empty()
                    && let (Some(lhs), Some(rhs)) = (
                        self.application(path.to_owned(), vec![], SmtSort::Int(W::Int)),
                        self.application(
                            format!("ctor:{enum_name}::{variant}"),
                            vec![],
                            SmtSort::Int(W::Int),
                        ),
                    )
                {
                    self.query.guards.push(lhs.equal(rhs));
                }
                if let Some(edecl) = self.core.enums.iter().find(|e| e.name == *enum_name)
                    && let Some(vdecl) = edecl.variants.iter().find(|v| v.name == *variant)
                    && let kayo_lang_core::lang::core_ir::VariantKind::Tuple(ts) = &vdecl.kind
                {
                    for (i, (a, t)) in args.iter().zip(ts).enumerate() {
                        self.bind_projected_pattern(a, t, &format!("{path}.{i}"), bindings);
                    }
                }
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => {
                if let Some(edecl) = self.core.enums.iter().find(|e| e.name == *enum_name)
                    && let Some(vdecl) = edecl.variants.iter().find(|v| v.name == *variant)
                    && let kayo_lang_core::lang::core_ir::VariantKind::Struct(fs) = &vdecl.kind
                {
                    for fp in fields {
                        match fp {
                            FieldPat::Named(k, p) => {
                                if let Some(fd) = fs.iter().find(|f| f.name == *k) {
                                    self.bind_projected_pattern(
                                        p,
                                        &fd.ty,
                                        &format!("{path}.{k}"),
                                        bindings,
                                    );
                                }
                            }
                            FieldPat::Shorthand(v) => {
                                if let Some(fd) = fs.iter().find(|f| f.name == v.name_hint) {
                                    let sort = scalar(&fd.ty).unwrap_or(SmtSort::Int(W::Int));
                                    if let Some(e) = self.application(
                                        format!("{path}.{}", v.name_hint),
                                        vec![],
                                        sort,
                                    ) {
                                        bindings.insert(v.id, Binding::Scalar(e));
                                    }
                                }
                            }
                            FieldPat::Rest => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive projection of structured value patterns into uninterpreted SMT terms"
    )]
    fn bind_projected_val_pat(
        &mut self,
        pat: &Pat,
        ty: &TypeExpr,
        val: &E,
        bindings: &mut Scope,
    ) -> bool {
        let ty = ty.unrestricted();
        match pat {
            Pat::Wild => true,
            Pat::Bind(v) => {
                bindings.insert(v.id, Binding::Scalar(val.clone()));
                true
            }
            Pat::At(v, inner) => {
                let _ = self.bind_or_guard(v.id, Binding::Scalar(val.clone()), bindings);
                self.bind_projected_val_pat(inner, ty, val, bindings)
            }
            Pat::Tuple(a, b) => {
                let (ta, tb) = match ty {
                    TypeExpr::Tuple(x, y, _) => (x.as_ref(), y.as_ref()),
                    _ => (&TypeExpr::Int, &TypeExpr::Int),
                };
                let sa = scalar(ta).unwrap_or(SmtSort::Int(W::Int));
                let sb = scalar(tb).unwrap_or(SmtSort::Int(W::Int));
                let Some(ea) = self.application("proj:0".to_owned(), vec![val.clone()], sa) else {
                    return false;
                };
                let Some(eb) = self.application("proj:1".to_owned(), vec![val.clone()], sb) else {
                    return false;
                };
                self.bind_projected_val_pat(a, ta, &ea, bindings)
                    && self.bind_projected_val_pat(b, tb, &eb, bindings)
            }
            Pat::Bool(b) => {
                self.query.guards.push(val.clone().equal(E::BoolLit(*b)));
                true
            }
            Pat::Int(n) => {
                if let Some(w) = val.width() {
                    self.query
                        .guards
                        .push(val.clone().equal(E::IntLit(n.to_string(), w)));
                    true
                } else {
                    false
                }
            }
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => {
                if let Some(edecl) = self.core.enums.iter().find(|e| e.name == *enum_name)
                    && let Some((vidx, vdecl)) = edecl
                        .variants
                        .iter()
                        .enumerate()
                        .find(|(_, v)| v.name == *variant)
                {
                    if let Some(tag) = self.application(
                        format!("tag:{enum_name}"),
                        vec![val.clone()],
                        SmtSort::Int(W::Int),
                    ) {
                        self.query
                            .guards
                            .push(tag.equal(E::IntLit(vidx.to_string(), W::Int)));
                    }
                    if let kayo_lang_core::lang::core_ir::VariantKind::Tuple(ts) = &vdecl.kind {
                        for (i, (a, t)) in args.iter().zip(ts).enumerate() {
                            let s = scalar(t).unwrap_or(SmtSort::Int(W::Int));
                            if let Some(proj) = self.application(
                                format!("ctor:{enum_name}::{variant}.{i}"),
                                vec![val.clone()],
                                s,
                            ) {
                                let _ = self.bind_projected_val_pat(a, t, &proj, bindings);
                            }
                        }
                    }
                    return true;
                }
                false
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => {
                if let Some(edecl) = self.core.enums.iter().find(|e| e.name == *enum_name)
                    && let Some((vidx, vdecl)) = edecl
                        .variants
                        .iter()
                        .enumerate()
                        .find(|(_, v)| v.name == *variant)
                {
                    if let Some(tag) = self.application(
                        format!("tag:{enum_name}"),
                        vec![val.clone()],
                        SmtSort::Int(W::Int),
                    ) {
                        self.query
                            .guards
                            .push(tag.equal(E::IntLit(vidx.to_string(), W::Int)));
                    }
                    if let kayo_lang_core::lang::core_ir::VariantKind::Struct(fs) = &vdecl.kind {
                        for fp in fields {
                            match fp {
                                FieldPat::Named(k, p) => {
                                    if let Some(fd) = fs.iter().find(|f| f.name == *k) {
                                        let s = scalar(&fd.ty).unwrap_or(SmtSort::Int(W::Int));
                                        if let Some(proj) = self.application(
                                            format!("ctor:{enum_name}::{variant}.{k}"),
                                            vec![val.clone()],
                                            s,
                                        ) {
                                            let _ = self.bind_projected_val_pat(
                                                p, &fd.ty, &proj, bindings,
                                            );
                                        }
                                    }
                                }
                                FieldPat::Shorthand(v) => {
                                    if let Some(fd) =
                                        fs.iter().find(|f| f.name == v.name_hint)
                                    {
                                        let s = scalar(&fd.ty).unwrap_or(SmtSort::Int(W::Int));
                                        if let Some(proj) = self.application(
                                            format!("ctor:{enum_name}::{variant}.{}", v.name_hint),
                                            vec![val.clone()],
                                            s,
                                        ) {
                                            bindings.insert(v.id, Binding::Scalar(proj));
                                        }
                                    }
                                }
                                FieldPat::Rest => {}
                            }
                        }
                    }
                    return true;
                }
                false
            }
            Pat::Struct { name, fields } => {
                let sname = name.as_deref().or(match ty {
                    TypeExpr::Named(n, _) => Some(n.as_str()),
                    _ => None,
                });
                if let Some(sn) = sname
                    && let Some(sdecl) = self.core.structs.iter().find(|s| s.name == sn)
                {
                    for fp in fields {
                        match fp {
                            FieldPat::Named(k, p) => {
                                if let Some(fd) = sdecl.fields.iter().find(|f| f.name == *k) {
                                    let s = scalar(&fd.ty).unwrap_or(SmtSort::Int(W::Int));
                                    if let Some(proj) = self.application(
                                        format!("field:{k}"),
                                        vec![val.clone()],
                                        s,
                                    ) {
                                        let _ = self.bind_projected_val_pat(
                                            p, &fd.ty, &proj, bindings,
                                        );
                                    }
                                }
                            }
                            FieldPat::Shorthand(v) => {
                                if let Some(fd) =
                                    sdecl.fields.iter().find(|f| f.name == v.name_hint)
                                {
                                    let s = scalar(&fd.ty).unwrap_or(SmtSort::Int(W::Int));
                                    if let Some(proj) = self.application(
                                        format!("field:{}", v.name_hint),
                                        vec![val.clone()],
                                        s,
                                    ) {
                                        bindings.insert(v.id, Binding::Scalar(proj));
                                    }
                                }
                            }
                            FieldPat::Rest => {}
                        }
                    }
                    return true;
                }
                false
            }
            Pat::Some(inner) => {
                if let Some(guard) =
                    self.application("opt:some".to_owned(), vec![val.clone()], SmtSort::Bool)
                {
                    self.query.guards.push(guard);
                }
                let inner_ty = match ty {
                    TypeExpr::Option(t) => t.as_ref(),
                    _ => &TypeExpr::Int,
                };
                let s = scalar(inner_ty).unwrap_or(SmtSort::Int(W::Int));
                if let Some(proj) = self.application("opt:val".to_owned(), vec![val.clone()], s) {
                    return self.bind_projected_val_pat(inner, inner_ty, &proj, bindings);
                }
                true
            }
            Pat::None => {
                if let Some(guard) =
                    self.application("opt:some".to_owned(), vec![val.clone()], SmtSort::Bool)
                {
                    self.query.guards.push(E::Not(guard.into()));
                }
                true
            }
            _ => self.pattern(pat, &Binding::Scalar(val.clone()), bindings).is_some(),
        }
    }

    fn unconstrained(&mut self, sort: SmtSort) -> E {
        let id = self.fresh();
        self.query.inputs.push((id, sort));
        E::variable(id, sort)
    }

    /// Lowers the payload arm `pat => body` of a recognized two-arm match. A strict identity
    /// projection `x => x` is the payload itself; any other body is lowered under the
    /// projected bindings of `pat`, and `None` means the caller must not constrain the value.
    fn lower_arm_body(
        &mut self,
        pat: &Pat,
        payload_ty: &TypeExpr,
        payload: E,
        body: &Expr,
        env: &Scope,
        depth: usize,
    ) -> Option<E> {
        if let (Pat::Bind(x), Expr::Var(y, _)) = (pat, body)
            && x.id == y.id
        {
            return Some(payload);
        }
        let saved = self.query.guards.len();
        let mut bindings = Scope::new();
        let lowered = if self.bind_projected_val_pat(pat, payload_ty, &payload, &mut bindings) {
            let mut env2 = env.clone();
            env2.extend(bindings);
            self.lower_to_smt_ir(body, &env2, depth + 2)
        } else {
            None
        };
        if lowered.is_none() {
            self.query.guards.truncate(saved);
        }
        lowered
    }

    /// Lowers an abstract `inner?` to [`SmtExpr::Partial`].
    ///
    /// Nothing is pushed to the rule-global guards: every fact raised while lowering the operand
    /// is folded into `defined`, so it holds only where the `?` is evaluated.
    fn lower_abstract_try(
        &mut self,
        inner: &Expr,
        result_ty: &Ty,
        env: &Scope,
        depth: usize,
    ) -> Option<E> {
        let start = self.query.guards.len();
        let lowered = self.lower_abstract_try_parts(inner, result_ty, env, depth);
        let local = self.query.guards.split_off(start);
        let (value, defined) = lowered?;
        let defined = local
            .into_iter()
            .rev()
            .fold(defined, |acc, fact| conjoin(fact, acc));
        Some(E::Partial {
            value: value.into(),
            defined: defined.into(),
        })
    }

    /// Returns `(value, defined)` for an abstract `inner?`.
    fn lower_abstract_try_parts(
        &mut self,
        inner: &Expr,
        result_ty: &Ty,
        env: &Scope,
        depth: usize,
    ) -> Option<(E, E)> {
        let sort = result_ty
            .repr()
            .and_then(|t| scalar(&t).ok())
            .unwrap_or(SmtSort::Int(W::Int));
        if let Expr::Match {
            scrutinee, arms, ..
        } = inner
            && simple_two_arm_match(arms)
            && let Some(parts) = self.lower_abstract_match_try(scrutinee, arms, sort, env, depth)
        {
            return Some(parts);
        }
        let mut bound = None;
        if let Expr::QualCall {
            builtin: Some(B::ListGet),
            args: Some(args),
            ..
        } = inner
            && let [list_e, idx_e] = args.as_slice()
            && let (Some(lv), Some(iv)) = (
                self.lower_to_smt_ir(list_e, env, depth + 1),
                self.lower_to_smt_ir(idx_e, env, depth + 1),
            )
            && let Some(len_e) =
                self.application("std:List::len".to_owned(), vec![lv], SmtSort::Int(W::U64))
        {
            bound = E::binary(BinOp::Lt, iv, len_e);
        }
        let v = self.lower_to_smt_ir(inner, env, depth + 1)?;
        let (pred_name, val_name) = if matches!(inner.ty(), Ty::Result(..)) {
            ("res:ok", "res:val")
        } else {
            ("opt:some", "opt:val")
        };
        let present = self.application(pred_name.to_owned(), vec![v.clone()], SmtSort::Bool)?;
        let value = self.application(val_name.to_owned(), vec![v], sort)?;
        let defined = match bound {
            Some(lt) => conjoin(lt, present),
            None => present,
        };
        Some((value, defined))
    }

    /// Recognizes `match res { Result::Ok(x) => Some(body), Result::Err(_) => None }?`, its
    /// `Err` mirror, and the nested `Err`/`Ok` form, returning `(value, defined)`.
    fn lower_abstract_match_try(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pat, Expr)],
        sort: SmtSort,
        env: &Scope,
        depth: usize,
    ) -> Option<(E, E)> {
        let sv = self.lower_to_smt_ir(scrutinee, env, depth + 1)?;
        let is_ok = self.application("res:ok".to_owned(), vec![sv.clone()], SmtSort::Bool)?;
        let (ok_ty, err_ty) = match scrutinee.ty().repr() {
            Some(TypeExpr::Result(t, e)) => (*t, *e),
            _ => (TypeExpr::Int, TypeExpr::Int),
        };
        match (&arms[0], &arms[1]) {
            ((Pat::Ok(p), Expr::Some(body, _)), (Pat::Err(_) | Pat::Wild, Expr::None(_)))
            | ((Pat::Err(_), Expr::None(_)), (Pat::Ok(p), Expr::Some(body, _))) => {
                let payload_sort = scalar(&ok_ty).unwrap_or(SmtSort::Int(W::Int));
                let payload = self.application("res:val".to_owned(), vec![sv], payload_sort)?;
                let v = self
                    .lower_arm_body(p, &ok_ty, payload, body, env, depth)
                    .filter(|v| v.sort() == sort);
                let value = v.unwrap_or_else(|| self.unconstrained(sort));
                Some((value, is_ok))
            }
            ((Pat::Err(p), Expr::Some(body, _)), (Pat::Ok(_) | Pat::Wild, Expr::None(_)))
            | ((Pat::Ok(_), Expr::None(_)), (Pat::Err(p), Expr::Some(body, _))) => {
                let payload_sort = scalar(&err_ty).unwrap_or(SmtSort::Int(W::Int));
                let payload = self.application("res:err".to_owned(), vec![sv], payload_sort)?;
                let v = self
                    .lower_arm_body(p, &err_ty, payload, body, env, depth)
                    .filter(|v| v.sort() == sort);
                let value = v.unwrap_or_else(|| self.unconstrained(sort));
                Some((value, E::Not(is_ok.into())))
            }
            (
                (Pat::Err(_), Expr::Some(..)),
                (
                    Pat::Ok(ok_pat),
                    Expr::Match {
                        scrutinee: inner_scrut,
                        arms: inner_arms,
                        ..
                    },
                ),
            ) if simple_two_arm_match(inner_arms)
                && matches!(
                    (&inner_arms[0], &inner_arms[1]),
                    ((Pat::Err(_), Expr::Some(..)), (Pat::Ok(_) | Pat::Wild, Expr::None(_)))
                        | ((Pat::Ok(_), Expr::None(_)), (Pat::Err(_), Expr::Some(..)))
                ) =>
            {
                let ok_val = self.application(
                    "res:val".to_owned(),
                    vec![sv],
                    scalar(&ok_ty).unwrap_or(SmtSort::Int(W::Int)),
                )?;
                let mut bindings = Scope::new();
                if !self.bind_projected_val_pat(ok_pat, &ok_ty, &ok_val, &mut bindings) {
                    return None;
                }
                let mut env2 = env.clone();
                env2.extend(bindings);
                let sv2 = self.lower_to_smt_ir(inner_scrut, &env2, depth + 2)?;
                let is_ok2 = self.application("res:ok".to_owned(), vec![sv2], SmtSort::Bool)?;
                let defined = E::Not(conjoin(is_ok, is_ok2).into());
                Some((self.unconstrained(sort), defined))
            }
            _ => None,
        }
    }

    fn lower_abstract_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pat, Expr)],
        ty: &Ty,
        env: &Scope,
        depth: usize,
    ) -> Option<E> {
        if !matches!(ty, Ty::Bool) || !simple_two_arm_match(arms) {
            return None;
        }
        let sv = self.lower_to_smt_ir(scrutinee, env, depth + 1)?;
        match (&arms[0], &arms[1]) {
            ((Pat::Some(_), Expr::Bool(true, _)), (Pat::None | Pat::Wild, Expr::Bool(false, _)))
            | ((Pat::None, Expr::Bool(false, _)), (Pat::Some(_), Expr::Bool(true, _))) => {
                self.application("opt:some".to_owned(), vec![sv], SmtSort::Bool)
            }
            ((Pat::None, Expr::Bool(true, _)), (Pat::Some(_) | Pat::Wild, Expr::Bool(false, _)))
            | ((Pat::Some(_), Expr::Bool(false, _)), (Pat::None, Expr::Bool(true, _))) => {
                Some(E::Not(
                    self.application("opt:some".to_owned(), vec![sv], SmtSort::Bool)?
                        .into(),
                ))
            }
            ((Pat::Ok(_), Expr::Bool(true, _)), (Pat::Err(_) | Pat::Wild, Expr::Bool(false, _)))
            | ((Pat::Err(_), Expr::Bool(false, _)), (Pat::Ok(_), Expr::Bool(true, _))) => {
                self.application("res:ok".to_owned(), vec![sv], SmtSort::Bool)
            }
            ((Pat::Err(_), Expr::Bool(true, _)), (Pat::Ok(_) | Pat::Wild, Expr::Bool(false, _)))
            | ((Pat::Ok(_), Expr::Bool(false, _)), (Pat::Err(_), Expr::Bool(true, _))) => {
                Some(E::Not(
                    self.application("res:ok".to_owned(), vec![sv], SmtSort::Bool)?
                        .into(),
                ))
            }
            _ => None,
        }
    }

    fn head(&mut self, m: &CoreMachine, r: &RuleDecl, pre: &Tapes) -> Option<Scope> {
        let mut scope = Scope::new();
        for (name, tape) in pre {
            scope.insert(*r.inputs.get(name)?, tape.clone());
        }
        if let Some(st) = &r.state_trans {
            self.state(m, &st.from, &mut scope)?;
        }
        for diff in &r.diffs {
            let tape = pre.get(&diff.tape)?;
            if let Binding::Tape(tape_id) = tape
                && !matches!(diff.pat, Pat::Bind(..) | Pat::Wild)
            {
                self.projected_pattern = true;
                if self.abstract_non_scalar
                    && let Some(tdecl) = m.tapes.iter().find(|t| t.name == diff.tape)
                {
                    let base = format!("tape:{tape_id}");
                    self.bind_projected_pattern(&diff.pat, &tdecl.ty, &base, &mut scope);
                }
            } else {
                self.pattern(&diff.pat, tape, &mut scope)?;
            }
        }
        for (name, ty) in r.input.iter().chain(&r.extra_inputs) {
            scope.insert(
                *r.inputs.get(name)?,
                Binding::Scalar(self.shared_input(format!("argument.{}.{}", r.name, name), ty)?),
            );
        }
        Some(scope)
    }

    fn guards(&mut self, m: &CoreMachine, r: &RuleDecl, pre: &Tapes) -> Option<Scope> {
        let mut scope = self.head(m, r, pre)?;
        for c in &r.where_clauses {
            match c {
                WhereClause::Requires(e) => {
                    let g = self.lower_to_smt_ir(e, &scope, 0)?;
                    self.query.guards.push(g);
                }
                WhereClause::Let(p, e) => {
                    let value = self.lower_to_smt_ir(e, &scope, 0)?;
                    let mut bindings = Scope::new();
                    if scalar(&e.ty().repr()?).is_err() {
                        if matches!(e.ty(), Ty::Option(_)) {
                            let id = self.fresh();
                            self.query
                                .guards
                                .push(value.clone().bind(id, E::BoolLit(true)));
                        }
                        self.pattern(p, &Binding::Scalar(value), &mut bindings)?;
                        scope.extend(bindings);
                        continue;
                    }
                    let id = self.fresh();
                    self.query.inputs.push((id, value.sort()));
                    let var = E::variable(id, value.sort());
                    self.query.guards.push(var.clone().equal(value.clone()));
                    let bound = if self.observations.is_some() && matches!(value, E::Var(..)) {
                        value
                    } else {
                        var
                    };
                    self.pattern(p, &Binding::Scalar(bound), &mut bindings)?;
                    scope.extend(bindings);
                }
                WhereClause::Emit(ev) => {
                    if !self.ignore_emit {
                        self.lower_emit_expr(ev, &scope)?;
                    }
                }
            }
        }
        Some(scope)
    }

    fn lower_emit_expr(&mut self, ev: &Expr, env: &Scope) -> Option<()> {
        if matches!(
            ev.ty(),
            Ty::Int(_) | Ty::Float(_) | Ty::Bool
        ) || matches!(ev.ty(), Ty::Option(inner) if matches!(**inner, Ty::Int(_)))
        {
            let val = self.lower_to_smt_ir(ev, env, 0)?;
            self.query.updates.push((None, val));
            return Some(());
        }
        match ev {
            Expr::Unit(_) | Expr::Var(..) | Expr::Str(..) | Expr::None(_) => Some(()),
            Expr::QualCall {
                builtin: None,
                owner:
                    Some(kayo_lang_core::lang::core_ir::CtorOwner::Enum | kayo_lang_core::lang::core_ir::CtorOwner::MachineState),
                args,
                ..
            } => {
                if let Some(es) = args {
                    for e in es {
                        self.lower_emit_expr(e, env)?;
                    }
                }
                Some(())
            }
            Expr::CtorStruct { fields, .. } => {
                for (_, e) in fields {
                    self.lower_emit_expr(e, env)?;
                }
                Some(())
            }
            Expr::StructLit { base, fields, .. } => {
                if let Some(b) = base {
                    self.lower_emit_expr(b, env)?;
                }
                for (_, e) in fields {
                    self.lower_emit_expr(e, env)?;
                }
                Some(())
            }
            Expr::Tuple(a, b, _) | Expr::ListCons { head: a, tail: b, .. } => {
                self.lower_emit_expr(a, env)?;
                self.lower_emit_expr(b, env)
            }
            Expr::List(es, _) => {
                for e in es {
                    self.lower_emit_expr(e, env)?;
                }
                Some(())
            }
            Expr::Some(inner, _)
            | Expr::Ok(inner, _)
            | Expr::Err(inner, _)
            | Expr::Field { base: inner, .. }
            | Expr::Coerce { value: inner, .. } => self.lower_emit_expr(inner, env),
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                self.lower_emit_expr(cond, env)?;
                // Inspect post-inlining SMT IR updates rather than only pre-inlining AST so
                // inlined `Call`/`Const` checked ops inside a branch are never pushed
                // unconditionally without path conditioning on `cond`.
                let saved_updates = self.query.updates.len();
                if self.lower_emit_expr(then_br, env).is_none()
                    || self.lower_emit_expr(else_br, env).is_none()
                    || self.query.updates[saved_updates..]
                        .iter()
                        .any(|(_, e)| smt_expr_has_checked_op(e))
                {
                    self.query.updates.truncate(saved_updates);
                    return None;
                }
                Some(())
            }
            _ => None,
        }
    }

    /// Best-effort guard lowering for overlap disjointness: skips unlowerable clauses without
    /// adding bogus bindings, returning `true` iff every clause lowered completely.
    fn guards_for_overlap(&mut self, m: &CoreMachine, r: &RuleDecl, pre: &Tapes) -> Option<bool> {
        let mut scope = self.head(m, r, pre)?;
        let mut complete = true;
        for c in &r.where_clauses {
            match c {
                WhereClause::Requires(e) => {
                    if let Some(g) = self.lower_to_smt_ir(e, &scope, 0) {
                        self.query.guards.push(g);
                    } else {
                        complete = false;
                    }
                }
                WhereClause::Let(p, e) => {
                    let Some(value) = self.lower_to_smt_ir(e, &scope, 0) else {
                        complete = false;
                        continue;
                    };
                    let mut bindings = Scope::new();
                    if self.abstract_non_scalar {
                        let ty = e.ty().repr().unwrap_or(TypeExpr::Int);
                        if self.bind_projected_val_pat(p, &ty, &value, &mut bindings) {
                            scope.extend(bindings);
                        } else {
                            complete = false;
                        }
                        continue;
                    }
                    if e.ty().repr().is_none_or(|t| scalar(&t).is_err()) {
                        if matches!(e.ty(), Ty::Option(_)) {
                            let id = self.fresh();
                            self.query
                                .guards
                                .push(value.clone().bind(id, E::BoolLit(true)));
                        }
                        if self.pattern(p, &Binding::Scalar(value), &mut bindings).is_some() {
                            scope.extend(bindings);
                        } else {
                            complete = false;
                        }
                        continue;
                    }
                    let id = self.fresh();
                    self.query.inputs.push((id, value.sort()));
                    let var = E::variable(id, value.sort());
                    self.query.guards.push(var.clone().equal(value.clone()));
                    let bound = if self.observations.is_some() && matches!(value, E::Var(..)) {
                        value
                    } else {
                        var
                    };
                    if self.pattern(p, &Binding::Scalar(bound), &mut bindings).is_some() {
                        scope.extend(bindings);
                    } else {
                        complete = false;
                    }
                }
                WhereClause::Emit(..) => {}
            }
        }
        Some(complete)
    }

    fn payload(&mut self, m: &CoreMachine, st: &Expr, env: &Scope) -> Option<()> {
        let mut add = |e: &Expr, ty: &TypeExpr| {
            let val = self.lower_to_smt_ir(e, env, 0)?.coerce(ty)?;
            self.query.updates.push((None, val));
            Some(())
        };
        match st {
            Expr::QualCall {
                op: _, args: None, ..
            } => {}
            Expr::QualCall {
                op: n,
                args: Some(es),
                ..
            } => {
                let ts = m.state_tuple(n);
                if es.len() != ts.len() {
                    return None;
                }
                for (e, t) in es.iter().zip(ts) {
                    add(e, t)?;
                }
            }
            Expr::CtorStruct {
                variant: n,
                fields: fs,
                ..
            } => {
                for (k, e) in fs {
                    add(e, &m.state_fields(n).iter().find(|f| f.name == *k)?.ty)?;
                }
            }
            _ => return None,
        }
        Some(())
    }

    fn transition(
        &mut self,
        m: &CoreMachine,
        r: &RuleDecl,
        pre: &Tapes,
    ) -> Option<BTreeMap<String, E>> {
        let env = self.guards(m, r, pre)?;
        if let Some(st) = &r.state_trans {
            self.payload(m, &st.to, &env)?;
        }
        if let Some(ret) = &r.ret_expr {
            self.lower_emit_expr(ret, &env)?;
        }
        let mut post = BTreeMap::new();
        for t in &m.tapes {
            let mut after = pre.get(&t.name)?.expr()?;
            if let Some(e) = r
                .diffs
                .iter()
                .find(|d| d.tape == t.name)
                .and_then(|d| d.after.as_ref())
            {
                let val = self.lower_to_smt_ir(e, &env, 0)?.coerce(&t.ty)?;
                after = self.input(&t.ty)?;
                self.query.updates.push((Some(after.clone()), val));
            }
            post.insert(t.name.clone(), after);
        }
        Some(post)
    }

    fn law(
        core: &'a CoreProgram,
        machines: &[CoreMachine],
        law: &kayo_lang_core::lang::core_ir::CoreLaw,
    ) -> Option<Vec<(String, Query)>> {
        let mut ctx = Self::new(core);
        let (params, body) = match &law.body {
            LawBody::Expr(e) => (&[][..], e),
            LawBody::ForallVal { params, body } => (params.as_slice(), body),
            LawBody::Runs { .. } => return None,
            LawBody::Steps {
                s1,
                s2,
                machine,
                body,
                ..
            } => {
                let m = machines.iter().find(|m| &m.name == machine)?;
                if m.rules.is_empty() || s1 == s2 {
                    return None;
                }
                return m
                    .rules
                    .iter()
                    .map(|r| {
                        let mut c = Self::new(core);
                        c.const_params(&m.generic_params)?;
                        let pre = c.tapes(m)?;
                        let post = c.transition(m, r, &pre)?;
                        let pre = pre
                            .into_iter()
                            .map(|(n, v)| Some((n, v.expr()?)))
                            .collect::<Option<_>>()?;
                        let scope = Scope::from([
                            (*law.inputs.get(s1)?, Binding::Snapshot(pre)),
                            (*law.inputs.get(s2)?, Binding::Snapshot(post)),
                        ]);
                        c.query.goal = Some(c.lower_to_smt_ir(body, &scope, 0)?);
                        Some((format!("{machine}::{}", r.name), c.query))
                    })
                    .collect();
            }
        };
        let scope = ctx.params(params)?;
        ctx.query.goal = Some(ctx.lower_to_smt_ir(body, &scope, 0)?);
        Some(vec![(String::new(), ctx.query)])
    }
}

fn conjoin(lhs: E, rhs: E) -> E {
    E::BoolBin(SmtBoolOp::And, lhs.into(), rhs.into())
}

/// Shared-input key of one state payload slot; keyed by variant so payloads of different
/// variants (possibly of different sorts) never alias.
fn state_payload_key(variant: &str, slot: impl std::fmt::Display) -> String {
    format!("state.{variant}.{slot}")
}

/// Irrefutable without guards: wildcards, fresh binders, tuples and struct records thereof. A
/// repeated `x @ p` is a non-linear equality constraint and therefore refutable.
fn pat_is_irrefutable_simple(p: &Pat) -> bool {
    fn go(p: &Pat, seen: &mut Vec<u32>) -> bool {
        match p {
            Pat::Wild => true,
            Pat::Bind(v) => {
                seen.push(v.id);
                true
            }
            Pat::At(v, inner) => {
                if seen.contains(&v.id) {
                    return false;
                }
                seen.push(v.id);
                go(inner, seen)
            }
            Pat::Tuple(a, b) => go(a, seen) && go(b, seen),
            Pat::Struct { fields, .. } => fields.iter().all(|f| match f {
                FieldPat::Named(_, q) => go(q, seen),
                FieldPat::Shorthand(v) => {
                    seen.push(v.id);
                    true
                }
                FieldPat::Rest => true,
            }),
            _ => false,
        }
    }
    go(p, &mut Vec::new())
}

/// A two-arm `Option`/`Result` match whose arms are distinguished only by their outer
/// constructor, so the arm taken is exactly the constructor tag of the scrutinee.
fn simple_two_arm_match(arms: &[(Pat, Expr)]) -> bool {
    let simple = |p: &Pat| match p {
        Pat::Wild | Pat::None => true,
        Pat::Some(q) | Pat::Ok(q) | Pat::Err(q) => pat_is_irrefutable_simple(q),
        _ => false,
    };
    arms.len() == 2 && !matches!(arms[0].0, Pat::Wild) && arms.iter().all(|(p, _)| simple(p))
}

fn flatten_conjuncts(expr: &E, out: &mut Vec<E>) {
    match expr {
        E::BoolBin(SmtBoolOp::And, lhs, rhs) => {
            flatten_conjuncts(lhs, out);
            flatten_conjuncts(rhs, out);
        }
        E::Not(inner) => match inner.as_ref() {
            E::Not(inner2) => flatten_conjuncts(inner2, out),
            E::BoolBin(SmtBoolOp::Or, lhs, rhs) => {
                flatten_conjuncts(&E::Not(lhs.clone()), out);
                flatten_conjuncts(&E::Not(rhs.clone()), out);
            }
            E::Cmp(op, lhs, rhs) => {
                out.push(E::Cmp(cmp_complement(*op), lhs.clone(), rhs.clone()));
            }
            E::BoolLit(true) => out.push(E::BoolLit(false)),
            E::BoolLit(false) => out.push(E::BoolLit(true)),
            _ => out.push(expr.clone()),
        },
        E::Cmp(SmtCmpOp::Eq, lhs, rhs) => {
            out.push(expr.clone());
            if matches!(rhs.as_ref(), E::BoolLit(true)) {
                flatten_conjuncts(lhs, out);
            } else if matches!(rhs.as_ref(), E::BoolLit(false)) {
                flatten_conjuncts(&E::Not(lhs.clone()), out);
            } else if matches!(lhs.as_ref(), E::BoolLit(true)) {
                flatten_conjuncts(rhs, out);
            } else if matches!(lhs.as_ref(), E::BoolLit(false)) {
                flatten_conjuncts(&E::Not(rhs.clone()), out);
            }
        }
        E::Cmp(SmtCmpOp::Ne, lhs, rhs) => {
            out.push(expr.clone());
            if matches!(rhs.as_ref(), E::BoolLit(true)) {
                flatten_conjuncts(&E::Not(lhs.clone()), out);
            } else if matches!(rhs.as_ref(), E::BoolLit(false)) {
                flatten_conjuncts(lhs, out);
            }
        }
        _ => out.push(expr.clone()),
    }
}

const fn cmp_complement(op: SmtCmpOp) -> SmtCmpOp {
    use SmtCmpOp::{Eq, Ge, Gt, Le, Lt, Ne};
    match op {
        Eq => Ne,
        Ne => Eq,
        Lt => Ge,
        Ge => Lt,
        Gt => Le,
        Le => Gt,
    }
}

const fn cmp_flip(op: SmtCmpOp) -> SmtCmpOp {
    use SmtCmpOp::{Eq, Ge, Gt, Le, Lt, Ne};
    match op {
        Eq => Eq,
        Ne => Ne,
        Lt => Gt,
        Gt => Lt,
        Le => Ge,
        Ge => Le,
    }
}

const fn is_distinct_smt_lit(a: &E, b: &E) -> bool {
    match (a, b) {
        (E::BoolLit(x), E::BoolLit(y)) => *x != *y,
        (E::FloatLit(w1, x), E::FloatLit(w2, y)) => *w1 as u8 == *w2 as u8 && *x != *y,
        _ => false,
    }
}

fn distinct_int_lit(a: &E, b: &E) -> bool {
    matches!((a, b), (E::IntLit(x, _), E::IntLit(y, _)) if x != y)
}

fn flatten_disjuncts(expr: &E, out: &mut Vec<E>) {
    match expr {
        E::BoolBin(SmtBoolOp::Or, lhs, rhs) => {
            flatten_disjuncts(lhs, out);
            flatten_disjuncts(rhs, out);
        }
        _ => out.push(expr.clone()),
    }
}

fn atoms_contradict_atom(atoms: &[E], candidate: &E) -> bool {
    if atoms.iter().any(|b| pair_contradicts(candidate, b)) {
        return true;
    }
    let mut extra = Vec::new();
    flatten_conjuncts(candidate, &mut extra);
    if extra.iter().any(|a| matches!(a, E::BoolLit(false))) {
        return true;
    }
    for a in &extra {
        for b in atoms {
            if pair_contradicts(a, b) {
                return true;
            }
        }
    }
    // Check `Not(And(p, q))` in `atoms` where every conjunct of `And(p, q)` is in `atoms ∪ extra`.
    for b in atoms {
        if let E::Not(inner) = b
            && matches!(inner.as_ref(), E::BoolBin(SmtBoolOp::And, _, _))
        {
            let mut need = Vec::new();
            flatten_conjuncts(inner, &mut need);
            if !need.is_empty()
                && need
                    .iter()
                    .all(|n| atoms.contains(n) || extra.contains(n))
            {
                return true;
            }
        }
    }
    false
}

fn pair_contradicts(a: &E, b: &E) -> bool {
    if matches!(a, E::Not(x) if x.as_ref() == b) || matches!(b, E::Not(x) if x.as_ref() == a) {
        return true;
    }
    if let (E::Cmp(op1, l1, r1), E::Cmp(op2, l2, r2)) = (a, b) {
        let comp = cmp_complement(*op1);
        if (*op2 == comp && l1 == l2 && r1 == r2)
            || (*op2 == cmp_flip(comp) && l1 == r2 && r1 == l2)
        {
            return true;
        }
        // `x == y` contradicts `x < y` and `x > y` (and symmetrically `y < x`, `y > x`).
        if (*op1 == SmtCmpOp::Eq && matches!(*op2, SmtCmpOp::Lt | SmtCmpOp::Gt)
            || *op2 == SmtCmpOp::Eq && matches!(*op1, SmtCmpOp::Lt | SmtCmpOp::Gt))
            && ((l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2))
        {
            return true;
        }
        if *op1 == SmtCmpOp::Eq && *op2 == SmtCmpOp::Eq {
            if l1 == l2 && (is_distinct_smt_lit(r1, r2) || distinct_int_lit(r1, r2)) {
                return true;
            }
            if r1 == r2 && (is_distinct_smt_lit(l1, l2) || distinct_int_lit(l1, l2)) {
                return true;
            }
        }
    }
    false
}

/// Collects the `defined` facts of every [`SmtExpr::Partial`] that is evaluated whenever `e`
/// is evaluated and, if `asserted`, evaluates to true.
///
/// Right operands of `||`/`=>`, `ite` branches, quantifier bodies and outcome stages are
/// conditional and contribute nothing. The right operand of `&&` is reached only when the
/// conjunction is asserted true.
#[deny(clippy::wildcard_enum_match_arm)]
fn collect_strict_definedness(e: &E, asserted: bool, out: &mut Vec<E>) {
    match e {
        E::Partial { value, defined } => {
            out.push((**defined).clone());
            collect_strict_definedness(value, asserted, out);
        }
        E::BoolBin(SmtBoolOp::And, lhs, rhs) => {
            collect_strict_definedness(lhs, asserted, out);
            if asserted {
                collect_strict_definedness(rhs, true, out);
            }
        }
        E::BoolBin(SmtBoolOp::Or | SmtBoolOp::Implies, lhs, _) | E::Ite(lhs, _, _) => {
            collect_strict_definedness(lhs, false, out);
        }
        E::Not(inner) => {
            if asserted
                && let E::BoolBin(SmtBoolOp::Or | SmtBoolOp::Implies, lhs, rhs) = inner.as_ref()
            {
                collect_strict_definedness(lhs, false, out);
                collect_strict_definedness(rhs, false, out);
            } else {
                collect_strict_definedness(inner, false, out);
            }
        }
        E::Let(_, _, value, body) => {
            collect_strict_definedness(value, false, out);
            collect_strict_definedness(body, asserted, out);
        }
        E::Exists(..)
        | E::Outcome(_)
        | E::Var(..)
        | E::IntLit(..)
        | E::FloatLit(..)
        | E::BoolLit(_)
        | E::Optional(SmtOption::None(_)) => {}
        E::Optional(SmtOption::Some(a) | SmtOption::Payload(a))
        | E::FloatUnary(_, _, a)
        | E::Coerce(_, _, a)
        | E::Undef(_, a) => collect_strict_definedness(a, false, out),
        E::Bits(_, _, a, b)
        | E::Cmp(_, a, b)
        | E::Arith(_, _, _, a, b)
        | E::FloatBin(_, _, a, b) => {
            collect_strict_definedness(a, false, out);
            collect_strict_definedness(b, false, out);
        }
        E::Apply(_, _, args) | E::Bv(_, _, _, args) => {
            for a in args {
                collect_strict_definedness(a, false, out);
            }
        }
    }
}

impl Query {
    /// Definedness facts of `?` operands on the strict spine of the guards: they hold in every
    /// model where all guards evaluate to true.
    fn unconditional_facts(&self) -> Vec<E> {
        let mut out = Vec::new();
        for g in &self.guards {
            collect_strict_definedness(g, true, &mut out);
        }
        out
    }

    /// Syntactic refutation of the conjunction of the guards.
    ///
    /// Only guards and [`Self::unconditional_facts`] are used, so a `?` reached only under a
    /// short-circuit or a branch never contributes a fact.
    #[doc(hidden)]
    #[must_use]
    pub fn contradictory(&self) -> bool {
        let mut atoms = Vec::with_capacity(self.guards.len());
        for g in &self.guards {
            flatten_conjuncts(g, &mut atoms);
        }
        for fact in self.unconditional_facts() {
            flatten_conjuncts(&fact, &mut atoms);
        }
        if atoms.iter().any(|a| matches!(a, E::BoolLit(false))) {
            return true;
        }
        for (i, a) in atoms.iter().enumerate() {
            // Check `!(p && q)` when all conjuncts of `p && q` are already asserted.
            if let E::Not(inner) = a
                && matches!(inner.as_ref(), E::BoolBin(SmtBoolOp::And, _, _))
            {
                let mut need = Vec::new();
                flatten_conjuncts(inner, &mut need);
                if !need.is_empty() && need.iter().all(|n| atoms.contains(n)) {
                    return true;
                }
            }
            // Check `p || q` when every disjunct contradicts the asserted atoms.
            if matches!(a, E::BoolBin(SmtBoolOp::Or, _, _)) {
                let mut disjuncts = Vec::new();
                flatten_disjuncts(a, &mut disjuncts);
                if !disjuncts.is_empty()
                    && disjuncts.iter().all(|d| atoms_contradict_atom(&atoms, d))
                {
                    return true;
                }
            }
            for b in &atoms[i + 1..] {
                if pair_contradicts(a, b) {
                    return true;
                }
            }
        }
        false
    }
}

/// Exhaustive check for any checked arithmetic / bitvector operation inside an already-lowered
/// [`SmtExpr`] (catches ops introduced by inlining `Call`/`Const`/`Let`).
#[deny(clippy::wildcard_enum_match_arm)]
fn smt_expr_has_checked_op(e: &E) -> bool {
    match e {
        E::Arith(Mode::Checked, ..) | E::Bv(Mode::Checked, ..) | E::Undef(..) => true,
        E::Var(..) | E::IntLit(..) | E::FloatLit(..) | E::BoolLit(_) => false,
        E::Outcome(es)
        | E::Apply(_, _, es)
        | E::Bv(Mode::Wrapping | Mode::Optional, _, _, es) => {
            es.iter().any(smt_expr_has_checked_op)
        }
        E::Exists(_, inner)
        | E::Not(inner)
        | E::FloatUnary(_, _, inner)
        | E::Coerce(_, _, inner) => smt_expr_has_checked_op(inner),
        E::Optional(opt) => match opt {
            SmtOption::None(_) => false,
            SmtOption::Some(inner) | SmtOption::Payload(inner) => smt_expr_has_checked_op(inner),
        },
        E::Bits(_, _, a, b)
        | E::BoolBin(_, a, b)
        | E::Cmp(_, a, b)
        | E::Arith(Mode::Wrapping | Mode::Optional, _, _, a, b)
        | E::FloatBin(_, _, a, b)
        | E::Let(_, _, a, b)
        | E::Partial {
            value: a,
            defined: b,
        } => smt_expr_has_checked_op(a) || smt_expr_has_checked_op(b),
        E::Ite(c, t, f) => {
            smt_expr_has_checked_op(c) || smt_expr_has_checked_op(t) || smt_expr_has_checked_op(f)
        }
    }
}

fn has_checked_arithmetic(e: &Expr) -> bool {
    let div_or_rem = matches!(
        e,
        Expr::Binary {
            op: BinOp::Div | BinOp::Rem,
            ..
        } | Expr::QualCall {
            builtin: Some(B::IntTruncDiv(_) | B::IntTruncRem(_)),
            ..
        }
    ) && matches!(e.ty(), Ty::Int(_));
    let fixed_width_overflow = matches!(
        e,
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul,
            ..
        } | Expr::Unary { op: UnOp::Neg, .. }
            | Expr::QualCall {
                builtin: Some(B::IntDivS(_) | B::IntRemS(_) | B::IntSext(_)),
                ..
            }
    ) && matches!(e.ty(), Ty::Int(w) if *w != W::Int);
    if div_or_rem || fixed_width_overflow {
        return true;
    }
    let mut found = false;
    kayo_lang_core::lang::core_ir::for_each_child(e, &mut |child| found |= has_checked_arithmetic(child));
    found
}

impl Plan {
    fn function_bounds(&mut self, core: &CoreProgram) {
        for f in &core.fns {
            if !f
                .requires
                .iter()
                .chain(&f.decreases)
                .chain([&f.body])
                .any(has_checked_arithmetic)
            {
                continue;
            }
            let location = format!("fn {}", f.name);
            let mut c = Lower::new(core);
            let lowered = (|| {
                c.const_params(&f.generic_params)?;
                let env = c.params(&f.params)?;
                if let Some(req) = &f.requires {
                    let g = c.lower_to_smt_ir(req, &env, 0)?;
                    c.query.guards.push(g);
                }
                for e in f.decreases.iter().chain([&f.body]) {
                    let value = c.lower_to_smt_ir(e, &env, 0)?;
                    c.query.updates.push((None, value));
                }
                Some(())
            })();
            if lowered.is_some() {
                self.bounds.push((location, c.query));
            } else {
                self.unsupported_bounds.push(location);
            }
        }
        for k in &core.consts {
            if !has_checked_arithmetic(&k.value) {
                continue;
            }
            let location = format!("const {}", k.name);
            let mut c = Lower::new(core);
            if let Some(e) = c.lower_to_smt_ir(&k.value, &Scope::new(), 0) {
                c.query.updates.push((None, e));
                self.bounds.push((location, c.query));
            } else {
                self.unsupported_bounds.push(location);
            }
        }
    }

    /// Lightweight overlap-only analysis skipping Z3 law/bounds lowering (used by `dsl check`).
    #[must_use]
    pub fn lower_overlaps_only(core: &CoreProgram) -> (Self, OverlapSummary) {
        let plan = Self {
            digest: core.semantic_digest.clone(),
            ..Self::default()
        };
        let mut overlaps = OverlapSummary::default();
        for m in &core.machines {
            for (i, r) in m.rules.iter().enumerate() {
                if r.input.is_some() || r.has_input_parens {
                    continue;
                }
                for s in &m.rules[i + 1..] {
                    if s.input.is_some() || s.has_input_parens {
                        continue;
                    }
                    if kayo_lang_core::lang::core_ir::rules_provably_disjoint(r, s) {
                        overlaps.proven_disjoint += 1;
                        continue;
                    }
                    let mut c = Lower::pair(core);
                    c.abstract_non_scalar = true;
                    let complete = (|| {
                        let pre = c.tapes(m)?;
                        let cr = c.guards_for_overlap(m, r, &pre)?;
                        let cs = c.guards_for_overlap(m, s, &pre)?;
                        Some(cr && cs)
                    })();
                    if complete.is_some() && c.query.contradictory() {
                        overlaps.proven_disjoint += 1;
                        continue;
                    }
                    overlaps
                        .unresolved
                        .push(format!("{}: {} <-> {}", m.name, r.name, s.name));
                }
            }
        }
        (plan, overlaps)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "lowers laws, function bounds, rule bounds, and rule-pair overlaps into one SMT plan"
    )]
    pub fn lower(core: &CoreProgram) -> (Self, OverlapSummary) {
        let machines = &core.machines;
        let mut overlaps = OverlapSummary::default();
        let mut plan = Self {
            digest: core.semantic_digest.clone(),
            ..Self::default()
        };
        for law in &core.laws {
            let cases = Lower::law(core, machines, law);
            plan.laws.push(Law {
                name: law.name.clone(),
                cases,
            });
        }
        for hook in &core.hooks {
            if !hook.generic_params.is_empty() {
                for law in &hook.laws {
                    plan.laws.push(Law {
                        name: format!("{}::{}", hook.name, law.name),
                        cases: None,
                    });
                }
                continue;
            }
            for law in &hook.laws {
                plan.laws.push(Law {
                    name: format!("{}::{}", hook.name, law.name),
                    cases: Lower::law(core, machines, law),
                });
            }
        }
        plan.function_bounds(core);
        for m in machines {
            for (i, r) in m.rules.iter().enumerate() {
                let mut c = Lower::new(core);
                if c.const_params(&m.generic_params).is_some()
                    && let Some(pre) = c.tapes(m)
                    && c.transition(m, r, &pre).is_some()
                {
                    plan.bounds
                        .push((format!("{}::{}", m.name, r.name), c.query));
                } else if r
                    .diffs
                    .iter()
                    .filter_map(|d| d.after.as_ref())
                    .chain(&r.ret_expr)
                    .chain(r.state_trans.iter().map(|t| &t.to))
                    .chain(r.where_clauses.iter().map(|clause| match clause {
                        WhereClause::Let(_, e)
                        | WhereClause::Requires(e)
                        | WhereClause::Emit(e) => e,
                    }))
                    .any(has_checked_arithmetic)
                {
                    plan.unsupported_bounds
                        .push(format!("{}::{}", m.name, r.name));
                }
                if r.input.is_some() || r.has_input_parens {
                    continue;
                }
                for s in &m.rules[i + 1..] {
                    if s.input.is_some() || s.has_input_parens {
                        continue;
                    }
                    if kayo_lang_core::lang::core_ir::rules_provably_disjoint(r, s) {
                        overlaps.proven_disjoint += 1;
                        continue;
                    }
                    let mut c_syn = Lower::pair(core);
                    c_syn.abstract_non_scalar = true;
                    let syn_complete = (|| {
                        let pre = c_syn.tapes(m)?;
                        let cr = c_syn.guards_for_overlap(m, r, &pre)?;
                        let cs = c_syn.guards_for_overlap(m, s, &pre)?;
                        Some(cr && cs)
                    })();
                    if syn_complete.is_some() && c_syn.query.contradictory() {
                        overlaps.proven_disjoint += 1;
                        plan.pairs.push(Pair {
                            machine: m.name.clone(),
                            a: r.name.clone(),
                            b: s.name.clone(),
                            query: None,
                            abstracted: false,
                            syntactic_disjoint: true,
                        });
                        continue;
                    }
                    overlaps
                        .unresolved
                        .push(format!("{}: {} <-> {}", m.name, r.name, s.name));
                    let mut c = Lower::pair(core);
                    let complete = (|| {
                        let pre = c.tapes(m)?;
                        c.guards(m, r, &pre)?;
                        c.guards(m, s, &pre)?;
                        Some(true)
                    })();
                    let is_complete = complete == Some(true);
                    let abstracted = !is_complete || !c.query.functions.is_empty();
                    plan.pairs.push(Pair {
                        machine: m.name.clone(),
                        a: r.name.clone(),
                        b: s.name.clone(),
                        query: complete
                            .filter(|_| !c.projected_pattern)
                            .map(|_| c.query),
                        abstracted,
                        syntactic_disjoint: false,
                    });
                }
            }
        }
        (plan, overlaps)
    }
}

/// Returns `true` if `expr` contains a `?` (`Expr::Try`) operator anywhere inside it.
fn expr_has_try(expr: &Expr) -> bool {
    if matches!(expr, Expr::Try(..)) {
        return true;
    }
    let mut found = false;
    kayo_lang_core::lang::core_ir::for_each_child(expr, &mut |child| {
        if !found && expr_has_try(child) {
            found = true;
        }
    });
    found
}

/// Returns `true` if an autonomous rule can silently return `StepFlow::Stuck` after its
/// `WhereClause::Requires` pass (via `WhereClause::Let`/`Emit`, or `?` in `diffs`/`state_trans`).
fn earlier_rule_can_fail_after_requires(r: &RuleDecl) -> bool {
    if r.where_clauses.iter().any(|wc| match wc {
        WhereClause::Requires(e) => expr_has_try(e),
        WhereClause::Let(..) | WhereClause::Emit(..) => true,
    }) {
        return true;
    }
    if r.diffs
        .iter()
        .filter_map(|d| d.after.as_ref())
        .any(expr_has_try)
    {
        return true;
    }
    if r.state_trans.as_ref().is_some_and(|st| expr_has_try(&st.to)) {
        return true;
    }
    false
}

/// Lowers a depth-2 consecutive machine rule window `(rule_a -> rule_b)` using sound scalar-tape
/// frame projection, exact scalar state-payload threading, ignoring `WhereClause::Emit`, and
/// negating lowerable higher-priority same-state autonomous rules (only for autonomous targets!).
///
/// Returns `Some((query, abstracted))` where `query.premises_only_script()` is `Unsat` ONLY if
/// `rule_b` is provably unreachable immediately after `rule_a` (100% sound over-approximation for
/// `Unsat`; `Sat` models when `abstracted == true` MUST NOT be treated as verified witnesses).
#[doc(hidden)]
#[must_use]
#[expect(clippy::too_many_lines, reason = "lowers priority shadowing, rule_a transition, scalar frame, state-payload threading, and rule_b enabledness")]
pub fn lower_rule_window(
    core: &CoreProgram,
    machine_name: &str,
    first_rule: &str,
    second_rule: &str,
) -> Option<(Query, bool)> {
    let m = core.machines.iter().find(|m| m.name == machine_name)?;
    let (idx_a, r_a) = m
        .rules
        .iter()
        .enumerate()
        .find(|(_, r)| r.name == first_rule)?;
    let (idx_b, r_b) = m
        .rules
        .iter()
        .enumerate()
        .find(|(_, r)| r.name == second_rule)?;

    let mut c = Lower::new(core);
    c.ignore_emit = true;
    c.observations = Some(Observations {
        effects: &core.fn_effects,
    });
    // Share `state.*` inputs across `r_a` and earlier same-state autonomous rules on `pre`.
    c.shared = Some(BTreeMap::new());
    c.allow_bitwise = true;

    // Scalar-tape frame projection: model all scalar tapes concretely, non-scalar tapes as framed.
    let mut pre = Tapes::new();
    let mut has_non_scalar_tape = false;
    for t in &m.tapes {
        if let Some(v) = c.input(&t.ty) {
            pre.insert(t.name.clone(), Binding::Scalar(v));
        } else {
            has_non_scalar_tape = true;
            pre.insert(t.name.clone(), Binding::Tape(t.name.clone()));
        }
    }

    // Priority shadowing for step 1: ONLY applies when `r_a` is autonomous (callable rules are
    // invoked explicitly by name and are NEVER shadowed by earlier autonomous rules!).
    let first_is_callable = r_a.input.is_some() || r_a.has_input_parens;
    if !first_is_callable {
        let a_from = r_a.state_trans.as_ref().map(|st| match &st.from {
            StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s.as_str(),
        });
        for earlier in &m.rules[..idx_a] {
            if earlier.input.is_some()
                || earlier.has_input_parens
                || earlier_rule_can_fail_after_requires(earlier)
            {
                continue;
            }
            let e_from = earlier.state_trans.as_ref().map(|st| match &st.from {
                StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s.as_str(),
            });
            if e_from != a_from {
                continue;
            }
            let saved_guards_len = c.query.guards.len();
            let saved_funcs_len = c.query.functions.len();
            let saved_proj = c.projected_pattern;
            c.projected_pattern = false;
            let saved_obs = c.observations.take();
            let lowered_earlier = c.guards(m, earlier, &pre).is_some()
                && !c.projected_pattern
                && c.query.functions.len() == saved_funcs_len;
            c.observations = saved_obs;
            c.projected_pattern = saved_proj;
            let added: Vec<E> = c.query.guards.drain(saved_guards_len..).collect();
            if !lowered_earlier {
                c.query.functions.truncate(saved_funcs_len);
            } else if added.is_empty() {
                // Unconditionally enabled earlier rule in the same state completely shadows `r_a`.
                c.query.guards.push(E::BoolLit(false));
            } else {
                let mut conj = added[0].clone();
                for g in added.into_iter().skip(1) {
                    conj = E::BoolBin(SmtBoolOp::And, Box::new(conj), Box::new(g));
                }
                c.query.guards.push(E::Not(Box::new(conj)));
            }
        }
    }

    // Lower rule_a's enabledness on `pre` (best-effort per-clause so non-scalar guards don't abort).
    let env_a = c.head(m, r_a, &pre)?;
    let mut scope_a = env_a;
    let mut dropped_guard = false;
    for wc in &r_a.where_clauses {
        match wc {
            WhereClause::Requires(e) => {
                if let Some(g) = c.lower_to_smt_ir(e, &scope_a, 0) {
                    c.query.guards.push(g);
                } else {
                    dropped_guard = true;
                }
            }
            WhereClause::Let(p, e) => {
                if !lower_rule_window_let(&mut c, p, e, &mut scope_a) {
                    dropped_guard = true;
                }
            }
            WhereClause::Emit(_) => {}
        }
    }

    // Compute scalar-projected post-tapes `post` after rule_a.
    let mut post = Tapes::new();
    for t in &m.tapes {
        let Some(pre_b) = pre.get(&t.name) else {
            continue;
        };
        if let Binding::Scalar(pre_e) = pre_b {
            if let Some(after_expr) = r_a
                .diffs
                .iter()
                .find(|d| d.tape == t.name)
                .and_then(|d| d.after.as_ref())
            {
                let post_var = c.input(&t.ty)?;
                if let Some(val) = c
                    .lower_to_smt_ir(after_expr, &scope_a, 0)
                    .and_then(|v| v.coerce(&t.ty))
                {
                    c.query.updates.push((Some(post_var.clone()), val));
                } else {
                    // Unconstrained scalar post-var (sound over-approximation for Unsat).
                    dropped_guard = true;
                }
                post.insert(t.name.clone(), Binding::Scalar(post_var));
            } else {
                // Frame condition: untouched scalar tape stays equal to pre_e.
                post.insert(t.name.clone(), Binding::Scalar(pre_e.clone()));
            }
        } else if r_a
            .diffs
            .iter()
            .any(|d| d.tape == t.name && d.after.is_some())
        {
            post.insert(t.name.clone(), Binding::Tape(format!("post:{}", t.name)));
        } else {
            post.insert(t.name.clone(), Binding::Tape(t.name.clone()));
        }
    }

    // Build a FRESH step-2 shared-input table for `r_b` (NEVER reusing step-1 `state.*` or
    // `argument.*` variables!), threading `r_a.state_trans.to` scalar payloads when exact.
    let mut post_shared: BTreeMap<String, E> = BTreeMap::new();
    let b_from = r_b.state_trans.as_ref().map(|st| match &st.from {
        StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s.as_str(),
    });
    if let (Some(st_a), Some(b_from_name)) = (&r_a.state_trans, b_from) {
        match &st_a.to {
            Expr::QualCall { op, args, .. } => {
                if op != b_from_name {
                    // Direct state constructor mismatch: statically impossible!
                    c.query.guards.push(E::BoolLit(false));
                } else if let Some(arg_exprs) = args {
                    let types = m.state_tuple(op);
                    for (i, (arg_e, ty)) in arg_exprs.iter().zip(types).enumerate() {
                        if let Some(post_st_var) = c.input(ty) {
                            if let Some(val) = c
                                .lower_to_smt_ir(arg_e, &scope_a, 0)
                                .and_then(|v| v.coerce(ty))
                            {
                                c.query.updates.push((Some(post_st_var.clone()), val));
                                post_shared.insert(state_payload_key(op, i), post_st_var);
                            } else {
                                dropped_guard = true;
                            }
                        } else {
                            dropped_guard = true;
                        }
                    }
                }
            }
            Expr::CtorStruct {
                variant, fields, ..
            } => {
                if variant == b_from_name {
                    let sfields = m.state_fields(variant);
                    for (fname, fexpr) in fields {
                        if let Some(fd) = sfields.iter().find(|f| f.name == *fname) {
                            if let Some(post_st_var) = c.input(&fd.ty) {
                                if let Some(val) = c
                                    .lower_to_smt_ir(fexpr, &scope_a, 0)
                                    .and_then(|v| v.coerce(&fd.ty))
                                {
                                    c.query.updates.push((Some(post_st_var.clone()), val));
                                    post_shared.insert(state_payload_key(variant, fname), post_st_var);
                                } else {
                                    dropped_guard = true;
                                }
                            } else {
                                dropped_guard = true;
                            }
                        }
                    }
                } else {
                    c.query.guards.push(E::BoolLit(false));
                }
            }
            _ => {
                // Dynamic target state (`if`/`match`/call): leave post-state unconstrained (sound).
                dropped_guard = true;
            }
        }
    }
    c.shared = Some(post_shared);

    // Priority shadowing for step 2 on `post`: ONLY when `r_b` is autonomous.
    let second_is_callable = r_b.input.is_some() || r_b.has_input_parens;
    if !second_is_callable {
        for earlier in &m.rules[..idx_b] {
            if earlier.input.is_some()
                || earlier.has_input_parens
                || earlier_rule_can_fail_after_requires(earlier)
            {
                continue;
            }
            let e_from = earlier.state_trans.as_ref().map(|st| match &st.from {
                StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s.as_str(),
            });
            if e_from != b_from {
                continue;
            }
            let saved_guards_len = c.query.guards.len();
            let saved_funcs_len = c.query.functions.len();
            let saved_proj = c.projected_pattern;
            c.projected_pattern = false;
            let saved_obs = c.observations.take();
            let lowered_earlier = c.guards(m, earlier, &post).is_some()
                && !c.projected_pattern
                && c.query.functions.len() == saved_funcs_len;
            c.observations = saved_obs;
            c.projected_pattern = saved_proj;
            let added: Vec<E> = c.query.guards.drain(saved_guards_len..).collect();
            if !lowered_earlier {
                c.query.functions.truncate(saved_funcs_len);
            } else if added.is_empty() {
                // Unconditionally enabled earlier rule in the same state completely shadows `r_b`.
                c.query.guards.push(E::BoolLit(false));
            } else {
                let mut conj = added[0].clone();
                for g in added.into_iter().skip(1) {
                    conj = E::BoolBin(SmtBoolOp::And, Box::new(conj), Box::new(g));
                }
                c.query.guards.push(E::Not(Box::new(conj)));
            }
        }
    }

    // Lower rule_b's enabledness on `post`.
    let env_b = c.head(m, r_b, &post)?;
    let mut scope_b = env_b;
    for wc in &r_b.where_clauses {
        match wc {
            WhereClause::Requires(e) => {
                if let Some(g) = c.lower_to_smt_ir(e, &scope_b, 0) {
                    c.query.guards.push(g);
                } else {
                    dropped_guard = true;
                }
            }
            WhereClause::Let(p, e) => {
                if !lower_rule_window_let(&mut c, p, e, &mut scope_b) {
                    dropped_guard = true;
                }
            }
            WhereClause::Emit(_) => {}
        }
    }

    let abstracted =
        has_non_scalar_tape || dropped_guard || c.projected_pattern || !c.query.functions.is_empty();
    Some((c.query, abstracted))
}

/// Lowers a single `WhereClause::Let(p, e)` inside [`lower_rule_window`], handling non-scalar
/// `Option<Int>` values identically to [`Lower::guards`] and rolling back any emitted guards or
/// fresh inputs if `c.pattern` cannot bind `p`.
fn lower_rule_window_let(c: &mut Lower<'_>, p: &Pat, e: &Expr, scope: &mut Scope) -> bool {
    let Some(val) = c.lower_to_smt_ir(e, scope, 0) else {
        return false;
    };
    let guards_len = c.query.guards.len();
    let inputs_len = c.query.inputs.len();
    let mut bindings = Scope::new();
    let non_scalar = e.ty().repr().is_none_or(|r| scalar(&r).is_err());
    if non_scalar {
        if matches!(e.ty(), Ty::Option(_)) {
            let id = c.fresh();
            c.query.guards.push(val.clone().bind(id, E::BoolLit(true)));
        }
        if c.pattern(p, &Binding::Scalar(val), &mut bindings).is_some() {
            scope.extend(bindings);
            true
        } else {
            c.query.guards.truncate(guards_len);
            c.query.inputs.truncate(inputs_len);
            false
        }
    } else {
        let id = c.fresh();
        c.query.inputs.push((id, val.sort()));
        let var = E::variable(id, val.sort());
        c.query.guards.push(var.clone().equal(val));
        if c.pattern(p, &Binding::Scalar(var), &mut bindings).is_some() {
            scope.extend(bindings);
            true
        } else {
            c.query.guards.truncate(guards_len);
            c.query.inputs.truncate(inputs_len);
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_core::lang::core_ir::VarId;

    fn elaborate(src: &str) -> CoreProgram {
        kayo_lang_core::lang::elaborate_spec(src).expect("valid spec")
    }

    fn var(id: u32, name: &str) -> VarId {
        VarId {
            id,
            name_hint: name.into(),
        }
    }

    #[test]
    fn a_const_generic_call_without_its_arguments_is_unsupported() {
        fn erase(e: &mut Expr) {
            if let Expr::Call { generic_args, .. } = e {
                generic_args.clear();
            }
            kayo_lang_core::lang::core_ir::for_each_child_mut(e, &mut erase);
        }
        let core = elaborate(
            "fn f<const N: Nat >= 2>() -> Int { N }\n\
             fn g<const N: Nat >= 2>() -> Int { 6 / f::<N>() }",
        );
        let g = core.fns.iter().find(|f| f.name == "g").expect("g");
        let lower = |body: &Expr| {
            let mut c = Lower::new(&core);
            c.const_params(&g.generic_params)?;
            c.lower_to_smt_ir(body, &Scope::new(), 0)
        };
        assert!(lower(&g.body).is_some());
        let mut erased = g.body.clone();
        erase(&mut erased);
        assert!(lower(&erased).is_none());
    }

    #[test]
    fn irrefutable_simple_patterns() {
        let x = var(1, "x");
        let y = var(2, "y");
        assert!(pat_is_irrefutable_simple(&Pat::Wild));
        assert!(pat_is_irrefutable_simple(&Pat::Tuple(
            Pat::Bind(x.clone()).into(),
            Pat::Bind(y).into(),
        )));
        assert!(!pat_is_irrefutable_simple(&Pat::Int(1)));
        assert!(!pat_is_irrefutable_simple(&Pat::Some(Pat::Wild.into())));
        assert!(!pat_is_irrefutable_simple(&Pat::Tuple(
            Pat::Bind(x.clone()).into(),
            Pat::At(x, Pat::Wild.into()).into(),
        )));
    }

    #[test]
    fn undef_is_a_path_conditioned_refusal() {
        let core = elaborate(
            r#"fn pick(b: Bool) -> U8 { if b { 7 } else { undef("neg_index") } }
               fn sum(b: Bool, x: U8) -> U8 { if b { undef("no_sum") } else { x + 1 } }
               law total: forall b: Bool. b ==> pick(b) == 7;"#,
        );
        let (plan, _) = Plan::lower(&core);
        let law = plan.laws.iter().find(|l| l.name == "total").expect("law");
        let script = law.cases.as_ref().expect("lowered")[0].1.script();
        let refusal = "neg_index"
            .bytes()
            .fold("0".to_owned(), |n, b| format!("(+ (* {n} 256) {b})"));
        assert!(script.contains("(not (and"), "{script}");
        assert!(!script.contains(&refusal), "{script}");
        let bounds: Vec<String> = plan
            .bounds
            .iter()
            .flat_map(|(_, q)| q.bounds())
            .map(|(op, _)| op)
            .collect();
        assert_eq!(bounds, ["U8::Add"]);
    }

    #[test]
    fn rule_window_reads_updated_non_scalar_tape_through_fresh_binding() {
        let core = elaborate(
            "machine Q {
                 tapes { q: List<U8>, }
                 rule fill() { q: _ => [1], }
                 rule drain() { q: q => [], } where { requires List::len(q) == 0; }
             }",
        );
        let (query, abstracted) = lower_rule_window(&core, "Q", "fill", "drain").expect("window");
        assert!(abstracted);
        let names: Vec<&str> = query.functions.iter().map(|(n, ..)| n.as_str()).collect();
        assert!(names.contains(&"tape:post:q"), "{names:?}");
        assert!(!names.contains(&"tape:q"), "{names:?}");
    }

    #[test]
    fn rule_bounds_cover_the_return_expression() {
        let core = elaborate(
            "machine R {
                 tapes { v: U8, }
                 rule read(a: U8) -> U8 { v: cur, } where { cur + a }
             }",
        );
        let (plan, _) = Plan::lower(&core);
        let (_, query) = plan
            .bounds
            .iter()
            .find(|(n, _)| n == "R::read")
            .expect("bounded rule");
        assert!(
            query
                .updates
                .iter()
                .any(|(_, e)| matches!(e, E::Arith(Mode::Checked, SmtArithOp::Add, ..))),
            "{query:?}"
        );
    }

    #[test]
    fn match_try_payload_is_not_assumed_to_be_identity() {
        let core = elaborate(
            "machine O {
                 tapes { r: Result<U8, U8>, n: U8, }
                 rule a { n: k => k, } where {
                     requires (match r { Result::Ok(x) => Option::Some(x - 1), _ => Option::None })? == 0;
                 }
                 rule b { n: k => k, } where {
                     requires (match r { Result::Ok(x) => Option::Some(x), _ => Option::None })? == 1;
                 }
             }",
        );
        let (_, overlaps) = Plan::lower_overlaps_only(&core);
        assert_eq!(overlaps.proven_disjoint, 0, "{:?}", overlaps.unresolved);
        assert_eq!(overlaps.unresolved, vec!["O: a <-> b".to_owned()]);
    }

    #[test]
    fn rule_head_name_shared_by_state_and_tape_is_guarded() {
        let core = elaborate(
            "machine M {
                 tapes { x: U8, }
                 states { Start, Ready { v: U8 }, terminal Done, }
                 rule begin(): Start -> Ready { v: 7 } { x: n => n, }
                 rule set(): Ready { v } -> Done { x: v => 1, }
             }",
        );
        let m = core.machines.iter().find(|m| m.name == "M").expect("M");
        let r = m.rules.iter().find(|r| r.name == "set").expect("set");
        let mut c = Lower::new(&core);
        let pre = c.tapes(m).expect("scalar tapes");
        c.head(m, r, &pre).expect("lowerable head");
        assert_eq!(c.query.guards.len(), 1, "{:?}", c.query.guards);
        assert!(matches!(c.query.guards[0], E::Cmp(SmtCmpOp::Eq, ..)));
    }

    #[test]
    fn try_under_short_circuit_is_not_syntactically_disjoint() {
        let core = elaborate(
            "machine Hoist {
                 tapes { f: Bool, o: Option<U8>, }
                 rule a { f: b => b, o: p => p, } where { requires b || p? > 0; }
                 rule b { o: q => q, } where { requires q == Option::None; }
             }",
        );
        let (_, overlaps) = Plan::lower_overlaps_only(&core);
        assert_eq!(overlaps.proven_disjoint, 0, "{:?}", overlaps.unresolved);
        assert_eq!(overlaps.unresolved, vec!["Hoist: a <-> b".to_owned()]);
        let (plan, _) = Plan::lower(&core);
        assert!(
            plan.pairs.iter().all(|p| !p.syntactic_disjoint),
            "{:?}",
            plan.pairs
        );
    }

    #[test]
    fn try_on_the_strict_spine_stays_syntactically_disjoint() {
        let core = elaborate(
            "machine Spine {
                 tapes { o: Option<U8>, }
                 rule a { o: p => p, } where { requires p? > 0; }
                 rule b { o: q => q, } where { requires q == Option::None; }
             }",
        );
        let (_, overlaps) = Plan::lower_overlaps_only(&core);
        assert_eq!(overlaps.proven_disjoint, 1, "{:?}", overlaps.unresolved);
        assert!(overlaps.unresolved.is_empty());
        let (plan, _) = Plan::lower(&core);
        assert!(
            plan.pairs.iter().any(|p| p.syntactic_disjoint),
            "{:?}",
            plan.pairs
        );
    }

    fn int_var(id: usize) -> E {
        E::Var(SmtVarId(id), SmtSort::Int(W::Int))
    }

    fn int_lit(n: &str) -> E {
        E::IntLit(n.to_owned(), W::Int)
    }

    fn partial(value: E, defined: E) -> E {
        E::Partial {
            value: value.into(),
            defined: defined.into(),
        }
    }

    fn query(guards: Vec<E>) -> Query {
        Query {
            inputs: (1..=3)
                .map(|id| (SmtVarId(id), SmtSort::Int(W::Int)))
                .collect(),
            guards,
            ..Query::default()
        }
    }

    #[test]
    fn only_strict_spine_definedness_is_an_unconditional_fact() {
        let in_bounds = E::Cmp(SmtCmpOp::Lt, int_lit("0").into(), int_var(2).into());
        let empty = int_var(2).equal(int_lit("0"));
        let flag = int_var(1).equal(int_lit("0"));
        let got = partial(int_var(3), in_bounds.clone()).equal(int_lit("99"));

        let hoisted = E::BoolBin(SmtBoolOp::Or, flag.clone().into(), got.clone().into());
        let other = conjoin(flag.clone(), empty.clone());
        let q = query(vec![hoisted, other.clone()]);
        assert!(q.unconditional_facts().is_empty());
        assert!(!q.contradictory());

        let spine = query(vec![got.clone(), other]);
        assert_eq!(spine.unconditional_facts(), vec![in_bounds.clone()]);
        assert!(spine.contradictory());

        let asserted_conjunct = query(vec![conjoin(flag.clone(), got.clone()), empty.clone()]);
        assert!(asserted_conjunct.contradictory());

        let negated = query(vec![E::Not(conjoin(flag.clone(), got.clone()).into()), empty.clone()]);
        assert!(negated.unconditional_facts().is_empty());
        assert!(!negated.contradictory());

        let branch = E::Ite(flag.into(), got.into(), E::BoolLit(true).into());
        let q = query(vec![branch, empty]);
        assert!(q.unconditional_facts().is_empty());
        assert!(!q.contradictory());
    }

    #[test]
    fn partial_definedness_is_checked_only_on_its_path() {
        let flag = int_var(1).equal(int_lit("0"));
        let in_bounds = E::Cmp(SmtCmpOp::Lt, int_lit("0").into(), int_var(2).into());
        let guard = E::BoolBin(
            SmtBoolOp::Or,
            flag.into(),
            partial(E::BoolLit(true), in_bounds).into(),
        );
        let script = query(vec![guard]).script();
        assert!(
            script.contains("(assert (=> (and true (not (= v1 0))) (< 0 v2)))"),
            "{script}"
        );
        assert!(!script.contains("(assert (< 0 v2))"), "{script}");

        let bounded = Query {
            updates: vec![(None, partial(int_var(3), int_var(2).equal(int_lit("1"))))],
            ..query(vec![])
        };
        assert!(bounded.bounds().is_empty(), "a `?` is not an arithmetic bound");
    }

    #[test]
    fn overlap_pairs_share_variant_keyed_state_payloads() {
        let core = elaborate(
            "machine P {
                 states { Start, Mid(U8), terminal Done }
                 tapes { x: U8 }
                 rule lo: Mid(k) -> Done { x: n => n } where { requires k == 0; }
                 rule hi: Mid(j) -> Done { x: n => n } where { requires j == 1; }
             }",
        );
        let m = core.machines.iter().find(|m| m.name == "P").expect("P");
        let mut c = Lower::pair(&core);
        let pre = c.tapes(m).expect("scalar tapes");
        for r in &m.rules {
            c.guards(m, r, &pre).expect("lowerable guards");
        }
        let keys: Vec<&str> = c
            .shared
            .iter()
            .flat_map(BTreeMap::keys)
            .map(String::as_str)
            .collect();
        assert_eq!(keys, vec!["state.Mid.0"]);
        assert!(c.query.contradictory(), "{:?}", c.query.guards);

        let (_, overlaps) = Plan::lower_overlaps_only(&core);
        assert!(overlaps.unresolved.is_empty(), "{:?}", overlaps.unresolved);
        assert_eq!(overlaps.proven_disjoint, 1);
    }

    #[test]
    fn overlap_pairs_keep_bitwise_refusal() {
        let core = elaborate("machine B { tapes { x: U8 } rule r { x: n => n } }");
        let pair = Lower::pair(&core);
        assert!(pair.shared.is_some());
        assert!(!pair.allow_bitwise);
    }

    #[test]
    fn generic_effect_laws_are_surfaced_as_unlowered_never_silently_dropped() {
        let core = elaborate(
            "pub effect Put<T> {
                 fn put(v: T) -> T;
                 law echo: forall v: T. put(v) == v;
             }",
        );
        let (plan, _) = Plan::lower(&core);
        let law = plan
            .laws
            .iter()
            .find(|l| l.name == "Put::echo")
            .expect("generic effect law must be surfaced instead of silently dropped");
        assert!(law.cases.is_none(), "open generic effect law must remain unlowered (Unknown)");
    }
}
