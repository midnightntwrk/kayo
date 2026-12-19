#![forbid(unsafe_code)]
//! Close typed expressions over SSA inputs before the borrowed type table expires.
//! Arithmetic follows the runtime tag of each operand. In particular, contextual
//! typing alone does not narrow a literal. Only runtime coercion sites do that.
//! The emitter below this boundary can see only closed expressions and queries.

use super::core_ir::CoreTy as Ty;
use super::core_ir::{
    BinOp, Expr, FieldPat, LawBody, Param, Pat, RuleDecl, StatePat, TypeExpr, UnOp, WhereClause,
};
use super::core_ir::{CoreMachine, CoreProgram, FloatWidth, FnEffects, IntWidth, OverlapSummary};
use std::collections::BTreeMap;

mod emit;
#[doc(hidden)]
pub mod properties;
use super::core_ir::BuiltinOp as B;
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
        | T::Named(..) => Err(()),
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
            Self::Optional(SmtOption::Some(e) | SmtOption::Payload(e)) => e.sort(),
            Self::Outcome(_) => SmtSort::Int(W::Int),
            Self::Exists(..)
            | Self::BoolLit(_)
            | Self::Not(_)
            | Self::BoolBin(..)
            | Self::Cmp(..) => SmtSort::Bool,
            Self::Ite(_, t, _) | Self::Let(_, _, _, t) => t.sort(),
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

struct Lower<'a> {
    core: &'a CoreProgram,
    query: Query,
    next: usize,
    fuel: usize,
    shared: Option<BTreeMap<String, E>>,
    projected_pattern: bool,
    ignore_emit: bool,
    observations: Option<Observations<'a>>,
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
            projected_pattern: false,
            ignore_emit: false,
        }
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
        let width = scalar(ret).ok()?;
        self.application(name, inputs, width)
    }

    fn inline(
        &mut self,
        f: &super::core_ir::FnDecl,
        result: &Ty,
        args: &[Expr],
        env: &Scope,
        depth: usize,
    ) -> Option<E> {
        if f.decreases.is_some() || f.requires.is_some() {
            return None;
        }
        let instantiated = result.repr()?;
        let generic =
            matches!(&f.ret_ty,TypeExpr::Named(n,ts) if ts.is_empty() && f.type_params.contains(n));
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
        let raw = self.lower_to_smt_ir(&f.body, &scope, depth)?;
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
        let [a, b] = args else { return None };
        let w = op.width()?;
        let (mode, op) = match op {
            B::IntCheckedDiv(_) => (Mode::Optional, SmtArithOp::Div),
            B::IntCheckedRem(_) => (Mode::Optional, SmtArithOp::Rem),
            B::IntTruncDiv(_) => (Mode::Checked, SmtArithOp::TruncDiv),
            B::IntTruncRem(_) => (Mode::Checked, SmtArithOp::TruncRem),
            B::IntWrappingAdd(_) => (Mode::Wrapping, SmtArithOp::Add),
            B::IntWrappingSub(_) => (Mode::Wrapping, SmtArithOp::Sub),
            B::IntWrappingMul(_) => (Mode::Wrapping, SmtArithOp::Mul),
            _ => return None,
        };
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
            Expr::None(_) => {
                let Ty::Option(inner) = ty else { return None };
                let Ty::Int(w) = **inner else { return None };
                E::Optional(SmtOption::None(w))
            }
            Expr::Bool(v, _) => E::BoolLit(*v),
            Expr::Var(n, _) => {
                let v = env.get(&n.id)?;
                if let Binding::Tape(t) = v {
                    return self.application(format!("tape:{t}"), vec![], SmtSort::Int(W::Int));
                }
                v.expr()?
            }
            Expr::Const(n, _) => {
                let super::core_ir::CoreConst { ty, value, .. } =
                    self.core.consts.iter().find(|c| c.name == *n)?;
                self.lower_to_smt_ir(value, &Scope::new(), depth)?
                    .coerce(ty)?
            }
            Expr::Coerce { src, value, .. } => self
                .lower_to_smt_ir(value, env, depth)?
                .coerce(&src.repr())?
                .coerce(&ty.repr()?)?,
            Expr::Field { base, field, .. } => {
                let Expr::Field {
                    base, field: mid, ..
                } = base.as_ref()
                else {
                    return None;
                };
                let Expr::Var(name, _) = base.as_ref() else {
                    return None;
                };
                let Binding::Snapshot(tapes) = env.get(&name.id)? else {
                    return None;
                };
                if mid != "tapes" {
                    return None;
                }
                tapes.get(field)?.clone()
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
                op: BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor,
                ..
            } if self.shared.is_none() => return None,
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
            Expr::Call { callee, args, .. } => {
                let f = self.core.fns.iter().find(|f| &f.name == callee)?;
                if f.params.len() != args.len() || f.is_partial {
                    return None;
                }
                if let Some(body) = self.inline(f, ty, args, env, depth) {
                    return Some(body);
                }
                if self.observations.as_ref()?.effects.get(callee)?.uses_hooks {
                    return None;
                }
                if !f.type_params.is_empty() {
                    let TypeExpr::Named(param, ts) = &f.ret_ty else {
                        return None;
                    };
                    if !ts.is_empty() || !f.type_params.contains(param) {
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
            Expr::QualCall {
                ns,
                op,
                builtin,
                args,
                ..
            } => {
                let code = (*builtin)?;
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
                ) {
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
            Expr::Unconstrained(_)
            | Expr::Unit(..)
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
    fn pattern(&mut self, p: &Pat, v: &Binding, bindings: &mut Scope) -> Option<()> {
        match p {
            Pat::EqVar(n) => {
                let prev = bindings.get(&n.id)?;
                if prev.expr()?.sort() != v.expr()?.sort() {
                    return None;
                }
                self.query.guards.push(prev.expr()?.equal(v.expr()?));
            }
            Pat::Bind(n) | Pat::At(n, ..) => {
                bindings.insert(n.id, v.clone());
                if let Pat::At(_, inner) = p {
                    self.pattern(inner, v, bindings)?;
                }
            }
            Pat::BigInt(n) => self
                .query
                .guards
                .push(v.expr()?.equal(E::IntLit(n.clone(), W::Int))),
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

    fn state(&mut self, m: &CoreMachine, p: &StatePat) -> Option<Scope> {
        let mut scope = Scope::new();
        match p {
            StatePat::Unit(_) => {}
            StatePat::Tuple(name, ps) => {
                let types = m.state_tuple(name);
                if ps.len() != types.len() {
                    return None;
                }
                for (i, (pat, ty)) in ps.iter().zip(types).enumerate() {
                    let v = Binding::Scalar(self.shared_input(format!("state.{i}"), ty)?);
                    self.pattern(pat, &v, &mut scope)?;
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
                    let v = Binding::Scalar(self.shared_input(format!("state.{key}"), &f.ty)?);
                    if let FieldPat::Named(_, pat) = field {
                        self.pattern(pat, &v, &mut scope)?;
                    } else if let FieldPat::Shorthand(n) = field
                        && scope.insert(n.id, v).is_some()
                    {
                        return None;
                    }
                }
            }
        }
        Some(scope)
    }

    fn head(&mut self, m: &CoreMachine, r: &RuleDecl, pre: &Tapes) -> Option<Scope> {
        let mut scope = Scope::new();
        for (name, tape) in pre {
            scope.insert(*r.inputs.get(name)?, tape.clone());
        }
        let mut pats = Scope::new();
        for diff in &r.diffs {
            let tape = pre.get(&diff.tape)?;
            if matches!(tape, Binding::Tape(_)) && !matches!(diff.pat, Pat::Bind(..) | Pat::Wild) {
                self.projected_pattern = true;
            } else {
                self.pattern(&diff.pat, tape, &mut pats)?;
            }
        }
        scope.extend(pats);
        if let Some(st) = &r.state_trans {
            scope.extend(self.state(m, &st.from)?);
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
                WhereClause::Emit(..) => {
                    if !self.ignore_emit {
                        return None;
                    }
                }
            }
        }
        Some(scope)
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
        law: &super::core_ir::CoreLaw,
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

impl Query {
    #[doc(hidden)]
    #[must_use]
    pub fn contradictory(&self) -> bool {
        use SmtCmpOp::{Eq, Ge, Gt, Le, Lt, Ne};
        self.guards.iter().enumerate().any(|(i, a)| {
            let E::Cmp(op, lhs, rhs) = a else {
                return false;
            };
            let complement = match op {
                Eq => Ne,
                Ne => Eq,
                Lt => Ge,
                Ge => Lt,
                Gt => Le,
                Le => Gt,
            };
            self.guards[i+1..].iter().any(|b|
                matches!(b, E::Cmp(other, x, y) if *other == complement && lhs == x && rhs == y)
            )
        })
    }
}

fn has_checked_arithmetic(e: &Expr) -> bool {
    if matches!(
        e,
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem,
            ..
        } | Expr::Unary { op: UnOp::Neg, .. }
            | Expr::QualCall {
                builtin: Some(B::IntTruncDiv(_) | B::IntTruncRem(_)),
                ..
            }
    ) && matches!(e.ty(), Ty::Int(w) if *w != W::Int)
    {
        return true;
    }
    let mut found = false;
    super::core_ir::for_each_child(e, &mut |child| found |= has_checked_arithmetic(child));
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
                    if super::core_ir::rules_provably_disjoint(r, s) {
                        overlaps.proven_disjoint += 1;
                        continue;
                    }
                    let mut c = Lower::new(core);
                    c.observations = Some(Observations {
                        effects: &core.fn_effects,
                    });
                    let result = (|| {
                        let pre = c.tapes(m)?;
                        c.guards(m, r, &pre)?;
                        c.guards(m, s, &pre)?;
                        Some(())
                    })();
                    if result.is_some() && c.query.contradictory() {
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
                if let Some(pre) = c.tapes(m)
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
                    if super::core_ir::rules_provably_disjoint(r, s) {
                        overlaps.proven_disjoint += 1;
                        continue;
                    }
                    let mut c = Lower::new(core);
                    c.observations = Some(Observations {
                        effects: &core.fn_effects,
                    });
                    let result = (|| {
                        let pre = c.tapes(m)?;
                        c.guards(m, r, &pre)?;
                        c.guards(m, s, &pre)?;
                        Some(())
                    })();
                    if result.is_some() && c.query.contradictory() {
                        overlaps.proven_disjoint += 1;
                        continue;
                    }
                    overlaps
                        .unresolved
                        .push(format!("{}: {} <-> {}", m.name, r.name, s.name));
                    let abstracted = !c.query.functions.is_empty();
                    plan.pairs.push(Pair {
                        machine: m.name.clone(),
                        a: r.name.clone(),
                        b: s.name.clone(),
                        query: result.filter(|()| !c.projected_pattern).map(|()| c.query),
                        abstracted,
                    });
                }
            }
        }
        (plan, overlaps)
    }
}

/// Lowers a depth-2 consecutive machine rule window `(rule_a -> rule_b)` using sound scalar-tape
/// frame projection, ignoring `WhereClause::Emit`, and negating lowerable higher-priority
/// same-state rules.
///
/// Returns `Some((query, abstracted))` where `query.premises_only_script()` is `Unsat` ONLY if
/// `rule_b` is provably unreachable immediately after `rule_a` (100% sound over-approximation for
/// `Unsat`; `Sat` models when `abstracted == true` MUST NOT be treated as verified witnesses).
#[doc(hidden)]
#[must_use]
#[expect(clippy::too_many_lines, reason = "lowers priority shadowing, rule_a transition, scalar frame, and rule_b enabledness")]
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
    let r_b = m.rules.iter().find(|r| r.name == second_rule)?;

    let mut c = Lower::new(core);
    c.ignore_emit = true;
    c.observations = Some(Observations {
        effects: &core.fn_effects,
    });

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

    // Priority shadowing: negate earlier autonomous rules in the same machine/state whose guards
    // lower cleanly without projection or UF (omitting non-lowerable earlier rules is a sound
    // over-approximation for `Unsat`).
    let a_from = r_a.state_trans.as_ref().map(|st| match &st.from {
        StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s.as_str(),
    });
    for earlier in &m.rules[..idx_a] {
        if earlier.input.is_some() || earlier.has_input_parens {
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
        let saved_obs = c.observations.take();
        let lowered_earlier = c.guards(m, earlier, &pre).is_some()
            && !c.projected_pattern
            && c.query.functions.len() == saved_funcs_len;
        c.observations = saved_obs;
        c.projected_pattern = saved_proj;
        let added: Vec<E> = c.query.guards.drain(saved_guards_len..).collect();
        if lowered_earlier && !added.is_empty() {
            let mut conj = added[0].clone();
            for g in added.into_iter().skip(1) {
                conj = E::BoolBin(SmtBoolOp::And, Box::new(conj), Box::new(g));
            }
            c.query.guards.push(E::Not(Box::new(conj)));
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
                if let Some(val) = c.lower_to_smt_ir(e, &scope_a, 0) {
                    let mut bindings = Scope::new();
                    let id = c.fresh();
                    c.query.inputs.push((id, val.sort()));
                    let var = E::variable(id, val.sort());
                    c.query.guards.push(var.clone().equal(val));
                    if c.pattern(p, &Binding::Scalar(var), &mut bindings).is_some() {
                        scope_a.extend(bindings);
                    } else {
                        dropped_guard = true;
                    }
                } else {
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
        } else {
            post.insert(t.name.clone(), Binding::Tape(t.name.clone()));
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
                if let Some(val) = c.lower_to_smt_ir(e, &scope_b, 0) {
                    let mut bindings = Scope::new();
                    let id = c.fresh();
                    c.query.inputs.push((id, val.sort()));
                    let var = E::variable(id, val.sort());
                    c.query.guards.push(var.clone().equal(val));
                    if c.pattern(p, &Binding::Scalar(var), &mut bindings).is_some() {
                        scope_b.extend(bindings);
                    } else {
                        dropped_guard = true;
                    }
                } else {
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
