#![forbid(unsafe_code)]
//! Close typed expressions over SSA inputs before the borrowed type table expires.
//! Arithmetic follows the runtime tag of each operand. In particular, contextual
//! typing alone does not narrow a literal. Only runtime coercion sites do that.
//! The emitter below this boundary can see only closed expressions and queries.

use super::ast::{
    BinOp, DeclNamespace as Ns, Expr, FieldPat, LawBody, Param, Pat, RuleDecl, StateExpr, StatePat,
    TopItem, TypeExpr, UnOp, WhereClause,
};
use super::core_ir::{CoreMachine, CoreProgram, FnEffects, IntWidth, OverlapSummary};
use super::typed_ir::{Ty, TypedProgram};
use std::collections::BTreeMap;

mod emit;
use IntWidth as W;
use SmtExpr as E;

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
    Var(SmtVarId, IntWidth),
    IntLit(String, IntWidth),
    BoolLit(bool),
    Not(Box<SmtExpr>),
    BoolBin(SmtBoolOp, Box<SmtExpr>, Box<SmtExpr>),
    Cmp(SmtCmpOp, Box<SmtExpr>, Box<SmtExpr>),
    Arith(Mode, SmtArithOp, IntWidth, Box<SmtExpr>, Box<SmtExpr>),
    Apply(usize, Option<W>, Vec<SmtExpr>),
    Optional(SmtOption),
    Coerce(IntWidth, IntWidth, Box<SmtExpr>),
    Ite(Box<SmtExpr>, Box<SmtExpr>, Box<SmtExpr>),
    Let(SmtVarId, IntWidth, Box<SmtExpr>, Box<SmtExpr>),
}

fn scalar(ty: &TypeExpr) -> Result<Option<W>, ()> {
    use TypeExpr as T;
    match ty {
        T::Bool => Ok(None),
        T::Int | T::U8 | T::U16 | T::U32 | T::U64 | T::I64 | T::U256 => Ok(Some(W::from_type(ty))),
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
    fn width(&self) -> Option<W> {
        match self {
            Self::Var(_, w)
            | Self::IntLit(_, w)
            | Self::Arith(_, _, w, ..)
            | Self::Optional(SmtOption::None(w))
            | Self::Coerce(_, w, _) => Some(*w),
            Self::Optional(SmtOption::Some(e) | SmtOption::Payload(e)) => e.width(),
            Self::Apply(_, w, _) => *w,
            Self::BoolLit(_) | Self::Not(_) | Self::BoolBin(..) | Self::Cmp(..) => None,
            Self::Ite(_, t, _) | Self::Let(_, _, _, t) => t.width(),
        }
    }
    fn coerce(self, ty: &TypeExpr) -> Option<Self> {
        if let TypeExpr::Option(inner) = ty {
            return (scalar(inner).ok()?? == self.width()?).then_some(self);
        }
        let dst = scalar(ty).ok()?;
        if self.width() == dst {
            return Some(self);
        }
        let (src, dst) = (self.width()?, dst?);
        Some(Self::Coerce(src, dst, self.into()))
    }
    fn equal(self, rhs: Self) -> Self {
        Self::Cmp(SmtCmpOp::Eq, self.into(), rhs.into())
    }
    fn variable(id: SmtVarId, w: Option<W>) -> Self {
        w.map_or_else(
            || Self::Var(id, W::U8).equal(Self::IntLit("1".into(), W::U8)),
            |w| Self::Var(id, w),
        )
    }
    fn bind(self, id: SmtVarId, body: Self) -> Self {
        let width = self.width();
        let v = if width.is_some() {
            self
        } else {
            Self::Ite(
                self.into(),
                Self::IntLit("1".into(), W::U8).into(),
                Self::IntLit("0".into(), W::U8).into(),
            )
        };
        Self::Let(id, width.unwrap_or(W::U8), v.into(), body.into())
    }
    fn binary(op: BinOp, mut a: Self, mut b: Self) -> Option<Self> {
        use BinOp as B;
        let (x, y) = (a.width(), b.width());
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
            B::BitAnd | B::BitOr | B::BitXor | B::Shl | B::Shr | B::Concat => return None,
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Query {
    functions: Vec<(String, Vec<Option<W>>, Option<W>)>,
    inputs: Vec<(SmtVarId, Option<W>)>,
    guards: Vec<E>,
    updates: Vec<(Option<E>, E)>,
    goal: Option<E>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Plan {
    pub digest: String,
    pub laws: Vec<Law>,
    pub pairs: Vec<Pair>,
    pub bounds: Vec<(String, Query)>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Law {
    pub name: String,
    pub cases: Option<Vec<(String, Query)>>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Pair {
    pub machine: String,
    pub a: String,
    pub b: String,
    pub query: Option<Query>,
    pub abstracted: bool,
}

#[derive(Clone, PartialEq, Eq)]
enum Binding {
    Opaque,
    Scalar(E),
    Tape(String),
    Snapshot(BTreeMap<String, E>),
}
type Scope = BTreeMap<String, Binding>;

impl Binding {
    fn expr(&self) -> Option<E> {
        match self {
            Self::Scalar(e) => Some(e.clone()),
            Self::Tape(_) | Self::Snapshot(_) | Self::Opaque => None,
        }
    }
}

struct Observations<'a> {
    effects: &'a BTreeMap<String, FnEffects>,
}

struct Lower<'a> {
    typed: &'a TypedProgram<'a>,
    query: Query,
    next: usize,
    fuel: usize,
    projected_pattern: bool,
    observations: Option<Observations<'a>>,
}

impl<'a> Lower<'a> {
    fn new(typed: &'a TypedProgram<'a>) -> Self {
        Self {
            typed,
            query: Query::default(),
            next: 0,
            fuel: 4096,
            observations: None,
            projected_pattern: false,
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
            .map(|p| Some((p.name.clone(), Binding::Scalar(self.input(&p.ty)?))))
            .collect()
    }

    fn application(&mut self, name: String, args: Vec<E>, width: Option<W>) -> Option<E> {
        self.observations.as_ref()?;
        let sig = (name, args.iter().map(E::width).collect(), width);
        let functions = &mut self.query.functions;
        let id = functions.iter().position(|f| *f == sig).unwrap_or_else(|| {
            functions.push(sig);
            functions.len() - 1
        });
        Some(E::Apply(id, width, args))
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
        f: &super::ast::FnDecl,
        result: &Ty,
        args: &[Expr],
        env: &Scope,
        depth: usize,
    ) -> Option<E> {
        if f.decreases.is_some() || f.requires.is_some() {
            return None;
        }
        let instantiated = result.surface();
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
                if raw.width() != scalar(ret).ok()? {
                    return None;
                }
                raw
            } else {
                raw.coerce(&p.ty)?
            };
            let id = self.fresh();
            scope.insert(
                p.name.clone(),
                Binding::Scalar(E::variable(id, val.width())),
            );
            bindings.push((id, val));
        }
        let raw = self.lower_to_smt_ir(&f.body, &scope, depth)?;
        if generic && raw.width() != scalar(ret).ok()? {
            return None;
        }
        let mut body = raw.coerce(ret)?;
        for (id, val) in bindings.into_iter().rev() {
            body = val.bind(id, body);
        }
        Some(body)
    }

    fn width_op(
        &mut self,
        ns: &str,
        op: &str,
        args: &[Expr],
        env: &Scope,
        depth: usize,
    ) -> Option<E> {
        let [a, b] = args else { return None };
        let (mode, op) = match op {
            "checked_div" => (Mode::Optional, SmtArithOp::Div),
            "checked_rem" => (Mode::Optional, SmtArithOp::Rem),
            "trunc_div" => (Mode::Checked, SmtArithOp::TruncDiv),
            "trunc_rem" => (Mode::Checked, SmtArithOp::TruncRem),
            "wrapping_add" => (Mode::Wrapping, SmtArithOp::Add),
            "wrapping_sub" => (Mode::Wrapping, SmtArithOp::Sub),
            "wrapping_mul" => (Mode::Wrapping, SmtArithOp::Mul),
            _ => return None,
        };
        let w = if ns == "Int" {
            W::Int
        } else {
            W::from_namespace(ns)?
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

        let ty = self.typed.types().expr(expr)?;
        let numeric_option = matches!(ty, Ty::Option(inner) if matches!(**inner, Ty::Int(_)));
        if !numeric_option && self.observations.is_none() && !matches!(ty, Ty::Int(_) | Ty::Bool) {
            return None;
        }
        let depth = depth + 1;
        let result = match expr {
            Expr::Str(s, _) => return self.application(format!("str:{s}"), vec![], Some(W::Int)),
            Expr::BigInt(n, _) => E::IntLit(
                n.clone(),
                if let Ty::Int(w) = ty { *w } else { return None },
            ),
            Expr::Int(n, _) => E::IntLit(
                n.to_string(),
                if let Ty::Int(w) = ty { *w } else { return None },
            ),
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
                if let Some(v) = env.get(n) {
                    if let Binding::Tape(t) = v {
                        return self.application(format!("tape:{t}"), vec![], Some(W::Int));
                    }
                    v.expr()?
                } else {
                    let decl = self.typed.names.lookup(Ns::Constant, n)?;
                    let TopItem::Const { ty, value, .. } = self.typed.program.items.get(decl.id)?
                    else {
                        return None;
                    };
                    self.lower_to_smt_ir(value, &Scope::new(), depth)?
                        .coerce(ty)?
                }
            }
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
                let Binding::Snapshot(tapes) = env.get(name)? else {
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
                        if a.width() == Some(W::U256) {
                            return None;
                        }
                        E::binary(BinOp::Sub, E::IntLit("0".into(), W::Int), a)?
                    }
                }
            }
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
                if t.width() != e.width() {
                    return None;
                }
                E::Ite(c.into(), t.into(), e.into())
            }
            Expr::IsPat { expr, pat, .. } => {
                if !matches!(pat, Pat::Some(..) | Pat::None(_)) {
                    return None;
                }
                let value = self.lower_to_smt_ir(expr, env, depth)?;
                let id = self.fresh();
                let var = Binding::Scalar(E::variable(id, value.width()));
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
                let var = Binding::Scalar(E::variable(id, value.width()));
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
                        if other.width() != branch.width() {
                            return None;
                        }
                        let test = tests
                            .into_iter()
                            .reduce(|a, b| E::BoolBin(SmtBoolOp::And, a.into(), b.into()))
                            .unwrap_or(E::BoolLit(true));
                        E::Ite(test.into(), branch.into(), other.into())
                    } else {
                        let exhaustive_option = matches!(arms.as_slice(),
                            [(Pat::Some(x, _), _), (Pat::None(_), _)] |
                            [(Pat::None(_), _), (Pat::Some(x, _), _)]
                            if matches!(**x, Pat::Var(..) | Pat::Wild(_)));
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
                self.typed.types().pat(pat)?;
                if let Pat::Var(n, _) = pat {
                    scope.insert(n.clone(), Binding::Scalar(E::variable(id, val.width())));
                } else if !matches!(pat, Pat::Wild(_)) {
                    return None;
                }
                val.bind(id, self.lower_to_smt_ir(body, &scope, depth)?)
            }
            Expr::Call { callee, args, .. } => {
                if callee == super::resolve::SPAN_OF
                    || self.typed.decls.generated.contains_key(callee)
                {
                    return None;
                }
                let decl = self.typed.names.lookup(Ns::Value, callee)?;
                let TopItem::Fn(f) = self.typed.program.items.get(decl.id)? else {
                    return None;
                };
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
                    let width = scalar(&ty.surface()).ok()?;
                    let mut inputs = vec![];
                    let mut instantiated = false;
                    for (p, arg) in f.params.iter().zip(args) {
                        let input = self.lower_to_smt_ir(arg, env, depth)?;
                        if p.ty == f.ret_ty {
                            if input.width() != width {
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
            Expr::QualCall { ns, op, args, .. } => {
                let args = args.as_deref()?;
                if matches!(
                    (ns.as_str(), op.as_str()),
                    ("Str" | "List" | "Bytes", "len")
                        | (
                            "Str",
                            "slice" | "concat" | "starts_with" | "ends_with" | "byte_at"
                        )
                        | ("Map" | "Set", "contains")
                        | ("Bytes", "get" | "get_or")
                ) {
                    return self.observe(
                        format!("std:{ns}::{op}"),
                        args,
                        &ty.surface(),
                        env,
                        depth,
                    );
                }
                if let Some((src, dst)) = W::conversion(ns, op)
                    && let [a] = args
                {
                    return self
                        .lower_to_smt_ir(a, env, depth)?
                        .coerce(&src)?
                        .coerce(&dst);
                }
                self.width_op(ns, op, args, env, depth)?
            }
            Expr::Unit(..)
            | Expr::Tuple(..)
            | Expr::Forall { .. }
            | Expr::Exists { .. }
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
            | Expr::TemporalMatch { .. }
            | Expr::Discard(..)
            | Expr::Lambda { .. }
            | Expr::HandleEffect { .. } => return None,
        };
        (result.width().is_some() != matches!(ty, Ty::Bool)).then_some(result)
    }

    fn tapes(&mut self, m: &CoreMachine) -> Option<Scope> {
        let mut env = Scope::new();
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
        self.typed.types().pat(p)?;
        match p {
            Pat::Var(n, _) | Pat::At(n, ..) => {
                if let Some(prev) = bindings.get(n) {
                    if prev.expr()?.width() != v.expr()?.width() {
                        return None;
                    }
                    self.query.guards.push(prev.expr()?.equal(v.expr()?));
                } else {
                    bindings.insert(n.clone(), v.clone());
                }
                if let Pat::At(_, inner, _) = p {
                    self.pattern(inner, v, bindings)?;
                }
            }
            Pat::BigInt(n, _) => self
                .query
                .guards
                .push(v.expr()?.equal(E::IntLit(n.clone(), W::Int))),
            Pat::Int(n, _) => self
                .query
                .guards
                .push(v.expr()?.equal(E::IntLit(n.to_string(), W::Int))),
            Pat::Bool(b, _) => self.query.guards.push(v.expr()?.equal(E::BoolLit(*b))),
            Pat::Wild(_) => {}
            Pat::Some(_, _) | Pat::None(_) => {
                let value = v.expr()?;
                let absent = value
                    .clone()
                    .equal(E::Optional(SmtOption::None(value.width()?)));
                if let Pat::Some(inner, _) = p {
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
            | Pat::ListEmpty(..)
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
                for (pat, ty) in ps.iter().zip(types) {
                    let v = Binding::Scalar(self.input(ty)?);
                    self.pattern(pat, &v, &mut scope)?;
                }
            }
            StatePat::Struct(name, fields) => {
                for field in fields {
                    let key = match field {
                        FieldPat::Named(n, _) | FieldPat::Shorthand(n) => n,
                        FieldPat::Rest => continue,
                    };
                    let f = m.state_fields(name).iter().find(|f| f.name == *key)?;
                    let v = Binding::Scalar(self.input(&f.ty)?);
                    if let FieldPat::Named(_, pat) = field {
                        self.pattern(pat, &v, &mut scope)?;
                    } else if scope.insert(key.clone(), v).is_some() {
                        return None;
                    }
                }
            }
        }
        Some(scope)
    }

    fn guards(&mut self, m: &CoreMachine, r: &RuleDecl, pre: &Scope) -> Option<Scope> {
        let mut scope = pre.clone();
        let mut pats = Scope::new();
        for diff in &r.diffs {
            let tape = pre.get(&diff.tape)?;
            if matches!(tape, Binding::Tape(_)) && !matches!(diff.pat, Pat::Var(..) | Pat::Wild(_))
            {
                self.projected_pattern = true;
                super::compose::collect_pat_binders(
                    &diff.pat,
                    None,
                    &self.typed.decls,
                    &mut |name, _, _, _| {
                        if let Some(name) = name {
                            pats.insert(name.into(), Binding::Opaque);
                        }
                    },
                );
            } else {
                self.pattern(&diff.pat, tape, &mut pats)?;
            }
        }
        scope.extend(pats);
        if let Some(st) = &r.state_trans {
            scope.extend(self.state(m, &st.from)?);
        }
        for (name, ty) in r.input.iter().chain(&r.extra_inputs) {
            scope.insert(name.clone(), Binding::Scalar(self.input(ty)?));
        }
        for c in &r.where_clauses {
            match c {
                WhereClause::Requires(e, _) => {
                    let g = self.lower_to_smt_ir(e, &scope, 0)?;
                    self.query.guards.push(g);
                }
                WhereClause::Let(p, e, _) => {
                    let value = self.lower_to_smt_ir(e, &scope, 0)?;
                    let mut bindings = Scope::new();
                    if scalar(&self.typed.types().surface(e)?).is_err() {
                        if matches!(self.typed.types().expr(e)?, Ty::Option(_)) {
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
                    self.query.inputs.push((id, value.width()));
                    let var = E::variable(id, value.width());
                    self.query.guards.push(var.clone().equal(value.clone()));
                    let bound = if self.observations.is_some() && matches!(value, E::Var(..)) {
                        value
                    } else {
                        var
                    };
                    self.pattern(p, &Binding::Scalar(bound), &mut bindings)?;
                    scope.extend(bindings);
                }
                WhereClause::Emit(..) => return None,
            }
        }
        Some(scope)
    }

    fn payload(&mut self, m: &CoreMachine, st: &StateExpr, env: &Scope) -> Option<()> {
        let mut add = |e: &Expr, ty: &TypeExpr| {
            let val = self.lower_to_smt_ir(e, env, 0)?.coerce(ty)?;
            self.query.updates.push((None, val));
            Some(())
        };
        match st {
            StateExpr::Unit(_) => {}
            StateExpr::Tuple(n, es) => {
                let ts = m.state_tuple(n);
                if es.len() != ts.len() {
                    return None;
                }
                for (e, t) in es.iter().zip(ts) {
                    add(e, t)?;
                }
            }
            StateExpr::Struct(n, fs) => {
                for (k, e) in fs {
                    add(e, &m.state_fields(n).iter().find(|f| f.name == *k)?.ty)?;
                }
            }
            StateExpr::If { .. } | StateExpr::Match { .. } => return None,
        }
        Some(())
    }

    fn transition(
        &mut self,
        m: &CoreMachine,
        r: &RuleDecl,
        pre: &Scope,
    ) -> Option<BTreeMap<String, E>> {
        let env = self.guards(m, r, pre)?;
        if let Some(st) = &r.state_trans {
            self.payload(m, &st.to, &env)?;
        }
        if let Some(ret) = &r.ret_expr {
            let v = self.lower_to_smt_ir(ret, &env, 0)?;
            self.query.updates.push((None, v));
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
        typed: &'a TypedProgram<'a>,
        machines: &[CoreMachine],
        law: &LawBody,
    ) -> Option<Vec<(String, Query)>> {
        let mut ctx = Self::new(typed);
        let (params, body) = match law {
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
                        let r = typed.decls.rules.get(&(machine, &r.name))?;
                        let mut c = Self::new(typed);
                        let pre = c.tapes(m)?;
                        let post = c.transition(m, r, &pre)?;
                        let pre = pre
                            .into_iter()
                            .map(|(n, v)| Some((n, v.expr()?)))
                            .collect::<Option<_>>()?;
                        let scope = Scope::from([
                            (s1.clone(), Binding::Snapshot(pre)),
                            (s2.clone(), Binding::Snapshot(post)),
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
    fn contradictory(&self) -> bool {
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

impl Plan {
    pub fn lower(typed: &TypedProgram<'_>, core: &CoreProgram) -> (Self, OverlapSummary) {
        let machines = &core.machines;
        let mut overlaps = OverlapSummary::default();
        let mut plan = Self {
            digest: core.semantic_digest.clone(),
            ..Self::default()
        };
        for law in &core.laws {
            let cases = typed.names.lookup(Ns::Law, &law.name).and_then(|decl| {
                let TopItem::Law(source) = typed.program.items.get(decl.id)? else {
                    return None;
                };
                Lower::law(typed, machines, &source.body)
            });
            plan.laws.push(Law {
                name: law.name.clone(),
                cases,
            });
        }
        for f in typed.decls.functions.values() {
            if f.is_partial || f.params.is_empty() || scalar(&f.ret_ty).is_err() {
                continue;
            }
            let mut c = Lower::new(typed);
            let Some(env) = c.params(&f.params) else {
                continue;
            };
            if let Some(req) = &f.requires {
                let Some(g) = c.lower_to_smt_ir(req, &env, 0) else {
                    continue;
                };
                c.query.guards.push(g);
            }
            if let Some(e) = c.lower_to_smt_ir(&f.body, &env, 0) {
                c.query.updates.push((None, e));
                plan.bounds.push((format!("fn {}", f.name), c.query));
            }
        }
        for m in machines {
            let source = |r: &RuleDecl| {
                typed
                    .decls
                    .rules
                    .get(&(m.name.as_str(), r.name.as_str()))
                    .copied()
            };
            for (i, r) in m.rules.iter().enumerate() {
                let mut c = Lower::new(typed);
                if let Some(r) = source(r)
                    && let Some(pre) = c.tapes(m)
                    && c.transition(m, r, &pre).is_some()
                {
                    plan.bounds
                        .push((format!("{}::{}", m.name, r.name), c.query));
                }
                if r.input.is_some() || r.has_input_parens {
                    continue;
                }
                for s in &m.rules[i + 1..] {
                    if s.input.is_some() || s.has_input_parens {
                        continue;
                    }
                    if super::check::rules_provably_disjoint(r, s) {
                        overlaps.proven_disjoint += 1;
                        continue;
                    }
                    let mut c = Lower::new(typed);
                    c.observations = Some(Observations {
                        effects: &core.fn_effects,
                    });
                    let result = (|| {
                        let pre = c.tapes(m)?;
                        c.guards(m, source(r)?, &pre)?;
                        c.guards(m, source(s)?, &pre)?;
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
