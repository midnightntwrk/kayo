#![forbid(unsafe_code)]
#![expect(
    clippy::many_single_char_names,
    reason = "type variables and syntax rules use conventional notation"
)]
//! Bidirectional checking over the resolved surface program.
use super::ast::{
    BinOp, BitField, ElseArm, ElseItem, Expr, FieldDecl, FieldPat, GenericParam, HookBind, LawBody, LawDecl,
    MachineItem, Param, Pat, Program, QueryClause, RelationDecl, RuleDecl, StateExpr, StatePat, TopItem, TypeExpr, UnOp, VariantKind,
    WhereClause,
};
use super::core_ir::IntWidth as W;
use super::resolve::{self, ConstNatOutOfRange, Declarations, NatBounds};
use super::typed_ir::{
    MachineReprs, NatSolution, NatTerm, NodeId, StateSet, Ty, TypeTable, TypedProgram, expr_id,
    instance_name, machine_repr, param_arg, pat_id, pool_repr_name,
};
use super::{LangError, Span};
use super::ast::ConstNatExpr;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

type Checked<T> = Result<T, LangError>;
type Scope = BTreeMap<String, Ty>;
/// The states that conditions leave to the machine variables they test.
type Facts = BTreeMap<String, StateSet>;
/// The key that a [`Scope`] of dead code has. No source name spells it.
const DEAD: &str = "";

/// The parent states that a rule, or the `else` arm of one of its clauses, can enter, with the
/// types that it leaves on the tapes.
struct Edge {
    targets: BTreeSet<String>,
    tapes: Scope,
}

/// `true` when a value of type `t` may hold a machine value or a trace.
fn holds_machine(t: &Ty) -> bool {
    match t {
        Ty::Machine(..) | Ty::Trace(..) => true,
        Ty::List(x) | Ty::Option(x) | Ty::Map(_, x) => holds_machine(x),
        Ty::Result(a, b) | Ty::Update(a, b) => holds_machine(a) || holds_machine(b),
        Ty::Tuple(ts) => ts.iter().any(holds_machine),
        _ => false,
    }
}

/// `t` with the state sets of `outer` in its covariant positions, and every state where `outer` has
/// no such position.
fn bounded(t: Ty, outer: Option<&Ty>) -> Ty {
    let one = |x: Box<Ty>, o: Option<&Ty>| Box::new(bounded(*x, o));
    match (t, outer) {
        (Ty::Machine(n, args, _), Some(Ty::Machine(_, _, s))) => Ty::Machine(n, args, s.clone()),
        (t @ Ty::Machine(..), Some(Ty::Update(value, _))) => bounded(t, Some(value)),
        (Ty::Machine(n, args, _), _) => Ty::Machine(n, args, StateSet::Any),
        (Ty::Trace(n, args, _), Some(Ty::Trace(_, _, s))) => Ty::Trace(n, args, s.clone()),
        (Ty::Trace(n, args, _), _) => Ty::Trace(n, args, StateSet::Any),
        (Ty::List(x), o) => {
            let o = if let Some(Ty::List(o)) = o { Some(&**o) } else { None };
            Ty::List(one(x, o))
        }
        (Ty::Option(x), o) => {
            let o = if let Some(Ty::Option(o)) = o { Some(&**o) } else { None };
            Ty::Option(one(x, o))
        }
        (Ty::Map(k, v), o) => {
            let o = if let Some(Ty::Map(_, o)) = o { Some(&**o) } else { None };
            Ty::Map(k, one(v, o))
        }
        (Ty::Result(a, b), o) => {
            let (oa, ob) = if let Some(Ty::Result(oa, ob)) = o {
                (Some(&**oa), Some(&**ob))
            } else {
                (None, None)
            };
            Ty::Result(one(a, oa), one(b, ob))
        }
        (Ty::Tuple(ts), o) => {
            let outer: Vec<Option<&Ty>> = match o {
                Some(Ty::Tuple(os)) if os.len() == ts.len() => os.iter().map(Some).collect(),
                Some(Ty::Update(a, b)) if ts.len() == 2 => vec![Some(a), Some(b)],
                _ => vec![None; ts.len()],
            };
            Ty::Tuple(ts.into_iter().zip(outer).map(|(t, o)| bounded(t, o)).collect())
        }
        (Ty::Fn(ps, r), _) => Ty::Fn(ps, one(r, None)),
        (Ty::Update(a, b), _) => Ty::Update(one(a, None), one(b, None)),
        (t, _) => t,
    }
}

/// `true` when every value of `e` is `Option::None`.
fn is_none(e: &Expr) -> bool {
    match e {
        Expr::None(_) => true,
        Expr::Let { body, .. } => is_none(body),
        Expr::Assert { rest: Some(rest), .. } => is_none(rest),
        Expr::If { then_br, else_br, .. } => is_none(then_br) && is_none(else_br),
        Expr::Match { arms, .. } => arms.iter().all(|(_, e)| is_none(e)),
        _ => false,
    }
}

/// `t` with every state in its covariant positions.
fn widened(t: Ty) -> Ty {
    bounded(t, None)
}

/// The part of `t` at each variable of `pattern`.
fn holes(pattern: &mut Ty, t: &mut Ty, out: &mut Vec<(usize, Ty)>) {
    if let Ty::Var(i) = pattern {
        out.push((*i, t.clone()));
        return;
    }
    let mut parts = Vec::new();
    t.children(&mut |c| parts.push(c.clone()));
    let mut parts = parts.into_iter();
    pattern.children(&mut |p| {
        if let Some(mut c) = parts.next() {
            holes(p, &mut c, out);
        }
    });
}

fn list(a: Ty) -> Ty {
    Ty::List(Box::new(a))
}
fn opt(a: Ty) -> Ty {
    Ty::Option(Box::new(a))
}
fn res(a: Ty, b: Ty) -> Ty {
    Ty::Result(Box::new(a), Box::new(b))
}
fn map(a: Ty, b: Ty) -> Ty {
    Ty::Map(Box::new(a), Box::new(b))
}
fn pool(a: Ty) -> Ty {
    Ty::Pool(Box::new(a))
}
fn set(a: Ty) -> Ty {
    Ty::Set(Box::new(a))
}
fn update(a: Ty, b: Ty) -> Ty {
    Ty::Update(Box::new(a), Box::new(b))
}
fn pair(a: Ty, b: Ty) -> Ty {
    Ty::Tuple(vec![a, b])
}
fn fun(args: Vec<Ty>, r: Ty) -> Ty {
    Ty::Fn(args, Box::new(r))
}
fn width(ns: &str) -> Option<W> {
    if ns == "Int" {
        Some(W::Int)
    } else {
        W::from_namespace(ns)
    }
}

#[expect(
    clippy::large_stack_frames,
    clippy::too_many_lines,
    reason = "declarative primitive signatures"
)]
pub(crate) fn signature(ns: &str, op: &str, arity: usize) -> Option<Ty> {
    use Ty::{Bool, Bytes, Int, Str};
    let a = || Ty::Var(0);
    let b = || Ty::Var(1);
    let c = || Ty::Var(2);
    let xs = || list(a());
    let m = || map(a(), b());
    let p = || pool(a());
    let n = Int(W::U64);
    let index = Int(W::U64);
    macro_rules! sig { (($($arg:expr),*) -> $out:expr) => {fun(vec![$($arg),*], $out)} }
    Some(match (ns, op) {
        ("List", "len") => sig!((xs()) -> index),
        ("List", "first" | "head" | "last") => sig!((xs()) -> opt(a())),
        ("List", "get") => sig!((xs(), n) -> opt(a())),
        ("List", "get_or") => sig!((xs(), n, a()) -> a()),
        ("List", "set") => sig!((xs(), n, a()) -> xs()),
        ("List", "concat") => sig!((xs(), xs()) -> xs()),
        ("List", "push") => sig!((xs(), a()) -> xs()),
        ("List", "reverse") => sig!((xs()) -> xs()),
        ("List", "take" | "drop") => sig!((xs(), n) -> xs()),
        ("List", "map") => sig!((xs(), sig!((a()) -> b())) -> list(b())),
        ("List", "filter") => sig!((xs(), sig!((a()) -> Bool)) -> xs()),
        ("List", "filter_map") => sig!((xs(), sig!((a()) -> opt(b()))) -> list(b())),
        ("List", "flat_map") => sig!((xs(), sig!((a()) -> list(b()))) -> list(b())),
        ("List", "fold") => sig!((xs(), b(), sig!((b(), a()) -> b())) -> b()),
        ("List", "all" | "any") => sig!((xs(), sig!((a()) -> Bool)) -> Bool),
        ("List", "find") => sig!((xs(), sig!((a()) -> Bool)) -> opt(a())),
        ("List", "sort_by") => sig!((xs(), sig!((a(), a()) -> Bool)) -> xs()),
        ("Option", "map") => sig!((opt(a()), sig!((a()) -> b())) -> opt(b())),
        ("Option", "and_then") => sig!((opt(a()), sig!((a()) -> opt(b()))) -> opt(b())),
        ("Result", "map") => sig!((res(a(), c()), sig!((a()) -> b())) -> res(b(), c())),
        ("Result", "and_then") => {
            sig!((res(a(), c()), sig!((a()) -> res(b(), c()))) -> res(b(), c()))
        }
        ("Map", "empty") => sig!(() -> m()),
        ("Map", "insert") => sig!((m(), a(), b()) -> m()),
        ("Map", "get") => sig!((m(), a()) -> opt(b())),
        ("Map", "get_or") => sig!((m(), a(), b()) -> b()),
        ("Map", "remove") => sig!((m(), a()) -> m()),
        ("Map", "contains") => sig!((m(), a()) -> Bool),
        ("Map", "entries") => sig!((m()) -> list(pair(a(), b()))),
        ("Map", "retain") => sig!((m(), sig!((a(), b()) -> Bool)) -> m()),
        ("Map", "map_step") => {
            sig!((m(), sig!((a(), b()) -> update(b(), c()))) -> pair(m(), list(pair(a(), c()))))
        }
        ("Map", "reduce_by_key") if arity == 4 => {
            sig!((xs(), sig!((a()) -> b()), c(), sig!((c(), a()) -> c())) -> map(b(), c()))
        }
        ("Map", "reduce_by_key") => {
            sig!((list(pair(a(), b())), c(), sig!((c(), b()) -> c())) -> map(a(), c()))
        }
        ("Set", "empty") => sig!(() -> set(a())),
        ("Set", "insert") => sig!((set(a()), a()) -> set(a())),
        ("Set", "contains") => sig!((set(a()), a()) -> Bool),
        ("Pool", "empty") => sig!(() -> p()),
        ("Pool", "len") => sig!((p()) -> index),
        ("Pool", "entries") => sig!((p()) -> list(pair(index, a()))),
        ("Pool", "spawn") => sig!((p(), a()) -> p()),
        ("Pool", "map_step") => {
            sig!((p(), sig!((index.clone(), a()) -> update(a(), b()))) -> pair(p(), list(pair(index, b()))))
        }
        ("Bytes", "empty") => sig!(() -> Bytes),
        ("Bytes", "from_u8") => sig!((Int(W::U8)) -> Bytes),
        ("Bytes", "zeros") => sig!((n) -> Bytes),
        ("Bytes", "from_list") => sig!((list(Int(W::U8))) -> Bytes),
        ("Bytes", "to_u256_be") => sig!((Bytes) -> Int(W::U256)),
        ("Bytes", "from_u256_be") => sig!((Int(W::U256)) -> Bytes),
        ("Str", "unescape_lit") => sig!((Str) -> Str),
        ("Str", "strip_prefix" | "strip_suffix") => sig!((Str, Str) -> opt(Str)),
        ("Str" | "Bytes", op) => {
            let s = if ns == "Bytes" { Bytes } else { Str };
            match (ns, op) {
                (_, "concat") => sig!((s.clone(), s.clone()) -> s),
                ("Str", "starts_with" | "ends_with") => sig!((s.clone(), s) -> Bool),
                (_, "slice") => sig!((s.clone(), n.clone(), n) -> s),
                (_, "len") => sig!((s) -> index),
                ("Bytes", "get") | ("Str", "byte_at") => sig!((s, n) -> opt(Int(W::U8))),
                ("Bytes", "get_or") => sig!((s, n, Int(W::U8)) -> Int(W::U8)),
                _ => return None,
            }
        }
        ("U256", "to_hex") => sig!((Int(W::U256)) -> Str),
        ("U256", "from_hex") => sig!((Str) -> opt(Int(W::U256))),
        ("SyntaxArena", "root" | "node_count") => {
            sig!((Ty::Struct("SyntaxArena".into(), vec![])) -> index)
        }
        ("SyntaxArena", "node_kind" | "leaf_text") => {
            sig!((Ty::Struct("SyntaxArena".into(), vec![]), index) -> Str)
        }
        ("SyntaxArena", "node_is_leaf") => {
            sig!((Ty::Struct("SyntaxArena".into(), vec![]), index) -> Bool)
        }
        ("SyntaxArena", "node_span") => {
            sig!((Ty::Struct("SyntaxArena".into(), vec![]), index) -> Ty::Struct("Span".into(), vec![]))
        }
        ("SyntaxArena", "children") => {
            sig!((Ty::Struct("SyntaxArena".into(), vec![]), index.clone()) -> list(index))
        }
        ("SyntaxArena", "child_count") => {
            sig!((Ty::Struct("SyntaxArena".into(), vec![]), index.clone()) -> index)
        }
        ("SyntaxArena", "child_at") => {
            sig!((Ty::Struct("SyntaxArena".into(), vec![]), index.clone(), index.clone()) -> opt(index))
        }
        ("SyntaxArena", "source") => sig!((Ty::Struct("SyntaxArena".into(), vec![])) -> Str),
        (_, "to_str") => sig!((Int(width(ns)?)) -> Str),
        _ => return numeric_signature(ns, op),
    })
}

fn numeric_signature(ns: &str, op: &str) -> Option<Ty> {
    if let Some(fw) = super::core_ir::FloatWidth::from_namespace(ns) {
        let f = Ty::Float(fw);
        let bits = match fw {
            super::core_ir::FloatWidth::F32 => Ty::Int(W::U32),
            super::core_ir::FloatWidth::F64 => Ty::Int(W::U64),
        };
        return Some(match (fw, op) {
            (_, "from_bits") => fun(vec![bits], f),
            (_, "to_bits") => fun(vec![f], bits),
            (_, "is_nan" | "is_infinite") => fun(vec![f], Ty::Bool),
            (_, "neg" | "abs" | "sqrt") => fun(vec![f.clone()], f),
            (_, "add" | "sub" | "mul" | "div" | "rem") => fun(vec![f.clone(), f.clone()], f),
            (_, "ieee_eq" | "ieee_lt" | "ieee_le" | "ieee_gt" | "ieee_ge") => {
                fun(vec![f.clone(), f], Ty::Bool)
            }
            (super::core_ir::FloatWidth::F32, "to_f64") => {
                fun(vec![f], Ty::Float(super::core_ir::FloatWidth::F64))
            }
            (super::core_ir::FloatWidth::F64, "to_f32") => {
                fun(vec![f], Ty::Float(super::core_ir::FloatWidth::F32))
            }
            _ => return None,
        });
    }
    if let Some((src, dst)) = W::conversion(ns, op) {
        return Some(fun(
            vec![Ty::Int(W::from_type(&src))],
            Ty::Int(W::from_type(&dst)),
        ));
    }
    let wd = width(ns)?;
    if wd.supports_fixed_width_bits()
        && let Some(sig) = fixed_width_signature(wd, op)
    {
        return Some(sig);
    }
    let w = Ty::Int(wd);
    let result = match op {
        "checked_div" | "checked_rem" => opt(w.clone()),
        "trunc_div" | "trunc_rem" => w.clone(),
        _ if ns == "Int" => return None,
        "checked_add" | "checked_sub" | "checked_mul" => opt(w.clone()),
        "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add" | "saturating_sub"
        | "saturating_mul" => w.clone(),
        _ => return None,
    };
    Some(fun(vec![w.clone(), w], result))
}

fn fixed_width_signature(wd: W, op: &str) -> Option<Ty> {
    let w = || Ty::Int(wd);
    Some(match op {
        "clz" | "ctz" | "popcnt" => fun(vec![w()], w()),
        "rotl" | "rotr" | "div_s" | "rem_s" | "shr_s_masked" | "shr_s_sat" => {
            fun(vec![w(), w()], w())
        }
        "lt_s" | "le_s" | "gt_s" | "ge_s" => fun(vec![w(), w()], Ty::Bool),
        "checked_div_s" | "checked_rem_s" => fun(vec![w(), w()], opt(w())),
        "sext" => fun(vec![w(), Ty::Int(W::U32)], w()),
        _ => return None,
    })
}

/// Signature of an `Option` or `Result` constructor written with explicit type arguments.
fn constructor_signature(ns: &str, op: &str) -> Option<Ty> {
    let (a, e) = (Ty::Var(0), Ty::Var(2));
    Some(match (ns, op) {
        ("Option", "None") => fun(vec![], opt(a)),
        ("Option", "Some") => fun(vec![a.clone()], opt(a)),
        ("Result", "Ok") => fun(vec![a.clone()], res(a, e)),
        ("Result", "Err") => fun(vec![e.clone()], res(a, e)),
        _ => return None,
    })
}

/// Variables of the builtin signature of `ns::op` that stand for the type arguments of `ns`.
fn builtin_type_args(ns: &str, op: &str, arity: usize) -> &'static [usize] {
    match (ns, op) {
        ("List" | "Option" | "Set" | "Pool", _) => &[0],
        ("Map", "reduce_by_key") if arity == 4 => &[1, 2],
        ("Result", _) | ("Map", "reduce_by_key") => &[0, 2],
        ("Map", _) => &[0, 1],
        _ => &[],
    }
}

struct Unifier {
    vars: Vec<Option<Ty>>,
    numbers: BTreeSet<usize>,
    floats: BTreeSet<usize>,
    scalars: BTreeSet<usize>,
    initializers: Vec<Initializer>,
    /// Const-`Nat` equations with several free variables, retried after every binding.
    nat_equations: Vec<NatEquation>,
    /// Least values of the const parameters of the declaration being typed.
    bounds: Rc<NatBounds>,
    /// Set in an invariant position, where the two state sets must be equal.
    invariant: bool,
    /// Set in a copy of a generic declaration, whose state sets were checked in the original.
    /// An argument in place of a parameter can get a larger set there, which the original excludes.
    copy: bool,
}

/// A machine `init` whose variable `var` becomes a trace unless its context wants the machine.
struct Initializer {
    var: usize,
    machine: String,
    args: Vec<Ty>,
    /// The initial state.
    initial: StateSet,
    /// The states of the values that `var` stands for.
    states: StateSet,
    span: Span,
}

/// `difference = 0`, required by unifying two indices at `span`.
struct NatEquation {
    difference: NatTerm,
    span: Span,
    code: &'static str,
}

impl Unifier {
    fn new() -> Self {
        Self {
            vars: Vec::new(),
            numbers: BTreeSet::new(),
            floats: BTreeSet::new(),
            scalars: BTreeSet::new(),
            initializers: Vec::new(),
            nat_equations: Vec::new(),
            bounds: Rc::default(),
            invariant: false,
            copy: false,
        }
    }

    fn literal(&mut self) -> Ty {
        self.numbers.insert(self.vars.len());
        self.fresh()
    }
    fn float_literal(&mut self) -> Ty {
        self.floats.insert(self.vars.len());
        self.fresh()
    }
    fn scalar(&mut self) -> Ty {
        self.scalars.insert(self.vars.len());
        self.fresh()
    }
    fn initial(&mut self, machine: &str, args: Vec<Ty>, states: StateSet, span: Span) -> Ty {
        self.initializers.push(Initializer {
            var: self.vars.len(),
            machine: machine.into(),
            args,
            initial: states.clone(),
            states,
            span,
        });
        self.fresh()
    }
    /// Admits every state of a machine `init` whose variable `a` is about to solve the variable `b`
    /// of a context, such as the accumulator of a fold, that may supply other values of the machine.
    fn widen_initializers(&mut self, a: &Ty, b: &Ty) {
        let of = |t: &Ty| -> Vec<usize> {
            let same = |i: &Initializer| self.resolve(Ty::Var(i.var)) == *t;
            (0..self.initializers.len()).filter(|i| same(&self.initializers[*i])).collect()
        };
        let (given, wanted) = (of(a), of(b));
        let any = |i: &usize| self.initializers[*i].states == StateSet::Any;
        if wanted.is_empty() || given.iter().chain(&wanted).any(any) {
            for i in given.into_iter().chain(wanted) {
                self.initializers[i].states = StateSet::Any;
            }
        }
    }
    /// The machine `init` that the unsolved variable `r` stands for.
    fn initializer(&self, r: &Ty) -> Option<&Initializer> {
        matches!(r, Ty::Var(_))
            .then(|| self.initializers.iter().find(|init| self.resolve(Ty::Var(init.var)) == *r))?
    }
    fn default_trace(&mut self, t: Ty) -> Ty {
        let r = self.resolve(t);
        if let Ty::Var(i) = r
            && let Some(init) = self.initializer(&r)
        {
            let t = Ty::Trace(init.machine.clone(), init.args.clone(), init.states.clone());
            self.vars[i] = Some(t.clone());
            return t;
        }
        r
    }
    fn fresh(&mut self) -> Ty {
        let v = Ty::Var(self.vars.len());
        self.vars.push(None);
        v
    }
    fn instantiate(&mut self, mut t: Ty) -> Ty {
        fn shift(t: &mut Ty, offset: usize, vars: &mut Vec<Option<Ty>>) {
            if let Ty::Var(i) = t {
                *i += offset;
                if vars.len() <= *i {
                    vars.resize(*i + 1, None);
                }
            } else {
                t.children(&mut |v| shift(v, offset, vars));
            }
        }
        let offset = self.vars.len();
        shift(&mut t, offset, &mut self.vars);
        t
    }
    fn resolve(&self, mut t: Ty) -> Ty {
        self.normalize(&mut t);
        t
    }
    fn normalize(&self, t: &mut Ty) {
        while let Ty::Var(i) = t
            && let Some(v) = &self.vars[*i]
        {
            *t = v.clone();
        }
        if let Ty::Nat(n) = t {
            let bound = |i: usize| self.vars[i].is_some().then(|| self.resolve(Ty::Var(i)));
            *t = n.resolve(bound).into_ty();
        }
        t.children(&mut |v| self.normalize(v));
    }
    fn occurs(i: usize, t: &mut Ty) -> bool {
        let mut found = match t {
            Ty::Var(j) => *j == i,
            Ty::Nat(n) => n.vars().any(|j| j == i),
            _ => false,
        };
        t.children(&mut |v| found |= Self::occurs(i, v));
        found
    }
    fn bind(&mut self, i: usize, t: Ty) -> Checked<()> {
        self.vars[i] = Some(t);
        for e in std::mem::take(&mut self.nat_equations) {
            self.solve_nat(e)?;
        }
        Ok(())
    }
    fn solve_nat(&mut self, mut e: NatEquation) -> Checked<()> {
        e.difference = e
            .difference
            .resolve(|i| self.vars[i].is_some().then(|| self.resolve(Ty::Var(i))));
        match self.solve_bounded(&e.difference) {
            NatSolution::Holds => Ok(()),
            NatSolution::Fails => Err(LangError::refusal(
                e.code,
                e.span,
                format!("const `Nat` arguments differ: `{} = 0` has no solution", e.difference),
            )),
            NatSolution::Bind(i, value) => self.bind(i, value.into_ty()),
            NatSolution::Open => {
                self.nat_equations.push(e);
                Ok(())
            }
        }
    }
    /// Solves `difference = 0`. A lone variable may also be bound to a form that only the declared
    /// least values of the parameters make non-negative, such as `N - 1` under `N >= 1`.
    fn solve_bounded(&self, difference: &NatTerm) -> NatSolution {
        let solution = difference.solve();
        if matches!(solution, NatSolution::Fails)
            && let Some(v) = difference.vars().next()
            && let Some(value) = self.bounded_value(difference)
        {
            return NatSolution::Bind(v, NatTerm::from_expr(&value, |_| None));
        }
        solution
    }
    fn bounded_value(&self, difference: &NatTerm) -> Option<ConstNatExpr> {
        let at = |n| {
            let value = Ty::Nat(NatTerm::from_expr(&ConstNatExpr::lit(n)?, |_| None));
            Some(difference.resolve(|_| Some(value.clone())))
        };
        let rest = at(0)?;
        let divisor = at(1)?.minus(&rest).to_expr()?.constant().checked_neg()?;
        let rest = rest.to_expr()?;
        let div = |n: i64| (n.checked_rem(divisor)? == 0).then(|| n.checked_div(divisor))?;
        let terms = rest
            .terms()
            .iter()
            .map(|(p, c)| Some((p.clone(), div(*c)?)))
            .collect::<Option<_>>()?;
        let value = ConstNatExpr::from_parts(div(rest.constant())?, terms);
        resolve::nat_at_least(&value, 0, &self.bounds).then_some(value)
    }
    /// `a - b` for two indices that unify by solving an equation. A variable takes any index of the
    /// other side directly: only a rearranged equation needs a non-negative solution.
    fn nat_difference(a: &Ty, b: &Ty) -> Option<NatTerm> {
        let takes = |v: &Ty, t: &Ty| matches!(v, Ty::Var(i) if !Self::occurs(*i, &mut t.clone()));
        if !matches!((a, b), (Ty::Nat(_), _) | (_, Ty::Nat(_))) || takes(a, b) || takes(b, a) {
            return None;
        }
        Some(NatTerm::from_ty(a)?.minus(&NatTerm::from_ty(b)?))
    }
    /// Constrain `a` (the actual type) to be a subtype of `b` (the expected type) and return
    /// the expected-side type with the state sets of `a`.
    ///
    /// A variable that a value of a machine type solves admits every state of the machine, so that
    /// its other uses may supply another state. A type written by the user or required by the
    /// context keeps its states.
    #[expect(clippy::too_many_lines, reason = "one unification rule per type former")]
    fn unify(&mut self, a: Ty, b: Ty, sp: Span, code: &'static str) -> Checked<Ty> {
        let a = self.resolve(a);
        let b = self.resolve(b);
        if a == b {
            return Ok(a);
        }
        let mismatch =
            || LangError::refusal(code, sp, format!("incompatible types {a:?} and {b:?}"));
        if let Some(difference) = Self::nat_difference(&a, &b) {
            if difference.vars().next().is_none() {
                return Err(mismatch());
            }
            self.solve_nat(NatEquation { difference, span: sp, code })?;
            return Ok(self.resolve(b));
        }
        match (&a, &b) {
            (Ty::Var(i), v) | (v, Ty::Var(i)) => {
                if self.numbers.contains(i) {
                    if let Ty::Var(j) = v {
                        if self.floats.contains(j) {
                            return Err(mismatch());
                        }
                        self.numbers.insert(*j);
                    } else if !matches!(v, Ty::Int(_)) {
                        return Err(mismatch());
                    }
                }
                if self.floats.contains(i) {
                    if let Ty::Var(j) = v {
                        if self.numbers.contains(j) {
                            return Err(mismatch());
                        }
                        self.floats.insert(*j);
                    } else if !matches!(v, Ty::Float(_)) {
                        return Err(mismatch());
                    }
                }
                if self.scalars.contains(i) {
                    if let Ty::Var(j) = v {
                        self.scalars.insert(*j);
                    } else if !matches!(v, Ty::Int(_) | Ty::Float(_)) {
                        return Err(mismatch());
                    }
                }
                if Self::occurs(*i, &mut v.clone()) {
                    return Err(mismatch());
                }
                if matches!((&a, &b), (Ty::Var(_), Ty::Var(_))) {
                    self.widen_initializers(&a, &b);
                }
                let supplied = matches!(b, Ty::Var(_)) && !self.invariant;
                self.bind(*i, if supplied { widened(v.clone()) } else { v.clone() })?;
                return Ok(v.clone());
            }
            (Ty::Discarded, _) | (_, Ty::Discarded) => return Ok(Ty::Discarded),
            (Ty::Trace(m, args, _), Ty::List(elem)) => {
                let step = Ty::Step(m.clone(), args.clone());
                let elem = self.unify(step, *elem.clone(), sp, code)?;
                return Ok(list(elem));
            }
            (Ty::Fn(pa, ra), Ty::Fn(pb, rb)) => {
                if pa.len() != pb.len() {
                    return Err(mismatch());
                }
                let mut params = Vec::with_capacity(pb.len());
                for (x, y) in pa.iter().zip(pb) {
                    self.unify(y.clone(), x.clone(), sp, code)?;
                    params.push(self.resolve(y.clone()));
                }
                let ret = self.unify(*ra.clone(), *rb.clone(), sp, code)?;
                return Ok(fun(params, ret));
            }
            (Ty::Machine(..), Ty::Update(value, output)) => {
                self.unify(a.clone(), *value.clone(), sp, code)?;
                self.unify(Ty::Unit, *output.clone(), sp, code)?;
                return Ok(a);
            }
            (Ty::Tuple(_), Ty::Update(value, output)) => {
                return self.unify(a, pair(*value.clone(), *output.clone()), sp, code);
            }
            (Ty::Struct(x, _), Ty::Struct(y, _))
            | (Ty::Enum(x, _), Ty::Enum(y, _))
            | (Ty::Step(x, _), Ty::Step(y, _))
            | (Ty::Tapes(x, _), Ty::Tapes(y, _))
                if x == y => {}
            (Ty::Machine(x, _, s), Ty::Machine(y, _, t))
            | (Ty::Trace(x, _, s), Ty::Trace(y, _, t))
                if x == y
                    && (self.copy || if self.invariant { s == t } else { s.is_subset(t) }) => {}
            (Ty::Tuple(_), Ty::Tuple(_))
            | (Ty::List(_), Ty::List(_))
            | (Ty::Set(_), Ty::Set(_))
            | (Ty::Map(..), Ty::Map(..))
            | (Ty::Result(..), Ty::Result(..))
            | (Ty::Option(_), Ty::Option(_))
            | (Ty::Pool(_), Ty::Pool(_))
            | (Ty::Cst(_), Ty::Cst(_)) => {}
            _ => return Err(mismatch()),
        }
        let mut args = Vec::new();
        b.clone().children(&mut |t| args.push(t.clone()));
        let mut rest = args.into_iter();
        let mut out = a.clone();
        let mut status = Ok(());
        let outer = self.invariant;
        // The value of a map and the parts of the other covariant types may be in fewer states.
        let covariant = matches!(
            a,
            Ty::Tuple(_) | Ty::List(_) | Ty::Option(_) | Ty::Result(..) | Ty::Update(..)
        );
        let mut key = matches!(a, Ty::Map(..));
        out.children(&mut |t| {
            if status.is_ok() {
                self.invariant = outer || !(covariant || matches!(a, Ty::Map(..))) || key;
                key = false;
                match rest
                    .next()
                    .ok_or_else(mismatch)
                    .and_then(|v| self.unify(t.clone(), v, sp, code))
                {
                    Ok(v) => *t = v,
                    Err(e) => status = Err(e),
                }
            }
        });
        self.invariant = outer;
        status?;
        if rest.next().is_some() {
            return Err(mismatch());
        }
        Ok(out)
    }
}

/// Resolve and check a source program before lowering.
///
/// # Errors
/// Returns the first visibility or typing diagnostic.
pub fn check(program: &Program) -> Checked<TypedProgram<'_>> {
    let (mut typed, error) = check_recovering(program)?;
    error.or(typed.out_of_range.take()).map_or(Ok(typed), Err)
}

pub(super) fn check_recovering(
    program: &Program,
) -> Checked<(TypedProgram<'_>, Option<LangError>)> {
    check_declarations(program, &[], Declarations::new(program))
}

/// [`check_recovering`] for a program with `copies` of generic declarations that this module already
/// checked, where `receivers` has the states of the receivers of the rule calls through a bound.
pub(super) fn check_specialized(
    program: &Program,
    receivers: BTreeMap<NodeId, BTreeSet<String>>,
    copies: BTreeSet<String>,
) -> Checked<(TypedProgram<'_>, Option<LangError>)> {
    let mut decls = Declarations::new(program);
    decls.receivers = receivers;
    decls.copies = copies;
    check_declarations(program, &[], decls)
}

/// [`check_recovering`] for a program that this module already checked and whose state sets were
/// erased: every machine value may be in any state, and no rule call is refused for its state.
pub(super) fn check_erased(program: &Program) -> Checked<(TypedProgram<'_>, Option<LangError>)> {
    check_with_grammars(program, &[], MachineReprs::default())
}

/// Type the sealed productions of `grammars` against the declarations of an already checked
/// program, for elaboration paths that reuse the first typecheck instead of retyping a stage.
///
/// # Errors
/// Returns the first production whose captures do not fit its constructor or nonterminal type.
pub(super) fn check_sealed_grammars<'g>(
    typed: &'g TypedProgram<'_>,
    grammars: &'g [super::stage::StageGrammar],
) -> Checked<()> {
    let relational_laws = relational_laws(&typed.decls);
    let mut cx = TypeChecker::new(&typed.resources, &typed.decls, &relational_laws);
    for g in grammars {
        cx.sealed_grammar(g)?;
    }
    Ok(())
}

// The sealed productions have their own node identities after precedence sorting.
// Record types against those exact nodes before lowering.
pub(super) fn check_with_grammars<'a>(
    program: &'a Program,
    grammars: &'a [super::stage::StageGrammar],
    reprs: MachineReprs,
) -> Checked<(TypedProgram<'a>, Option<LangError>)> {
    let mut decls = Declarations::new(program);
    decls.reprs = reprs;
    decls.states.clear();
    check_declarations(program, grammars, decls)
}

#[expect(clippy::large_stack_frames, reason = "holds the declarations and the typed program")]
fn check_declarations<'a>(
    program: &'a Program,
    grammars: &'a [super::stage::StageGrammar],
    mut decls: Declarations<'a>,
) -> Checked<(TypedProgram<'a>, Option<LangError>)> {
    let names = resolve::resolve(program, &decls)?;
    let structs: Vec<_> = program
        .items
        .iter()
        .filter_map(|item| {
            if let TopItem::Struct(d) = item {
                Some(d.clone())
            } else {
                None
            }
        })
        .collect();
    let resources = super::compose::data_linearities(&structs, &decls);
    let relational_laws = relational_laws(&decls);
    let make_checker = || TypeChecker::new(&resources, &decls, &relational_laws);

    #[cfg(not(target_arch = "wasm32"))]
    let solved = if program.items.len() >= 64 {
        let (parts, tail_res) = kayo_par::join(
            || {
                kayo_par::map_chunks(&program.items, 64, 4, |chunk| {
                    let mut cx = make_checker();
                    for item in chunk {
                        cx.item(item)?;
                    }
                    finish_typechecker(cx)
                })
            },
            || {
                let mut cx = make_checker();
                let mut res = grammars.iter().try_for_each(|g| cx.sealed_grammar(g));
                if res.is_ok() {
                    for test in &program.tests {
                        if let Err(e) = cx.hooks(&test.hook_binds, &Scope::new())
                            .and_then(|()| cx.expr(&test.body, &Scope::new(), None).map(|_| ()))
                        {
                            res = Err(e);
                            break;
                        }
                    }
                }
                res.and_then(|()| finish_typechecker(cx))
            },
        );
        let mut solved = Solved::default();
        for part in parts.into_iter().chain(std::iter::once(tail_res)) {
            solved.merge(part?);
        }
        solved
    } else {
        let mut cx = make_checker();
        for item in &program.items {
            cx.item(item)?;
        }
        for g in grammars {
            cx.sealed_grammar(g)?;
        }
        for test in &program.tests {
            cx.hooks(&test.hook_binds, &Scope::new())?;
            cx.expr(&test.body, &Scope::new(), None)?;
        }
        finish_typechecker(cx)?
    };
    #[cfg(target_arch = "wasm32")]
    let solved = {
        let mut cx = make_checker();
        for item in &program.items {
            cx.item(item)?;
        }
        for g in grammars {
            cx.sealed_grammar(g)?;
        }
        for test in &program.tests {
            cx.hooks(&test.hook_binds, &Scope::new())?;
            cx.expr(&test.body, &Scope::new(), None)?;
        }
        finish_typechecker(cx)?
    };

    let Solved {
        table,
        ambiguous_calls,
        unresolved,
        out_of_range,
        matches,
    } = solved;
    decls.types = table;
    decls.ambiguous_calls = ambiguous_calls;
    Ok((
        TypedProgram {
            program,
            names,
            resources,
            decls,
            matches,
            out_of_range,
        },
        unresolved,
    ))
}

/// Solved types of a part of the program.
#[derive(Default)]
struct Solved<'a> {
    table: TypeTable,
    ambiguous_calls: BTreeSet<NodeId>,
    unresolved: Option<LangError>,
    out_of_range: Option<LangError>,
    matches: Vec<(Span, &'a Expr, Vec<&'a Pat>)>,
}

#[cfg(not(target_arch = "wasm32"))]
impl Solved<'_> {
    fn merge(&mut self, part: Self) {
        self.table.merge(part.table);
        self.ambiguous_calls.extend(part.ambiguous_calls);
        self.unresolved = self.unresolved.take().or(part.unresolved);
        self.out_of_range = self.out_of_range.take().or(part.out_of_range);
        self.matches.extend(part.matches);
    }
}

/// Gives every undetermined numeric variable its default type.
fn default_numbers(u: &mut Unifier) {
    for i in std::mem::take(&mut u.numbers) {
        if u.vars[i].is_none() {
            u.vars[i] = Some(Ty::Int(W::Int));
        }
    }
    for i in std::mem::take(&mut u.floats) {
        if u.vars[i].is_none() {
            u.vars[i] = Some(Ty::Float(super::core_ir::FloatWidth::F64));
        }
    }
    for i in std::mem::take(&mut u.scalars) {
        if u.vars[i].is_none() {
            u.vars[i] = Some(Ty::Int(W::Int));
        }
    }
}

#[expect(clippy::too_many_lines, reason = "finalizes typechecker tables, obligations, and ambiguity checks")]
fn finish_typechecker<'a>(mut cx: TypeChecker<'a, '_>) -> Checked<Solved<'a>> {
    for call in std::mem::take(&mut cx.bounded_calls) {
        cx.check_bounded_call(call)?;
    }
    let TypeChecker {
        d,
        mut table,
        numeric_exprs,
        numeric_patterns,
        concat_exprs,
        nat_exprs,
        nat_obligations,
        generic_calls,
        mut u,
        unresolved,
        out_of_range,
        matches,
        ..
    } = cx;
    default_numbers(&mut u);
    for (sp, ct) in concat_exprs {
        let resolved = u.resolve(ct);
        if !matches!(
            resolved,
            Ty::Str | Ty::Bytes | Ty::List(_) | Ty::Var(_) | Ty::Discarded
        ) {
            return Err(mismatch(
                sp,
                format!("`++` requires Str, Bytes, or List, found {resolved:?}"),
            ));
        }
    }
    for Initializer { var, machine: m, args, initial, states, span } in
        std::mem::take(&mut u.initializers)
    {
        let t = u.resolve(Ty::Var(var));
        let instance = match t {
            Ty::Var(j) => {
                u.vars[j] = Some(Ty::Trace(m, args, states));
                continue;
            }
            Ty::Machine(..) => Ty::Machine(m.clone(), args, initial),
            _ => Ty::Trace(m.clone(), args, initial),
        };
        if matches!(t, Ty::List(_))
            || u.unify(instance, t.clone(), span, "type-mismatch").is_err()
        {
            return Err(mismatch(
                span,
                format!("invalid initializer for {m}: {t:?}"),
            ));
        }
    }
    if let Some(e) = u.nat_equations.first() {
        return Err(LangError::refusal(
            e.code,
            e.span,
            format!("cannot infer the const `Nat` arguments from `{} = 0`", e.difference),
        ));
    }
    let ambiguous_calls = generic_calls
        .iter()
        .filter(|(_, _, args)| args.iter().any(|t| undetermined(&u.resolve(t.clone()))))
        .map(|(id, ..)| *id)
        .collect();
    default_nats(&mut u, &nat_obligations);
    for o in nat_obligations {
        o.check(&u, &out_of_range)?;
    }
    for (sp, t, bounds) in nat_exprs {
        check_solved_nats(&mut u.resolve(t), sp, &bounds, &out_of_range)?;
    }
    let indexed = d
        .params
        .values()
        .chain(d.machine_generics.values())
        .any(|ps| ps.iter().any(|p| matches!(p, GenericParam::ConstNat { .. })));
    for t in table
        .expressions
        .values_mut()
        .chain(table.callbacks.values_mut())
        .chain(table.patterns.values_mut())
        .chain(table.bindings.values_mut())
    {
        u.normalize(t);
        if indexed {
            tag_indices(t, d);
        }
    }
    if let Some(e) = first_open(&u, &numeric_exprs, &generic_calls) {
        out_of_range.get_or_init(|| {
            LangError::refusal(
                "ambiguous-type-argument",
                e.span(),
                "cannot infer this type; annotate it",
            )
        });
    }
    for (id, params, mut args) in generic_calls {
        for (p, t) in params.iter().zip(&mut args) {
            u.normalize(t);
            tag_index(p, t);
            tag_indices(t, d);
        }
        table.call_args.insert(id, args);
    }
    resolve_numeric_types(&mut u, numeric_patterns, numeric_exprs)?;
    Ok(Solved {
        table,
        ambiguous_calls,
        unresolved,
        out_of_range: out_of_range.into_inner(),
        matches,
    })
}

/// The argument of a parameter `const param: Nat >= min`, wherever a signature is instantiated.
struct NatObligation {
    span: Span,
    actual: Ty,
    param: String,
    min: u64,
    bounds: Rc<NatBounds>,
}

impl NatObligation {
    fn check(self, u: &Unifier, out_of_range: &std::cell::OnceCell<LangError>) -> Checked<()> {
        let actual = u.resolve(self.actual);
        let Some(term) = NatTerm::from_ty(&actual) else {
            return Err(mismatch(
                self.span,
                format!("expected a const `Nat` argument for `{}`, found type {actual:?}", self.param),
            ));
        };
        if let Some(found) = term.ill_kinded() {
            return Err(mismatch(
                self.span,
                format!("expected a const `Nat` argument for `{}`, found type {found}", self.param),
            ));
        }
        let status = term.to_expr().map_or_else(
            || Err(ConstNatOutOfRange::value(&format!("`{term}`"))),
            |e| resolve::check_nat(&e, &self.param, self.min, &self.bounds),
        );
        if let Err(e) = status {
            out_of_range.get_or_init(|| e.at(self.span));
        }
        Ok(())
    }
}

/// Whether inference left a type variable in `t`.
fn has_var(t: &Ty) -> bool {
    let mut found = matches!(t, Ty::Var(_));
    t.clone().children(&mut |c| found |= has_var(c));
    found
}

/// The first expression whose type, or one of whose generic arguments, nothing determines.
fn first_open<'a>(
    u: &Unifier,
    exprs: &[(&'a Expr, Ty)],
    calls: &[(NodeId, &[GenericParam], Vec<Ty>)],
) -> Option<&'a Expr> {
    let open = |t: &Ty| has_var(&u.resolve(t.clone()));
    let open_calls: BTreeSet<_> = calls
        .iter()
        .filter(|(_, _, args)| args.iter().any(open))
        .map(|(id, ..)| *id)
        .collect();
    exprs
        .iter()
        .find(|(e, t)| open_calls.contains(&expr_id(e)) || open(t))
        .map(|(e, _)| *e)
}

/// `true` when nothing determines `t`, the argument of a generic call.
fn undetermined(t: &Ty) -> bool {
    match t {
        Ty::Var(_) | Ty::Discarded => true,
        Ty::Nat(n) => n.vars().next().is_some(),
        _ => false,
    }
}

/// Gives every undetermined const argument the least value that all obligations accept.
///
/// An argument has no negative coefficient, so raising a variable for one obligation never breaks
/// another one, and one pass suffices. Obligations on a single variable come first: a sum such as
/// `A + B` has no unique least solution, and only what they leave missing raises its first variable.
fn default_nats(u: &mut Unifier, obligations: &[NatObligation]) {
    let mut least = BTreeMap::new();
    let mut sums = Vec::new();
    for o in obligations {
        let Some(term) = NatTerm::from_ty(&u.resolve(o.actual.clone())) else {
            continue;
        };
        if term.vars().nth(1).is_none() {
            term.raise_to(o.min, &o.bounds, &mut least);
        } else {
            sums.push((term, o));
        }
    }
    for (term, o) in sums {
        term.raise_to(o.min, &o.bounds, &mut least);
    }
    for (i, value) in least {
        u.vars[i] = Some(Ty::Nat(NatTerm::constant(value)));
    }
}

/// Spells a lone const parameter in the position of the const parameter `p` as [`Ty::Nat`], so that
/// a solved type shows the kind of each argument.
fn tag_index(p: &GenericParam, t: &mut Ty) {
    if matches!(p, GenericParam::ConstNat { .. })
        && let Ty::Param(_) = t
        && let Some(n) = NatTerm::from_ty(t)
    {
        *t = Ty::Nat(n);
    }
}

fn tag_indices(t: &mut Ty, d: &Declarations<'_>) {
    if let Ty::Struct(n, args)
    | Ty::Enum(n, args)
    | Ty::Machine(n, args, _)
    | Ty::Trace(n, args, _)
    | Ty::Step(n, args)
    | Ty::Tapes(n, args) = t
        && let Some(params) = d.params.get(n.as_str()).or_else(|| d.machine_generics.get(n.as_str()))
    {
        for (p, a) in params.iter().zip(args) {
            tag_index(p, a);
        }
    }
    t.children(&mut |c| tag_indices(c, d));
}

/// Checks every const-`Nat` index of a solved expression type. Instantiating a signature can take an
/// index out of range although every written argument is valid.
fn check_solved_nats(
    t: &mut Ty,
    sp: Span,
    bounds: &NatBounds,
    out_of_range: &std::cell::OnceCell<LangError>,
) -> Checked<()> {
    if let Ty::Nat(n) = t {
        if let Some(found) = n.ill_kinded() {
            return Err(mismatch(sp, format!("expected a const `Nat` argument, found type {found}")));
        }
        // A form without a negative part needs no bound.
        if !n.in_range() {
            let status = n.to_expr().map_or_else(
                || Err(ConstNatOutOfRange::value(&format!("`{n}`"))),
                |e| resolve::check_nat(&e, "", 0, bounds),
            );
            if let Err(e) = status {
                out_of_range.get_or_init(|| e.at(sp));
            }
        }
    }
    let mut status = Ok(());
    t.children(&mut |c| {
        if status.is_ok() {
            status = check_solved_nats(c, sp, bounds, out_of_range);
        }
    });
    status
}

fn resolve_numeric_types(
    u: &mut Unifier,
    numeric_patterns: Vec<(Ty, Span, kayo_native_rt::KayoInt)>,
    numeric_exprs: Vec<(&Expr, Ty)>,
) -> Checked<()> {
    for (ty, span, number) in numeric_patterns {
        if let Ty::Int(width) = u.resolve(ty) {
            check_integer_literal(&number, width, span)?;
        }
    }

    for (e, t) in numeric_exprs {
        let resolved = u.resolve(t);
        if let Ty::Int(w) = resolved {
            match e {
                Expr::Int(n, sp) => check_integer_literal(&(*n).into(), w, *sp)?,
                Expr::BigInt(n, sp) if w != W::Int => check_integer_literal(
                    &n.parse().map_err(|()| mismatch(*sp, "invalid integer"))?,
                    w,
                    *sp,
                )?,
                Expr::Binary {
                    op: BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr,
                    ..
                } if w == W::Int => {
                    return Err(mismatch(
                        e.span(),
                        "bitwise operators require fixed-width integers",
                    ));
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// A `bits![...]` pattern partitions a fixed-width integer scrutinee (`U8`..`U64`, `I64`, `U256`)
/// into nonempty fields whose widths sum to the scrutinee width; every literal field fits its own width.
/// `I64` uses 64-bit two's-complement representation across all legs.
fn check_bit_fields(bs: &[BitField], scrutinee: &Ty, sp: Span) -> Checked<()> {
    let refuse = |why: String| Err(LangError::refusal("bits-width-mismatch", sp, why));
    let total = match scrutinee {
        Ty::Int(w @ (W::U8 | W::U16 | W::U32 | W::U64 | W::I64 | W::U256)) => {
            w.bit_width().unwrap_or(0)
        }
        other => {
            return refuse(format!(
                "`bits![...]` requires a fixed-width integer scrutinee (U8, U16, U32, U64, I64, or U256), found {other:?}"
            ));
        }
    };
    let mut sum = 0u64;
    for b in bs {
        let (BitField::Lit { width, .. } | BitField::Var { width, .. }) = b;
        if *width == 0 {
            return refuse("`bits![...]` fields must be at least 1 bit wide".to_owned());
        }
        if let BitField::Lit { value, .. } = b {
            let fits = *value >= 0 && (*width >= 128 || (value.cast_unsigned() >> *width) == 0);
            if !fits {
                return refuse(format!(
                    "`bits![...]` literal {value} does not fit in {width} bit(s)"
                ));
            }
        }
        sum = sum.saturating_add(u64::from(*width));
    }
    if sum == u64::from(total) {
        Ok(())
    } else {
        refuse(format!(
            "`bits![...]` widths sum to {sum}, expected {total} for {scrutinee:?}"
        ))
    }
}

fn check_integer_literal(n: &kayo_native_rt::KayoInt, width: W, span: Span) -> Checked<()> {
    use kayo_native_rt::KayoInt;
    let fits = match (width, n) {
        (W::Int, _) => true,
        (W::U256, _) => n.checked_words().is_some(),
        (_, KayoInt::Small(v)) => super::val::mask_width(width, *v) == *v,
        (_, KayoInt::Big(_)) => false,
    };
    if fits {
        Ok(())
    } else {
        Err(mismatch(
            span,
            format!("integer literal {n} outside {width:?}"),
        ))
    }
}

/// What the body being typed may do.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BodyContext {
    /// Executable code outside a machine rule.
    Exec,
    /// A machine rule, which may not call a `query`.
    Rule,
    /// A `law` or `premise` body, the only bodies that may call a `relation`.
    Proof,
}

struct GrammarTypeCtx<'a> {
    tok_types: BTreeMap<&'a str, Ty>,
    nt_types: BTreeMap<&'a str, Ty>,
    nt_params: BTreeMap<&'a str, Vec<Ty>>,
}

struct TypeChecker<'a, 'd> {
    resources: &'d BTreeMap<String, super::ast::Linearity>,
    d: &'d Declarations<'a>,
    u: Unifier,
    table: TypeTable,
    numeric_exprs: Vec<(&'a Expr, Ty)>,
    numeric_patterns: Vec<(Ty, Span, kayo_native_rt::KayoInt)>,
    concat_exprs: Vec<(Span, Ty)>,
    /// Expression types recorded since the first compound const-`Nat` index.
    nat_exprs: Vec<(Span, Ty, Rc<NatBounds>)>,
    nat_obligations: Vec<NatObligation>,
    /// Generic calls, machine `init`s and machine `run`s with their arguments.
    generic_calls: Vec<(NodeId, &'a [GenericParam], Vec<Ty>)>,
    has_nat: std::cell::Cell<bool>,
    matches: Vec<(Span, &'a Expr, Vec<&'a Pat>)>,
    unresolved: Option<LangError>,
    /// The first const-`Nat` argument that is out of range or may be negative.
    out_of_range: std::cell::OnceCell<LangError>,
    effect_scope: Option<&'a str>,
    active_type_params: BTreeSet<String>,
    /// The `abi` bound of each bounded parameter in `active_type_params`.
    abi_bounds: Rc<BTreeMap<String, TypeExpr>>,
    /// Calls whose inferred arguments must satisfy an `abi` bound.
    bounded_calls: Vec<BoundedCall<'a>>,
    /// The machine whose rule is being typed.
    host: Option<&'a str>,
    current_ret_ty: Option<Ty>,
    context: BodyContext,
    /// `true` while the entry search of a machine types its rules. Code that no value reaches then
    /// has no effect on the types that a rule leaves. Otherwise a rule types such code in the
    /// states that its tests admit, so that the code is checked too.
    prunes: bool,
    /// Laws whose body calls a `relation`, directly or through another law.
    relational_laws: &'d BTreeMap<&'a str, &'a RelationDecl>,
    /// Set while typing the operand of `let p = x? else { … }`: its top-level `?` may unwrap a
    /// `Result`, because the else twin handles the `Err` case explicitly.
    let_else_top_try: bool,
    /// `?` sites (span, operand type) inside the innermost lambda or fold callback body. Each is
    /// checked against the callback's own result once the body is typed, then against the
    /// enclosing propagation target, because core inlines the callback into a fold step.
    closure_tries: Option<Vec<(Span, Ty)>>,
    uncertain: bool,
}

/// A call of a generic `fn` with an `abi` bound.
struct BoundedCall<'a> {
    callee: &'a str,
    params: &'a [GenericParam],
    args: Vec<Ty>,
    /// Bounds of the parameters in scope at the call.
    scope: Rc<BTreeMap<String, TypeExpr>>,
    /// The machine whose rule contains the call.
    host: Option<&'a str>,
    span: Span,
}

impl<'a, 'd> TypeChecker<'a, 'd> {
    fn new(
        resources: &'d BTreeMap<String, super::ast::Linearity>,
        d: &'d Declarations<'a>,
        relational_laws: &'d BTreeMap<&'a str, &'a RelationDecl>,
    ) -> Self {
        Self {
            resources,
            d,
            u: Unifier::new(),
            table: TypeTable::default(),
            numeric_exprs: vec![],
            numeric_patterns: vec![],
            concat_exprs: vec![],
            nat_exprs: vec![],
            nat_obligations: vec![],
            generic_calls: vec![],
            has_nat: std::cell::Cell::new(false),
            matches: vec![],
            unresolved: None,
            out_of_range: std::cell::OnceCell::new(),
            effect_scope: None,
            active_type_params: BTreeSet::new(),
            abi_bounds: Rc::default(),
            bounded_calls: vec![],
            host: None,
            current_ret_ty: None,
            context: BodyContext::Exec,
            prunes: false,
            relational_laws,
            let_else_top_try: false,
            closure_tries: None,
            uncertain: false,
        }
    }
}

/// The state that `r` starts from, or the name that stands for the only state of a machine without
/// states.
fn source_state(r: &RuleDecl) -> &str {
    r.state_trans.as_ref().map_or("", |t| super::check::state_pat_name(&t.from))
}

fn abi_name(bound: &TypeExpr) -> Option<&str> {
    if let TypeExpr::Named(n, _) = bound { Some(n) } else { None }
}

fn has_abi_bound(params: &[GenericParam]) -> bool {
    params.iter().any(|p| matches!(p, GenericParam::Type { abi_bound: Some(_), .. }))
}

fn mismatch(sp: Span, why: impl Into<String>) -> LangError {
    LangError::refusal("type-mismatch", sp, why.into())
}
fn wrong_state(m: &str, rule: &RuleDecl, states: &StateSet, sp: Span) -> LangError {
    let from = rule.state_trans.as_ref().map_or("", |t| super::check::state_pat_name(&t.from));
    let found = match states {
        StateSet::Any => "any state".to_owned(),
        StateSet::Exact(states) => format!("{states:?}"),
    };
    LangError::refusal(
        "wrong-submachine-state",
        sp,
        format!("rule `{m}::{}` requires state `{from}`, but the machine may be in {found}", rule.name),
    )
}
fn relation_in_exec(r: &RelationDecl, callee: &str, sp: Span) -> LangError {
    let (code, what) = if r.proof_only {
        ("proof-only-relation-in-exec", "`#[proof_only] relation`")
    } else {
        ("relation-in-exec", "`relation`")
    };
    let through = if callee == r.name {
        String::new()
    } else {
        format!(" through law `{callee}`")
    };
    LangError::refusal(
        code,
        sp,
        format!(
            "{what} `{}` is called in executable code{through}; relations may only appear in `refinement` `map`, `law` and `premise`",
            r.name
        ),
    )
}

fn relational_laws<'a>(d: &Declarations<'a>) -> BTreeMap<&'a str, &'a RelationDecl> {
    fn first_hit<'a>(
        e: &Expr,
        d: &Declarations<'a>,
        known: &BTreeMap<&'a str, &'a RelationDecl>,
    ) -> Option<&'a RelationDecl> {
        if let Expr::Call { callee, .. } = e
            && let Some(r) = d
                .relations
                .get(callee.as_str())
                .or_else(|| known.get(callee.as_str()))
        {
            return Some(r);
        }
        let mut hit = None;
        super::ast::for_each_expr_child(e, &mut |c| {
            if hit.is_none() {
                hit = first_hit(c, d, known);
            }
        });
        hit
    }
    let mut known = BTreeMap::new();
    if d.relations.is_empty() {
        return known;
    }
    loop {
        let before = known.len();
        for (name, law) in &d.laws {
            if !known.contains_key(name)
                && let Some(r) = first_hit(law.predicate(), d, &known)
            {
                known.insert(*name, r);
            }
        }
        if known.len() == before {
            return known;
        }
    }
}

fn generic_arity(n: &str, want: usize, found: usize, sp: Span) -> Checked<()> {
    if want == found {
        Ok(())
    } else {
        Err(mismatch(
            sp,
            format!("`{n}` expects {want} generic argument(s), found {found}"),
        ))
    }
}

fn arity(n: usize, m: usize, sp: Span, code: &'static str) -> Checked<()> {
    if n == m {
        Ok(())
    } else {
        Err(LangError::refusal(
            code,
            sp,
            format!("expected {n} arguments, found {m}"),
        ))
    }
}
fn tuple(a: Ty, b: Ty, flat: bool) -> Ty {
    if flat && let Ty::Tuple(mut tail) = b {
        tail.insert(0, a);
        return Ty::Tuple(tail);
    }
    pair(a, b)
}

impl<'a> TypeChecker<'a, '_> {
    fn ty(&self, t: &TypeExpr) -> Ty {
        self.subst(t, &self.param_scope())
    }
    fn param_scope(&self) -> Scope {
        self.active_type_params
            .iter()
            .map(|p| (p.clone(), Ty::Param(p.clone())))
            .collect()
    }
    /// Generic arguments of the machine `init` or `run` expression `e`, in declaration order.
    fn machine_args(
        &mut self,
        e: &Expr,
        machine: &str,
        explicit: &[TypeExpr],
        sp: Span,
    ) -> Checked<Vec<Ty>> {
        if explicit.is_empty() {
            self.unapplied_generic(machine, sp)?;
            return Ok(Vec::new());
        }
        let params = self.d.machine_generics.get(machine).copied().unwrap_or_default();
        self.validate_generic_args(machine, params, explicit, sp)?;
        let args: Vec<Ty> = explicit.iter().map(|t| self.ty(t)).collect();
        self.generic_calls.push((expr_id(e), params, args.clone()));
        Ok(args)
    }
    /// Arguments of the generic parameters of `machine` where its body or a law over it is typed.
    fn own_args(&self, machine: &str) -> Vec<Ty> {
        let params = self.d.machine_generics.get(machine).copied().unwrap_or_default();
        params.iter().map(|p| Ty::Param(p.name().to_owned())).collect()
    }
    /// Type of `t`, declared by `machine`, in the instance `machine<args>`.
    fn machine_ty(&self, t: &TypeExpr, machine: &str, args: &[Ty]) -> Ty {
        self.subst(t, &self.machine_vars(machine, args))
    }
    fn machine_vars(&self, machine: &str, args: &[Ty]) -> Scope {
        if args.is_empty() {
            return self.param_scope();
        }
        let params = self.d.machine_generics.get(machine).copied().unwrap_or_default();
        params.iter().map(|p| p.name().to_owned()).zip(args.iter().cloned()).collect()
    }
    /// Type of the method result `t` of `machine<args>`, whose declared form names the machine
    /// without its arguments. The machine it returns is in `states`.
    fn method_ty(&self, t: &TypeExpr, machine: &str, args: &[Ty], states: StateSet) -> Ty {
        fn apply(t: &mut Ty, machine: &str, args: &[Ty]) {
            if let Ty::Machine(n, own, _) = t
                && n == machine
                && own.is_empty()
            {
                own.extend_from_slice(args);
            } else {
                t.children(&mut |c| apply(c, machine, args));
            }
        }
        let mut t = self.machine_ty(t, machine, args);
        apply(&mut t, machine, args);
        let result = if let Ty::Option(x) = &mut t { x } else { &mut t };
        let next = match result {
            Ty::Tuple(ts) => ts.first_mut(),
            other => Some(other),
        };
        if let Some(Ty::Machine(_, _, s)) = next {
            *s = states;
        }
        t
    }
    fn sig_ty(&self, t: &TypeExpr) -> Ty {
        self.subst(t, &Scope::new())
    }
    fn enter_type_params(&mut self, params: &[GenericParam], sp: Span) -> Checked<()> {
        self.leave_type_params();
        let bounds = params.iter().filter_map(|p| match p {
            GenericParam::Type { name, abi_bound: Some(b), .. } => Some((name.clone(), b.clone())),
            _ => None,
        });
        self.abi_bounds = Rc::new(bounds.collect());
        for p in params {
            if p.name() == resolve::NAT {
                return Err(resolve::reserved_nat(p.span()));
            }
            if !self.active_type_params.insert(p.name().to_owned()) {
                return Err(LangError::refusal(
                    "duplicate-type-param",
                    sp,
                    format!("duplicate type parameter `{}`", p.name()),
                ));
            }
        }
        self.u.bounds = Rc::new(resolve::nat_bounds(params));
        self.abi_bounds.values().try_for_each(|b| self.check_abi_ref(b, sp))
    }
    /// Refuses the arguments of the written `abi` that do not satisfy its own bounds.
    fn check_abi_ref(&self, abi: &TypeExpr, sp: Span) -> Checked<()> {
        let TypeExpr::Named(n, args) = abi else { return Ok(()) };
        let params = self
            .d
            .abis
            .get(n.as_str())
            .or_else(|| self.d.effects.get(n.as_str()))
            .map_or(&[][..], |h| &h.generic_params);
        if params.len() != args.len() || !has_abi_bound(params) {
            return Ok(());
        }
        let args: Vec<_> = args.iter().map(|a| self.ty(a)).collect();
        self.check_abi_bounds(n, params, &args, &self.abi_bounds, None, sp)
    }
    /// Refuses the arguments of a refinement subject that do not declare the `abi` of a bound. A
    /// refinement calls no rule, so they need not be able to take each call.
    fn check_subject(&self, subject: &TypeExpr, sp: Span) -> Checked<()> {
        let TypeExpr::Named(n, args) = subject else { return Ok(()) };
        let params = self.d.machine_generics.get(n.as_str()).copied().unwrap_or_default();
        let names = GenericParam::names(params);
        for (p, arg) in params.iter().zip(args) {
            let GenericParam::Type { name, abi_bound: Some(bound), .. } = p else { continue };
            let mut bound = bound.clone();
            if resolve::substitute(&mut bound, &names, args).is_ok()
                && !self.d.implements(arg, &bound, &self.abi_bounds)
            {
                return Err(LangError::refusal(
                    "abi-bound-unsatisfied",
                    sp,
                    format!("argument `{arg:?}` of `{n}` does not satisfy the bound of `{name}`"),
                ));
            }
        }
        Ok(())
    }
    fn leave_type_params(&mut self) {
        self.active_type_params.clear();
        self.abi_bounds = Rc::default();
        self.u.bounds = Rc::default();
    }
    /// Refuses the parameter bounds that a `struct`, `enum` or `fn` cannot declare.
    fn check_param_bounds(kind: &str, params: &[GenericParam], abi_bounds: bool) -> Checked<()> {
        for p in params {
            let bound = match p {
                GenericParam::Type { abi_bound: Some(_), .. } if !abi_bounds => "an `abi`",
                GenericParam::RefBound { .. } => "a refinement",
                GenericParam::Type { .. } | GenericParam::ConstNat { .. } => continue,
            };
            return Err(mismatch(
                p.span(),
                format!("parameter `{}` of a `{kind}` cannot have {bound} bound", p.name()),
            ));
        }
        Ok(())
    }
    fn subst(&self, t: &TypeExpr, vars: &Scope) -> Ty {
        use TypeExpr as T;
        let sub = |x: &T| self.subst(x, vars);
        match t {
            T::Unit => Ty::Unit,
            T::Bool => Ty::Bool,
            T::Str => Ty::Str,
            T::Bytes => Ty::Bytes,
            T::U8 | T::U16 | T::U32 | T::U64 | T::I64 | T::Int | T::U256 => {
                Ty::Int(W::from_type(t))
            }
            T::F32 => Ty::Float(super::core_ir::FloatWidth::F32),
            T::F64 => Ty::Float(super::core_ir::FloatWidth::F64),
            T::List(a) => list(sub(a)),
            T::Set(a) => set(sub(a)),
            T::Option(a) => opt(sub(a)),
            T::Result(a, b) => res(sub(a), sub(b)),
            T::Map(a, b) => map(sub(a), sub(b)),
            T::Pool(a) => pool(if let T::Named(n, ts) = &**a {
                Ty::Machine(n.clone(), ts.iter().map(sub).collect(), StateSet::Any)
            } else {
                sub(a)
            }),
            T::Trace(a) => {
                if let T::Named(n, ts) = &**a {
                    Ty::Trace(n.clone(), ts.iter().map(sub).collect(), StateSet::Any)
                } else {
                    list(sub(a))
                }
            }
            T::Tuple(a, b, flat) => tuple(sub(a), sub(b), *flat),
            T::MachineStates(m, states) => match sub(m) {
                Ty::Machine(n, args, _) => {
                    let states = self.state_set(&n, states.iter().cloned());
                    Ty::Machine(n, args, states)
                }
                t => t,
            },
            T::ConstNat(expr) => {
                let t = match expr.terms().first_key_value() {
                    Some((v, 1)) if expr.constant() == 0 && expr.terms().len() == 1 => {
                        vars.get(v).cloned().unwrap_or_else(|| Ty::Param(v.clone()))
                    }
                    _ => NatTerm::from_expr(expr, |v| vars.get(v)).into_ty(),
                };
                if matches!(t, Ty::Nat(_)) {
                    self.has_nat.set(true);
                }
                t
            }
            T::Named(n, ts) => {
                let args = || ts.iter().map(sub).collect();
                if let Some(v) = vars.get(n) {
                    v.clone()
                } else if n == "Cst" && ts.len() == 1 {
                    Ty::Cst(Box::new(sub(&ts[0])))
                } else if let Some(r) = self.d.reprs.types.get(n) {
                    let own = r.params.iter().cloned().zip(ts.iter().map(sub)).collect();
                    self.subst(&r.source, &own)
                } else if self.d.records.contains_key(n.as_str())
                    || n == "Span"
                    || n == "SyntaxArena"
                {
                    Ty::Struct(n.clone(), args())
                } else if self.d.params.contains_key(n.as_str()) {
                    Ty::Enum(n.clone(), args())
                } else if self.d.effects.contains_key(n.as_str()) {
                    Ty::Effect(n.clone())
                } else if self.d.methods.contains_key(&(n, "run")) {
                    Ty::Machine(n.clone(), args(), StateSet::Any)
                } else {
                    Ty::Param(n.clone())
                }
            }
        }
    }
    fn params(&self, ps: &[Param]) -> Scope {
        ps.iter()
            .map(|p| (p.name.clone(), self.ty(&p.ty)))
            .collect()
    }
    fn variables(&mut self, params: &[GenericParam], sp: Span) -> Scope {
        let mut vars = Scope::new();
        for p in params {
            let v = self.u.fresh();
            if let GenericParam::ConstNat { name, min, .. } = p {
                self.nat_obligations.push(NatObligation {
                    span: sp,
                    actual: v.clone(),
                    param: name.clone(),
                    min: *min,
                    bounds: Rc::clone(&self.u.bounds),
                });
            }
            vars.insert(p.name().to_owned(), v);
        }
        vars
    }
    /// Binds the variables `vars` of the parameters `params` of `n` to the arguments written at a
    /// use of `n`, if any.
    fn seed(
        &mut self,
        n: &str,
        params: &[GenericParam],
        vars: &Scope,
        explicit: &[TypeExpr],
        sp: Span,
    ) -> Checked<()> {
        if explicit.is_empty() {
            return Ok(());
        }
        self.validate_generic_args(n, params, explicit, sp)?;
        for (p, t) in params.iter().zip(explicit) {
            let t = self.ty(t);
            self.u.unify(vars[p.name()].clone(), t, sp, "type-mismatch")?;
        }
        Ok(())
    }
    /// [`Self::seed`] for the builtin type `ns`, whose variables start at `first`.
    fn seed_builtin(
        &mut self,
        (ns, op, arity): (&str, &str, usize),
        first: usize,
        explicit: &[TypeExpr],
        sp: Span,
    ) -> Checked<()> {
        if explicit.is_empty() {
            return Ok(());
        }
        let vars = builtin_type_args(ns, op, arity);
        generic_arity(ns, vars.len(), explicit.len(), sp)?;
        for (i, t) in vars.iter().zip(explicit) {
            if ns == "Pool" {
                self.validate_type_expr(&TypeExpr::Pool(Box::new(t.clone())), sp)?;
            } else {
                self.validate_type_expr(t, sp)?;
            }
            let t = self.ty(t);
            self.u.unify(Ty::Var(first + i), t, sp, "type-mismatch")?;
        }
        Ok(())
    }
    /// The `struct` or `enum` type that `n` declares, with a variable for each parameter. The
    /// representation of a machine is only built and matched at the parameters it is declared with.
    fn owner(&mut self, n: &str, sp: Span) -> (Ty, Scope) {
        if let Some(r) = self.d.reprs.types.get(n) {
            return (self.ty(&r.source), Scope::new());
        }
        let ps = self.d.params.get(n).or_else(|| self.d.machine_generics.get(n));
        let ps = ps.copied().unwrap_or_default();
        let vs = self.variables(ps, sp);
        let args = ps.iter().map(|p| vs[p.name()].clone()).collect();
        let t = if self.d.records.contains_key(n) {
            Ty::Struct(n.into(), args)
        } else {
            Ty::Enum(n.into(), args)
        };
        (t, vs)
    }
    fn member_vars(&self, n: &str, ts: &[Ty]) -> Scope {
        self.d
            .params
            .get(n)
            .copied()
            .unwrap_or_default()
            .iter()
            .map(|p| p.name().to_owned())
            .zip(ts.iter().cloned())
            .collect()
    }
    /// Checks the arguments of the generic declaration `n` against its parameters.
    fn validate_generic_args(
        &self,
        n: &str,
        params: &[GenericParam],
        args: &[TypeExpr],
        sp: Span,
    ) -> Checked<()> {
        generic_arity(n, params.len(), args.len(), sp)?;
        params
            .iter()
            .zip(args)
            .try_for_each(|(p, a)| self.validate_generic_arg(n, p, a, sp))?;
        if has_abi_bound(params) {
            let args: Vec<_> = args.iter().map(|a| self.ty(a)).collect();
            let host = if self.d.machines.contains(n) { Some(n) } else { self.host };
            self.check_abi_bounds(n, params, &args, &self.abi_bounds, host, sp)?;
        }
        Ok(())
    }
    /// Refuses the arguments `args` of `n` that do not satisfy the `abi` bounds of `params`.
    ///
    /// `scope` has the bounds of the parameters that `args` may mention. A `host` calls the rules
    /// of its arguments, so its effects must include theirs.
    fn check_abi_bounds(
        &self,
        n: &str,
        params: &[GenericParam],
        args: &[Ty],
        scope: &BTreeMap<String, TypeExpr>,
        host: Option<&str>,
        sp: Span,
    ) -> Checked<()> {
        if self.u.copy {
            return Ok(());
        }
        let names = GenericParam::names(params);
        let written: Vec<_> = args.iter().map(Ty::written).collect();
        for (p, arg) in params.iter().zip(args) {
            let GenericParam::Type { name, abi_bound: Some(bound), .. } = p else {
                continue;
            };
            if has_var(arg) || *arg == Ty::Discarded {
                continue;
            }
            let mut bound = bound.clone();
            // An argument out of range is refused as such.
            if resolve::substitute(&mut bound, &names, &written).is_err() {
                continue;
            }
            let reason = if self.d.implements(&arg.written(), &bound, scope) {
                self.bounded_use_error(arg, &bound, host)
            } else {
                let abi = abi_name(&bound).unwrap_or("?");
                Some(format!("it does not declare `: {abi}` with the same arguments"))
            };
            if let Some(reason) = reason {
                return Err(LangError::refusal(
                    "abi-bound-unsatisfied",
                    sp,
                    format!(
                        "argument `{:?}` of `{n}` does not satisfy the bound of `{name}`: {reason}",
                        arg.written()
                    ),
                ));
            }
        }
        Ok(())
    }
    /// Why code that only knows the `abi` `bound` may not call its rules on a value of type `arg`,
    /// whose machine declares it. Each rule must fire in every state of `arg` and lead back to one.
    fn bounded_use_error(&self, arg: &Ty, bound: &TypeExpr, host: Option<&str>) -> Option<String> {
        let Ty::Machine(m, _, states) = arg else {
            return None;
        };
        if let Some(host) = host
            && let Some(missing) = self.d.hooks_of(m).iter().find(|h| !self.d.hooks_of(host).contains(h))
        {
            return Some(format!("`{host}` does not declare its effect `[{missing}]`"));
        }
        let allowed = self.d.states.get(m.as_str()).map(|all| states.states(all));
        if allowed.as_ref().is_some_and(|s| s.is_empty()) {
            return Some("no state of the machine remains".into());
        }
        let abi = self.d.abis.get(abi_name(bound)?)?;
        let members = abi.rules.iter().map(|r| &r.name).chain(abi.fns.iter().map(|f| &f.name));
        for member in members {
            // A missing member is refused where the machine is declared.
            let Some(rule) = self.d.rules.get(&(m.as_str(), member.as_str())) else {
                continue;
            };
            if super::compose::rule_is_guarded(rule) {
                return Some(format!("rule `{m}::{member}` may not fire"));
            }
            // Every rule of a machine with states has a transition, and none starts in a terminal
            // state.
            let (Some(allowed), Some(trans)) = (&allowed, &rule.state_trans) else {
                continue;
            };
            let from = super::check::state_pat_name(&trans.from);
            if let Some(other) = allowed.iter().find(|s| *s != from) {
                return Some(format!(
                    "rule `{m}::{member}` requires state `{from}`, but the machine may be in `{other}`"
                ));
            }
            let targets = super::compose::call_targets(rule).unwrap_or_default();
            if let Some(to) = targets.iter().find(|s| !allowed.contains(*s)) {
                return Some(format!(
                    "rule `{m}::{member}` leaves the machine in `{to}`, which the argument excludes"
                ));
            }
        }
        None
    }
    fn check_bounded_call(&self, call: BoundedCall<'_>) -> Checked<()> {
        let BoundedCall { callee, params, args, scope, host, span } = call;
        let args: Vec<_> = args.into_iter().map(|t| self.u.resolve(t)).collect();
        self.check_abi_bounds(callee, params, &args, &scope, host, span)
    }
    /// The set `states` of the machine `m`.
    fn state_set(&self, m: &str, states: impl IntoIterator<Item = String>) -> StateSet {
        match self.d.states.get(m) {
            Some(all) => StateSet::new(states.into_iter().collect(), all),
            None => StateSet::Any,
        }
    }
    /// `t`, the type of a pool member, in the states of a pool member: a pool holds no terminal one.
    fn live(&self, t: Ty) -> Ty {
        let Ty::Machine(m, args, StateSet::Any) = t else { return t };
        let live = self.d.variants.get(m.as_str()).copied().unwrap_or_default().iter();
        let live = live.filter(|v| !v.is_terminal).map(|v| v.name.clone());
        let states = self.state_set(&m, live);
        Ty::Machine(m, args, states)
    }
    /// Refuses the value `member` of type `t` that `Pool::spawn` adds to a pool if it is no machine
    /// or may be in a `terminal` state. A program whose state sets were erased already passed the
    /// check of the states.
    fn check_spawn(&self, member: &Expr, t: Ty) -> Checked<()> {
        let (m, states) = match self.u.resolve(t) {
            Ty::Machine(m, _, states) => (m, states),
            Ty::Discarded => return Ok(()),
            t => {
                return Err(LangError::refusal(
                    "unknown-pool-machine",
                    member.span(),
                    format!(
                        "`Pool::spawn` requires a value of a declared machine, found `{:?}`",
                        t.written()
                    ),
                ));
            }
        };
        if !self.d.states.contains_key(m.as_str()) {
            return Ok(());
        }
        let variants = self.d.variants.get(m.as_str()).copied().unwrap_or_default().iter();
        let hit: Vec<&str> = variants
            .filter(|v| v.is_terminal && states.contains(&v.name))
            .map(|v| v.name.as_str())
            .collect();
        if hit.is_empty() {
            return Ok(());
        }
        Err(LangError::refusal(
            "pool-spawn-terminal",
            member.span(),
            format!(
                "`Pool::spawn` into `Pool<{m}>` may insert a member in terminal state {hit:?}; `Pool` members must be non-terminal"
            ),
        ))
    }
    /// The state in which `init` leaves the machine `m`.
    fn initial_states(&self, m: &str) -> StateSet {
        let first = self.d.variants.get(m).and_then(|vs| vs.first());
        first.map_or(StateSet::Any, |v| self.state_set(m, [v.name.clone()]))
    }
    /// The type of the value that an `init` or `run` gives a tape of type `t`. Composition assumes
    /// that a sub-machine whose written type admits every state starts in its first one.
    fn initial_tape(&self, t: Ty) -> Ty {
        match t {
            Ty::Machine(m, args, StateSet::Any) => {
                let states = self.initial_states(&m);
                Ty::Machine(m, args, states)
            }
            t => t,
        }
    }
    /// The states of a machine `m` in `states` after the rule `r` is called on it by name.
    fn states_after(&self, m: &str, r: &RuleDecl, states: &StateSet) -> StateSet {
        super::compose::call_targets(r)
            .map_or_else(|| states.clone(), |targets| self.state_set(m, targets))
    }
    /// The type of a value that has the type `a` or the type `b`, which unify up to state sets.
    /// `a` was resolved before the other value was typed.
    fn join(&self, a: Ty, b: Ty) -> Ty {
        let all = |n: &str| self.d.states.get(n).cloned().unwrap_or_default();
        match (a, b) {
            (Ty::Discarded, _) | (_, Ty::Discarded) => Ty::Discarded,
            (v @ Ty::Var(_), t) | (t, v @ Ty::Var(_)) => match (self.u.initializer(&v), &t) {
                (Some(i), Ty::Machine(n, args, s)) => {
                    Ty::Machine(n.clone(), args.clone(), s.join(&i.states, &all(n)))
                }
                (Some(i), Ty::Trace(n, args, s)) => {
                    Ty::Trace(n.clone(), args.clone(), s.join(&i.states, &all(n)))
                }
                // The variable may stand for a value in any state.
                _ => widened(t),
            },
            (Ty::Machine(n, args, s), Ty::Machine(_, _, t)) => {
                let states = s.join(&t, &all(&n));
                Ty::Machine(n, args, states)
            }
            (Ty::Trace(n, args, s), Ty::Trace(_, _, t)) => {
                let states = s.join(&t, &all(&n));
                Ty::Trace(n, args, states)
            }
            (Ty::Trace(..), t @ Ty::List(_)) | (t @ Ty::List(_), Ty::Trace(..)) => t,
            (Ty::List(a), Ty::List(b)) => list(self.join(*a, *b)),
            (Ty::Option(a), Ty::Option(b)) => opt(self.join(*a, *b)),
            (Ty::Map(k, a), Ty::Map(_, b)) => map(*k, self.join(*a, *b)),
            (Ty::Result(a, x), Ty::Result(b, y)) => res(self.join(*a, *b), self.join(*x, *y)),
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                Ty::Tuple(xs.into_iter().zip(ys).map(|(x, y)| self.join(x, y)).collect())
            }
            (a, _) => a,
        }
    }
    /// The machine type of the variable `v`.
    fn machine_var(&self, v: &str, scope: &Scope) -> Option<(String, Vec<Ty>, StateSet)> {
        if let Ty::Machine(n, args, s) = self.u.resolve(scope.get(v)?.clone()) {
            Some((n, args, s))
        } else {
            None
        }
    }
    /// The states in which a value of the machine `m` may match `p`, and those in which it
    /// certainly does.
    fn pat_states(&self, m: &str, p: &Pat) -> (StateSet, StateSet) {
        let all = self.d.states.get(m).cloned().unwrap_or_default();
        let none = || StateSet::new(BTreeSet::new(), &all);
        match p {
            Pat::Wild(_) | Pat::Var(..) => (StateSet::Any, StateSet::Any),
            Pat::At(_, q, _) => self.pat_states(m, q),
            Pat::Or(a, b, _) => {
                let (a, b) = (self.pat_states(m, a), self.pat_states(m, b));
                (a.0.join(&b.0, &all), a.1.join(&b.1, &all))
            }
            Pat::Ctor { variant, args, .. } => {
                let states = self.state_set(m, [variant.clone()]);
                let total = StatePat::Tuple(variant.clone(), args.clone());
                let total = super::compose::state_pat_payload_is_irrefutable(&total);
                (states.clone(), if total { states } else { none() })
            }
            Pat::CtorStruct { variant, fields, .. } => {
                let states = self.state_set(m, [variant.clone()]);
                let total = StatePat::Struct(variant.clone(), fields.clone());
                let total = super::compose::state_pat_payload_is_irrefutable(&total);
                (states.clone(), if total { states } else { none() })
            }
            _ => (StateSet::Any, none()),
        }
    }
    /// The states that machine variables may be in where `cond` is `true`, and where it is
    /// `false`. `facts` holds before `cond` is evaluated, and the types in `scope` elsewhere.
    fn narrow(&self, cond: &Expr, scope: &Scope, facts: &Facts) -> (Facts, Facts) {
        let both = || (facts.clone(), facts.clone());
        match cond {
            Expr::IsPat { expr, pat, .. } => {
                let Expr::Var(v, _) = &**expr else { return both() };
                let Some((m, _, states)) = self.machine_var(v, scope) else { return both() };
                let Some(all) = self.d.states.get(m.as_str()) else { return both() };
                let states = facts.get(v).unwrap_or(&states);
                let (may, must) = self.pat_states(&m, pat);
                let (mut yes, mut no) = both();
                yes.insert(v.clone(), self.kept(states, &may));
                no.insert(v.clone(), self.kept(states, &StateSet::Any.subtract(&must, all)));
                (yes, no)
            }
            Expr::Unary { op: UnOp::Not, expr, .. } => {
                let (yes, no) = self.narrow(expr, scope, facts);
                (no, yes)
            }
            Expr::Binary { op: BinOp::And, lhs, rhs, .. } => {
                let (left, no) = self.narrow(lhs, scope, facts);
                let (yes, right_no) = self.narrow(rhs, scope, &left);
                (yes, self.join_facts(&no, &right_no, scope))
            }
            Expr::Binary { op: BinOp::Or, lhs, rhs, .. } => {
                let (yes, left) = self.narrow(lhs, scope, facts);
                let (right_yes, no) = self.narrow(rhs, scope, &left);
                (self.join_facts(&yes, &right_yes, scope), no)
            }
            _ => both(),
        }
    }
    /// The states of a value in `states` where a test leaves `admitted`.
    ///
    /// A rule may test for a state that its tape never has where the rule fires. The rule does not
    /// write the states of its tapes, so what follows such a test has the states that it admits,
    /// unless the entry search prunes it: the search needs a result that grows with `states`.
    fn kept(&self, states: &StateSet, admitted: &StateSet) -> StateSet {
        match states.intersect(admitted) {
            StateSet::Exact(none)
                if none.is_empty() && self.context == BodyContext::Rule && !self.prunes =>
            {
                admitted.clone()
            }
            kept => kept,
        }
    }
    /// Marks `scope` as dead code if it binds a value of type `t`, a machine in none of its states.
    fn mark_dead(&self, scope: &mut Scope, t: &Ty) {
        if self.prunes
            && matches!(t, Ty::Machine(_, _, StateSet::Exact(states)) if states.is_empty())
        {
            scope.insert(DEAD.into(), Ty::Unit);
        }
    }
    /// The type `t` of a branch in `scope` as the other branches see it: a branch that no value
    /// reaches adds no state.
    fn reached(&self, scope: &Scope, t: Ty) -> Ty {
        if scope.contains_key(DEAD) { self.stateless(t) } else { t }
    }
    /// `t` with no state in its covariant positions.
    fn stateless(&self, t: Ty) -> Ty {
        let none = |m: &str| self.state_set(m, []);
        let one = |t: Box<Ty>| Box::new(self.stateless(*t));
        match t {
            Ty::Machine(m, args, _) => {
                let states = none(&m);
                Ty::Machine(m, args, states)
            }
            Ty::Trace(m, args, _) => {
                let states = none(&m);
                Ty::Trace(m, args, states)
            }
            Ty::List(t) => Ty::List(one(t)),
            Ty::Option(t) => Ty::Option(one(t)),
            Ty::Map(k, v) => Ty::Map(k, one(v)),
            Ty::Result(a, b) => Ty::Result(one(a), one(b)),
            Ty::Tuple(ts) => Ty::Tuple(ts.into_iter().map(|t| self.stateless(t)).collect()),
            t => t,
        }
    }
    fn join_facts(&self, a: &Facts, b: &Facts, scope: &Scope) -> Facts {
        let mut out = Facts::new();
        for v in a.keys().chain(b.keys()) {
            if let Some((m, _, declared)) = self.machine_var(v, scope)
                && let Some(all) = self.d.states.get(m.as_str())
            {
                let of = |f: &Facts| f.get(v).unwrap_or(&declared).clone();
                out.insert(v.clone(), of(a).join(&of(b), all));
            }
        }
        out
    }
    /// The scopes where the typed condition `cond` is `true` and where it is `false`.
    fn branches<'s>(&self, cond: &Expr, scope: &'s Scope) -> (Cow<'s, Scope>, Cow<'s, Scope>) {
        if self.d.states.is_empty() {
            return (Cow::Borrowed(scope), Cow::Borrowed(scope));
        }
        let apply = |facts: Facts| {
            if facts.is_empty() {
                return Cow::Borrowed(scope);
            }
            let mut out = scope.clone();
            for (v, states) in facts {
                if let Some((n, args, _)) = self.machine_var(&v, scope) {
                    let t = Ty::Machine(n, args, states);
                    self.mark_dead(&mut out, &t);
                    out.insert(v, t);
                }
            }
            Cow::Owned(out)
        };
        let (yes, no) = self.narrow(cond, scope, &Facts::new());
        (apply(yes), apply(no))
    }
    /// The scope of the arm `p` of a `match` on `scrutinee`, whose type is `t`. A machine loses the
    /// states that `p` matches with every payload, so the next arm has the type left in `t`.
    fn arm_scope(&mut self, scrutinee: &Expr, t: &mut Ty, p: &Pat, scope: &Scope) -> Checked<Scope> {
        let mut inner = scope.clone();
        let arm = self.u.resolve(t.clone());
        if let Ty::Machine(m, args, states) = &arm
            && let Some(all) = self.d.states.get(m.as_str())
        {
            let (may, must) = self.pat_states(m, p);
            let matched = Ty::Machine(m.clone(), args.clone(), self.kept(states, &may));
            self.mark_dead(&mut inner, &matched);
            if let Expr::Var(v, _) = scrutinee {
                inner.insert(v.clone(), matched);
            }
            let left = self.kept(states, &StateSet::Any.subtract(&must, all));
            *t = Ty::Machine(m.clone(), args.clone(), left);
        }
        self.bind(p, arm, &mut inner)?;
        Ok(inner)
    }
    /// Types `e`, a branch beside branches of type `prior`, where the context wants `outer`.
    /// Returns the type of the value of any of them. `absent` is `true` when each prior branch is
    /// `Option::None`, which leaves the states of a tape in a rule to the other branches.
    fn branch(
        &mut self,
        e: &'a Expr,
        scope: &Scope,
        outer: Option<&Ty>,
        prior: Option<Ty>,
        absent: bool,
    ) -> Checked<Ty> {
        let Some(prior) = prior else {
            let t = self.expr(e, scope, outer.cloned())?;
            return Ok(self.reached(scope, self.u.resolve(t)));
        };
        let prior = self.u.resolve(prior);
        let outer = outer.map(|t| self.u.resolve(t.clone()));
        let t = self.expr(e, scope, Some(bounded(prior.clone(), outer.as_ref())))?;
        let t = self.reached(scope, self.u.resolve(t));
        let in_rule = self.context == BodyContext::Rule;
        Ok(if !holds_machine(&t) || (in_rule && absent) {
            t
        } else if in_rule && is_none(e) {
            prior
        } else {
            self.join(prior, t)
        })
    }
    /// The generic parameter `p` of a bounded receiver, the result of calling the member `method`
    /// of its `abi` on it, and the parameter types of that member.
    fn abi_method(&self, p: &str, method: &str) -> Option<(Vec<Ty>, Ty)> {
        let TypeExpr::Named(n, args) = self.abi_bounds.get(p)? else {
            return None;
        };
        let abi = self.d.abis.get(n.as_str())?;
        let vars: Scope = abi
            .generic_params
            .iter()
            .map(|p| p.name().to_owned())
            .zip(args.iter().map(|a| self.ty(a)))
            .collect();
        let rule = abi.rules.iter().find(|r| r.name == method);
        let (params, ret) = if let Some(r) = rule {
            (&r.params, r.ret_ty.as_ref())
        } else {
            let f = abi.fns.iter().find(|f| f.name == method)?;
            (&f.params, Some(&f.ret_ty))
        };
        let params = params.iter().map(|p| self.subst(&p.ty, &vars)).collect();
        let next = Ty::Param(p.to_owned());
        let ret = match ret {
            None | Some(TypeExpr::Unit) => next,
            Some(t) => pair(next, self.subst(t, &vars)),
        };
        Some((params, ret))
    }
    /// `true` when `p` is a const parameter that types written here may name.
    fn const_param(&self, p: &str) -> bool {
        self.active_type_params.contains(p) && self.u.bounds.contains_key(p)
    }
    /// The const `Nat` form of the argument `arg`; `None` for a type.
    fn nat_arg(&self, arg: &TypeExpr) -> Option<ConstNatExpr> {
        match arg {
            TypeExpr::ConstNat(e) => Some(e.clone()),
            TypeExpr::Named(p, args) if args.is_empty() && self.const_param(p) => {
                Some(ConstNatExpr::var(p.clone()))
            }
            _ => None,
        }
    }
    /// Checks an argument of the parameter `p` of the generic declaration `n`: its kind, and the
    /// range of a const `Nat`.
    fn validate_generic_arg(
        &self,
        n: &str,
        p: &GenericParam,
        arg: &TypeExpr,
        sp: Span,
    ) -> Checked<()> {
        match (p, self.nat_arg(arg)) {
            (GenericParam::ConstNat { name, min, .. }, Some(e)) => {
                if let Some(v) = e.vars().find(|v| !self.const_param(v)) {
                    return Err(mismatch(
                        sp,
                        if self.active_type_params.contains(v) {
                            format!("type parameter `{v}` is used as a const `Nat`; declare it as `<const {v}: Nat>`")
                        } else {
                            format!("unknown const parameter `{v}`")
                        },
                    ));
                }
                if let Err(e) = resolve::check_nat(&e, name, *min, &self.u.bounds) {
                    self.out_of_range.get_or_init(|| e.at(sp));
                }
                Ok(())
            }
            (GenericParam::ConstNat { name, .. }, None) => {
                let hint = match arg {
                    TypeExpr::Named(t, args)
                        if args.is_empty() && self.active_type_params.contains(t) =>
                    {
                        format!("; declare `{t}` as `<const {t}: Nat>`")
                    }
                    _ => String::new(),
                };
                Err(mismatch(
                    sp,
                    format!("parameter `{name}` of `{n}` is a const `Nat`, found type `{arg:?}`{hint}"),
                ))
            }
            (GenericParam::Type { name, .. } | GenericParam::RefBound { name, .. }, Some(e)) => {
                Err(mismatch(
                    sp,
                    format!(
                        "parameter `{name}` of `{n}` is a type, found const `Nat` `{e}`; declare the parameter of `{n}` as `<const {name}: Nat>` to index it by a number"
                    ),
                ))
            }
            (GenericParam::Type { .. } | GenericParam::RefBound { .. }, None) => {
                self.validate_type_expr(arg, sp)
            }
        }
    }

    fn unapplied_generic(&self, machine: &str, sp: Span) -> Checked<()> {
        match self.d.machine_generics.get(machine) {
            Some(generics) if !generics.is_empty() => Err(mismatch(
                sp,
                format!(
                    "generic machine `{machine}` is used without its {} generic argument(s)",
                    generics.len()
                ),
            )),
            _ => Ok(()),
        }
    }

    /// Checks the machine type `base` restricted to `states`.
    fn validate_state_set(
        &self,
        base: &TypeExpr,
        states: &BTreeSet<String>,
        sp: Span,
    ) -> Checked<()> {
        let machine = match base {
            TypeExpr::Named(n, _)
                if !self.active_type_params.contains(n) && self.d.machines.contains(n.as_str()) =>
            {
                n
            }
            _ => {
                return Err(mismatch(
                    sp,
                    format!("a state set restricts a machine type, found `{base:?}`"),
                ));
            }
        };
        match states.iter().find(|s| self.d.variant(machine, s).is_none()) {
            Some(state) => Err(LangError::refusal(
                "unknown-machine-state",
                sp,
                format!("machine `{machine}` declares no state `{state}`"),
            )),
            None => self.validate_type_expr(base, sp),
        }
    }

    #[expect(clippy::too_many_lines, reason = "exhaustive TypeExpr validation")]
    fn validate_type_expr(&self, t: &TypeExpr, sp: Span) -> Checked<()> {
        use TypeExpr as T;
        match t {
            T::Unit
            | T::Bool
            | T::Str
            | T::Bytes
            | T::U8
            | T::U16
            | T::U32
            | T::U64
            | T::I64
            | T::Int
            | T::U256
            | T::F32
            | T::F64 => Ok(()),
            T::ConstNat(expr) => Err(mismatch(
                sp,
                format!("const `Nat` `{expr}` is used where a type is expected"),
            )),
            T::MachineStates(m, states) => self.validate_state_set(m, states, sp),
            T::List(a) | T::Set(a) | T::Option(a) => self.validate_type_expr(a, sp),
            T::Result(a, b) | T::Map(a, b) | T::Tuple(a, b, _) => {
                self.validate_type_expr(a, sp)?;
                self.validate_type_expr(b, sp)
            }
            T::Pool(a) => {
                if let T::Named(m, args) = a.as_ref()
                    && args.is_empty()
                    && (self.d.methods.contains_key(&(m.as_str(), "run"))
                        || self.d.records.contains_key(pool_repr_name(m).as_str()))
                {
                    self.unapplied_generic(m, sp)
                } else {
                    Err(LangError::refusal(
                        "unknown-pool-machine",
                        sp,
                        format!("`Pool<...>` requires a declared machine, found `{a:?}`"),
                    ))
                }
            }
            T::Trace(a) => {
                if let T::Named(m, args) = a.as_ref()
                    && args.is_empty()
                    && self.d.methods.contains_key(&(m.as_str(), "run"))
                {
                    self.unapplied_generic(m, sp)
                } else {
                    Err(mismatch(
                        sp,
                        format!("`Trace<...>` requires a declared machine, found `{a:?}`"),
                    ))
                }
            }
            T::Named(n, ts) => {
                if self.active_type_params.contains(n) {
                    if !ts.is_empty() {
                        return Err(mismatch(
                            sp,
                            format!("type parameter `{n}` takes no type arguments"),
                        ));
                    }
                    if self.u.bounds.contains_key(n) {
                        return Err(mismatch(
                            sp,
                            format!("const parameter `{n}` is used where a type is expected"),
                        ));
                    }
                    return Ok(());
                }
                if n == "Cst" {
                    if ts.len() != 1 {
                        return Err(mismatch(
                            sp,
                            format!("`Cst` expects 1 type argument, found {}", ts.len()),
                        ));
                    }
                    return self.validate_type_expr(&ts[0], sp);
                }
                if n == "Span" {
                    if !ts.is_empty() {
                        return Err(mismatch(sp, "`Span` takes no type arguments"));
                    }
                    return Ok(());
                }
                if n == "SyntaxArena" {
                    if !ts.is_empty() {
                        return Err(mismatch(sp, "`SyntaxArena` takes no type arguments"));
                    }
                    return Ok(());
                }
                if let Some(params) = self
                    .d
                    .params
                    .get(n.as_str())
                    .or_else(|| self.d.machine_generics.get(n.as_str()))
                {
                    return self.validate_generic_args(n, params, ts, sp);
                }
                if let Some(eff) = self.d.effects.get(n.as_str()) {
                    return self.validate_generic_args(n, &eff.generic_params, ts, sp);
                }
                if self.d.methods.contains_key(&(n.as_str(), "run")) {
                    if !ts.is_empty() {
                        return Err(mismatch(
                            sp,
                            format!("type `{n}` takes no type arguments"),
                        ));
                    }
                    return Ok(());
                }
                Err(mismatch(sp, format!("unknown type `{n}`")))
            }
        }
    }

    fn fn_item(&mut self, f: &'a super::ast::FnDecl) -> Checked<()> {
        self.enter_type_params(&f.generic_params, f.span)?;
        Self::check_param_bounds("fn", &f.generic_params, true)?;
        for p in &f.params {
            self.validate_type_expr(&p.ty, p.span)?;
        }
        self.validate_type_expr(&f.ret_ty, f.span)?;
        let mut scope = self.params(&f.params);
        if let Some(r) = &f.requires {
            self.expr(r, &scope, Some(Ty::Bool))?;
            scope = self.branches(r, &scope).0.into_owned();
        }
        if let Some(d) = &f.decreases {
            let measure = self.expr(d, &scope, None)?;
            self.decreases_measure(measure, d.span())?;
        }
        let ret_ty = self.ty(&f.ret_ty);
        self.current_ret_ty = Some(ret_ty.clone());
        let res = self.expr(&f.body, &scope, Some(ret_ty));
        self.current_ret_ty = None;
        self.leave_type_params();
        res.map(|_| ())
    }

    fn item(&mut self, item: &'a TopItem) -> Checked<()> {
        self.u.copy = !self.d.copies.is_empty()
            && resolve::decl_key(item).is_some_and(|(_, name)| self.d.copies.contains(&name));
        let result = self.item_types(item);
        self.u.copy = false;
        result
    }
    #[expect(clippy::too_many_lines, reason = "exhaustive TopItem checking")]
    fn item_types(&mut self, item: &'a TopItem) -> Checked<()> {
        let empty = Scope::new();
        match item {
            TopItem::Struct(s) => {
                self.enter_type_params(&s.generic_params, s.span)?;
                Self::check_param_bounds("struct", &s.generic_params, false)?;
                for f in &s.fields {
                    self.validate_type_expr(&f.ty, f.span)?;
                }
                self.leave_type_params();
            }
            TopItem::Enum(e) => {
                self.enter_type_params(&e.generic_params, e.span)?;
                Self::check_param_bounds("enum", &e.generic_params, false)?;
                for v in &e.variants {
                    match &v.kind {
                        VariantKind::Unit => {}
                        VariantKind::Tuple(ts) => {
                            for t in ts {
                                self.validate_type_expr(t, v.span)?;
                            }
                        }
                        VariantKind::Struct(fs) => {
                            for f in fs {
                                self.validate_type_expr(&f.ty, f.span)?;
                            }
                        }
                    }
                }
                self.leave_type_params();
            }
            TopItem::TapesGroup { decls, .. } => {
                for d in decls {
                    if let super::ast::TapeDecl::Field { ty, span, .. } = d {
                        self.validate_type_expr(ty, *span)?;
                    }
                }
            }
            TopItem::TokensGroup { entries, .. } => {
                for entry in entries {
                    if let super::ast::TokenGroupEntry::Token(td) = entry
                        && let Some(ty) = &td.ty
                    {
                        self.validate_type_expr(ty, td.span)?;
                        Self::validate_token_value_type(ty, td.span)?;
                    }
                }
            }
            TopItem::Fn(f) => self.fn_item(f)?,
            TopItem::Query(q) => {
                for p in &q.params {
                    self.validate_type_expr(&p.ty, p.span)?;
                }
                self.validate_type_expr(&q.ret_ty, q.span)?;
                let ret_ty = self.ty(&q.ret_ty);
                self.current_ret_ty = Some(ret_ty.clone());
                let res = self.expr(&q.body, &self.params(&q.params), Some(ret_ty));
                self.current_ret_ty = None;
                res?;
            }
            TopItem::Const { ty, value, span, .. } => {
                self.validate_type_expr(ty, *span)?;
                self.expr(value, &empty, Some(self.ty(ty)))?;
            }
            TopItem::Law(l) => self.law_item(l)?,
            TopItem::Effect(h) => {
                self.enter_type_params(&h.generic_params, h.span)?;
                let res = (|| -> Checked<()> {
                    for f in &h.fns {
                        for p in &f.params {
                            self.validate_type_expr(&p.ty, p.span)?;
                        }
                        self.validate_type_expr(&f.ret_ty, f.span)?;
                    }
                    self.effect_scope = Some(&h.name);
                    for l in &h.laws {
                        if let LawBody::ForallVal { params, .. } = &l.body {
                            for p in params {
                                self.validate_type_expr(&p.ty, p.span)?;
                            }
                        }
                        self.law(l)?;
                    }
                    Ok(())
                })();
                self.effect_scope = None;
                self.leave_type_params();
                res?;
            }
            TopItem::Machine(m) => {
                self.enter_type_params(&m.generic_params, m.span)?;
                for iface in &m.ifaces {
                    self.check_abi_ref(iface, m.span)?;
                }
                let res = self.machine(m);
                self.leave_type_params();
                res?;
            }
            TopItem::Mapping(m) => {
                self.validate_type_expr(&m.src_ty, m.span)?;
                self.validate_type_expr(&m.dst_ty, m.span)?;
                for arm in &m.arms {
                    self.bind(&arm.lhs, self.ty(&m.src_ty), &mut Scope::new())?;
                    self.bind(&arm.rhs, self.ty(&m.dst_ty), &mut Scope::new())?;
                }
            }
            TopItem::Grammar(g) => {
                let mut tokens = self.d.scanner_tokens(&g.source);
                if let Some(first) = tokens.next()
                    && tokens.any(|t| t != first)
                {
                    return Err(LangError::refusal(
                        "invalid-scanner-machine",
                        g.span,
                        "scanner token types disagree",
                    ));
                }
                self.check_grammar_decl_body(g, &empty)?;
            }
            TopItem::Abi(h) => {
                self.enter_type_params(&h.generic_params, h.span)?;
                let res = self.abi_signatures(h);
                self.leave_type_params();
                res?;
                for l in &h.laws {
                    self.law_item(l)?;
                }
            }
            TopItem::LawGroup(g) => {
                for l in &g.laws {
                    self.law_item(l)?;
                }
            }
            TopItem::Relation(r) => {
                for p in &r.params {
                    self.validate_type_expr(&p.ty, p.span)?;
                }
            }
            TopItem::Refinement(r) => {
                self.enter_type_params(&r.generic_params, r.span)?;
                self.check_subject(&r.impl_ty, r.span)?;
                self.check_subject(&r.spec_ty, r.span)?;
                let res = [&r.impl_ty, &r.spec_ty].into_iter().try_for_each(|t| {
                    // A machine subject's generic arity is a `refinement-invalid-subject`
                    // refusal of the v2 checker; only its arguments are validated here.
                    match t {
                        TypeExpr::Named(n, args) if self.d.machines.contains(n.as_str()) => self
                            .d
                            .machine_generics
                            .get(n.as_str())
                            .copied()
                            .unwrap_or_default()
                            .iter()
                            .zip(args)
                            .try_for_each(|(p, a)| self.validate_generic_arg(n, p, a, r.span)),
                        _ => self.validate_type_expr(t, r.span),
                    }
                });
                self.leave_type_params();
                res?;
            }
            TopItem::Import { .. } | TopItem::UseLawGroup(_) => {}
        }
        Ok(())
    }
    fn machine(&mut self, m: &'a super::ast::MachineDecl) -> Checked<()> {
        for h in &m.hooks {
            if self
                .d
                .effects
                .get(h.as_str())
                .is_some_and(|e| !e.generic_params.is_empty())
            {
                return Err(LangError::refusal(
                    "generic-effect-in-hook-slot",
                    m.span,
                    format!(
                        "machine `{}` cannot declare generic `effect {h}` in its `[...]` hook capability list; generic effects are only supported as machine-header contracts (`machine {} : {h}<...>`)",
                        m.name, m.name
                    ),
                ));
            }
        }
        if let Some(emits) = &m.emits {
            self.validate_type_expr(emits, m.span)?;
        }
        for mi in &m.items {
            match mi {
                MachineItem::Tapes(ts, _) => {
                    for td in ts {
                        if let super::ast::TapeDecl::Field { ty, span, .. } = td {
                            self.validate_type_expr(ty, *span)?;
                        }
                    }
                }
                MachineItem::States(vs, _) => {
                    for v in vs {
                        match &v.kind {
                            VariantKind::Unit => {}
                            VariantKind::Tuple(ts) => {
                                for t in ts {
                                    self.validate_type_expr(t, v.span)?;
                                }
                            }
                            VariantKind::Struct(fs) => {
                                for f in fs {
                                    self.validate_type_expr(&f.ty, f.span)?;
                                }
                            }
                        }
                    }
                }
                MachineItem::Rule(_) => {}
            }
        }
        let tapes = self
            .d
            .tapes
            .iter()
            .filter(|((name, _), _)| *name == m.name)
            .map(|((_, k), t)| ((*k).into(), self.ty(t)))
            .collect();
        self.context = BodyContext::Rule;
        self.host = Some(&m.name);
        let (entries, stopped) = self.entry_tapes(m, &tapes);
        for mi in &m.items {
            if let MachineItem::Rule(r) = mi {
                for (_, ty) in r.input.iter().chain(&r.extra_inputs) {
                    self.validate_type_expr(ty, r.span)?;
                }
                if let Some(ret) = &r.ret_ty {
                    self.validate_type_expr(ret, r.span)?;
                }
                let entry = entries.get(source_state(r)).unwrap_or(&tapes);
                self.rule(&m.name, r, &tapes, entry)?;
            }
        }
        self.host = None;
        self.context = BodyContext::Exec;
        stopped.map_or(Ok(()), Err)
    }
    /// The types with which the rules from each reachable state of `m` find its tapes, whose written
    /// types are `declared`: the least ones that hold after `init` and that every rule keeps. A rule
    /// from a state that is absent never fires.
    ///
    /// Each step prunes dead code, so the types only grow. A refusal ends the iteration: the rule
    /// that causes it is also refused at every larger type.
    fn entry_tapes(
        &self,
        m: &'a super::ast::MachineDecl,
        declared: &Scope,
    ) -> (BTreeMap<String, Scope>, Option<LangError>) {
        let stateful = |t: &Ty| matches!(t, Ty::Machine(n, ..) if self.d.states.contains_key(n.as_str()));
        if !declared.values().any(stateful) {
            return (BTreeMap::new(), None);
        }
        let first = self.d.variants.get(m.name.as_str()).and_then(|vs| vs.first());
        let initial = declared.iter().map(|(n, t)| (n.clone(), self.initial_tape(t.clone())));
        let mut entries =
            BTreeMap::from([(first.map_or_else(String::new, |v| v.name.clone()), initial.collect())]);
        loop {
            let mut next: BTreeMap<String, Scope> = entries.clone();
            let mut trial = TypeChecker::new(self.resources, self.d, self.relational_laws);
            trial.context = self.context;
            trial.prunes = true;
            trial.host = self.host;
            trial.active_type_params.clone_from(&self.active_type_params);
            trial.abi_bounds = Rc::clone(&self.abi_bounds);
            trial.u.bounds = Rc::clone(&self.u.bounds);
            trial.u.copy = self.u.copy;
            for item in &m.items {
                let MachineItem::Rule(r) = item else { continue };
                let Some(entry) = entries.get(source_state(r)) else { continue };
                let edges = match trial.rule(&m.name, r, declared, entry) {
                    Ok(edges) => edges,
                    Err(e) => return (entries, Some(e)),
                };
                for Edge { targets, tapes } in edges {
                    for target in targets {
                        match next.entry(target) {
                            std::collections::btree_map::Entry::Vacant(slot) => {
                                slot.insert(tapes.clone());
                            }
                            std::collections::btree_map::Entry::Occupied(mut slot) => {
                                for (n, t) in slot.get_mut() {
                                    if let Some(new) = tapes.get(n) {
                                        *t = self.join(t.clone(), new.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if next == entries {
                return (entries, None);
            }
            entries = next;
        }
    }
    fn law_item(&mut self, l: &'a LawDecl) -> Checked<()> {
        if let LawBody::ForallVal { params, .. } = &l.body {
            for p in params {
                self.validate_type_expr(&p.ty, p.span)?;
            }
        }
        self.law(l)
    }
    fn abi_signatures(&self, h: &super::ast::HookDecl) -> Checked<()> {
        for f in &h.fns {
            for p in &f.params {
                self.validate_type_expr(&p.ty, p.span)?;
            }
            self.validate_type_expr(&f.ret_ty, f.span)?;
        }
        for r in &h.rules {
            for p in &r.params {
                self.validate_type_expr(&p.ty, p.span)?;
            }
            if let Some(t) = &r.ret_ty {
                self.validate_type_expr(t, r.span)?;
            }
        }
        Ok(())
    }
    fn check_grammar_decl_body(
        &mut self,
        g: &'a super::ast::GrammarDeclBlock,
        empty: &Scope,
    ) -> Checked<()> {
        let mut tok_types: BTreeMap<&'a str, Ty> = BTreeMap::new();
        let mut visiting: BTreeSet<&'a str> = BTreeSet::new();
        self.collect_token_group_types(&g.source, &mut visiting, &mut tok_types);
        let mut nt_types: BTreeMap<&'a str, Ty> = BTreeMap::new();
        let mut nt_params: BTreeMap<&'a str, Vec<Ty>> = BTreeMap::new();
        self.collect_grammar_sig(&g.items, &mut tok_types, &mut nt_types, &mut nt_params);
        let root_ty = self.named_grammar_ty(&g.ast_ty);
        let gctx = GrammarTypeCtx {
            tok_types,
            nt_types,
            nt_params,
        };
        self.grammar(&g.items, empty, &gctx, &root_ty)
    }
    fn validate_token_value_type(ty: &TypeExpr, span: Span) -> Checked<()> {
        match ty {
            TypeExpr::Unit
            | TypeExpr::Bool
            | TypeExpr::Str
            | TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::I64
            | TypeExpr::Int
            | TypeExpr::U256 => Ok(()),
            _ => Err(LangError::refusal(
                "type-mismatch",
                span,
                format!(
                    "unsupported token value type `{ty:?}` (expected `Str`, `Bool`, `Unit`, or integer width)"
                ),
            )),
        }
    }
    fn named_grammar_ty(&mut self, name: &str) -> Ty {
        match name {
            "Unit" => Ty::Unit,
            "Bool" => Ty::Bool,
            "Str" => Ty::Str,
            "Bytes" => Ty::Bytes,
            "U8" => Ty::Int(W::U8),
            "U16" => Ty::Int(W::U16),
            "U32" => Ty::Int(W::U32),
            "U64" => Ty::Int(W::U64),
            "I64" => Ty::Int(W::I64),
            "Int" => Ty::Int(W::Int),
            "U256" => Ty::Int(W::U256),
            "F32" => Ty::Float(super::core_ir::FloatWidth::F32),
            "F64" => Ty::Float(super::core_ir::FloatWidth::F64),
            _ if self.d.params.contains_key(name) => self.owner(name, Span::default()).0,
            _ => self.ty(&TypeExpr::Named(name.to_owned(), Vec::new())),
        }
    }
    fn collect_token_group_types(
        &self,
        group: &'a str,
        visiting: &mut BTreeSet<&'a str>,
        out: &mut BTreeMap<&'a str, Ty>,
    ) {
        if !visiting.insert(group) {
            return;
        }
        if let Some(entries) = self.d.token_groups.get(group) {
            for entry in *entries {
                match entry {
                    super::ast::TokenGroupEntry::Spread { group: sub, .. } => {
                        self.collect_token_group_types(sub, visiting, out);
                    }
                    super::ast::TokenGroupEntry::Token(td) => {
                        let ty = td.ty.as_ref().map_or(Ty::Str, |t| {
                            if *t == TypeExpr::Unit {
                                Ty::Str
                            } else {
                                self.ty(t)
                            }
                        });
                        out.insert(&td.name, ty);
                    }
                }
            }
        }
    }
    fn collect_grammar_sig(
        &mut self,
        items: &'a [super::ast::GrammarItemDecl],
        tok_types: &mut BTreeMap<&'a str, Ty>,
        nt_types: &mut BTreeMap<&'a str, Ty>,
        nt_params: &mut BTreeMap<&'a str, Vec<Ty>>,
    ) {
        use super::ast::GrammarItemDecl;
        for item in items {
            match item {
                GrammarItemDecl::InlineToken(td) => {
                    let ty = td.ty.as_ref().map_or(Ty::Str, |t| {
                        if *t == TypeExpr::Unit {
                            Ty::Str
                        } else {
                            self.ty(t)
                        }
                    });
                    tok_types.insert(&td.name, ty);
                }
                GrammarItemDecl::NonTermBlock {
                    name,
                    params,
                    ast_ty,
                    items,
                    ..
                } => {
                    nt_types.insert(name, self.named_grammar_ty(ast_ty));
                    nt_params.insert(name, params.iter().map(|p| self.ty(&p.ty)).collect());
                    self.collect_grammar_sig(items, tok_types, nt_types, nt_params);
                }
                GrammarItemDecl::Rule { .. }
                | GrammarItemDecl::Precedence { .. }
                | GrammarItemDecl::Format { .. } => {}
            }
        }
    }
    fn grammar(
        &mut self,
        items: &'a [super::ast::GrammarItemDecl],
        outer: &Scope,
        gctx: &GrammarTypeCtx<'a>,
        cur_nt_ty: &Ty,
    ) -> Checked<()> {
        use super::ast::GrammarItemDecl;
        for item in items {
            let mut scope = outer.clone();
            match item {
                GrammarItemDecl::NonTermBlock {
                    params,
                    ast_ty,
                    items,
                    ..
                } => {
                    for p in params {
                        self.validate_type_expr(&p.ty, p.span)?;
                    }
                    scope.extend(self.params(params));
                    let nt_ty = self.named_grammar_ty(ast_ty);
                    self.grammar(items, &scope, gctx, &nt_ty)?;
                }
                GrammarItemDecl::Rule {
                    items, guard, span, ..
                } => {
                    let _ = self.grammar_rule(
                        items,
                        guard.as_deref(),
                        scope,
                        gctx,
                        cur_nt_ty,
                        *span,
                    )?;
                }
                GrammarItemDecl::InlineToken(td) => {
                    if let Some(ty) = &td.ty {
                        self.validate_type_expr(ty, td.span)?;
                        Self::validate_token_value_type(ty, td.span)?;
                    }
                }
                GrammarItemDecl::Precedence { .. } | GrammarItemDecl::Format { .. } => {}
            }
        }
        Ok(())
    }
    fn grammar_typed_nonterm(
        &mut self,
        nonterm: &str,
        args: &'a [Expr],
        repeat: &super::ast::GrammarRepeat,
        scope: &Scope,
        gctx: &GrammarTypeCtx<'a>,
        sp: Span,
    ) -> Checked<Ty> {
        use super::ast::GrammarRepeat;
        if let Some(param_tys) = gctx.nt_params.get(nonterm) {
            let err_sp = args.first().map_or(sp, Expr::span);
            arity(param_tys.len(), args.len(), err_sp, "ctor-arity-mismatch")?;
            for (x, pty) in args.iter().zip(param_tys) {
                self.expr(x, scope, Some(pty.clone()))?;
            }
        } else {
            for x in args {
                self.expr(x, scope, None)?;
            }
        }
        let base_ty = gctx
            .nt_types
            .get(nonterm)
            .cloned()
            .or_else(|| gctx.tok_types.get(nonterm).cloned())
            .or_else(|| {
                self.d
                    .generated
                    .get(&format!("{nonterm}_encode"))
                    .map(|(dst, _)| self.ty(dst))
            })
            .unwrap_or_else(|| self.u.fresh());
        Ok(match repeat {
            GrammarRepeat::One => base_ty,
            GrammarRepeat::Opt => opt(base_ty),
            GrammarRepeat::Many0
            | GrammarRepeat::Many1
            | GrammarRepeat::Sep0(_)
            | GrammarRepeat::Sep1(_)
            | GrammarRepeat::Sep0Trailing(_)
            | GrammarRepeat::Sep1Trailing(_) => list(base_ty),
        })
    }
    fn grammar_rule(
        &mut self,
        items: &'a [super::ast::GrammarItem],
        guard: Option<&'a Expr>,
        mut scope: Scope,
        gctx: &GrammarTypeCtx<'a>,
        cur_nt_ty: &Ty,
        sp: Span,
    ) -> Checked<Scope> {
        use super::ast::{ByteReadKind, GrammarItem};
        for sym in items {
            match sym {
                GrammarItem::ByteRead {
                    var,
                    kind,
                    len_expr,
                } => {
                    if let Some(x) = len_expr {
                        let expect = self.u.literal();
                        self.expr(x, &scope, Some(expect))?;
                    }
                    let bty = match kind {
                        ByteReadKind::U8 => Ty::Int(W::U8),
                        ByteReadKind::U16Be | ByteReadKind::U16Le => Ty::Int(W::U16),
                        ByteReadKind::U32Be | ByteReadKind::U32Le => Ty::Int(W::U32),
                        ByteReadKind::Take => Ty::Bytes,
                    };
                    scope.insert(var.clone(), bty);
                }
                GrammarItem::TypedNonTerm {
                    var,
                    nonterm,
                    args,
                    repeat,
                } => {
                    let bound_ty =
                        self.grammar_typed_nonterm(nonterm, args, repeat, &scope, gctx, sp)?;
                    scope.insert(var.clone(), bound_ty);
                }
                GrammarItem::NonTerm(n) => {
                    scope.insert(n.clone(), cur_nt_ty.clone());
                }
                GrammarItem::TokCap { tok_name, var } => {
                    let ty = gctx
                        .tok_types
                        .get(tok_name.as_str())
                        .cloned()
                        .unwrap_or_else(|| self.u.fresh());
                    scope.insert(var.clone(), ty);
                }
                GrammarItem::TokVariant {
                    enum_name,
                    variant,
                    vars,
                } => {
                    let field_tys: Option<Vec<Ty>> = match self.d.variant(enum_name, variant) {
                        Some(VariantKind::Tuple(ts))
                            if ts.len() == vars.len()
                                && self
                                    .d
                                    .params
                                    .get(enum_name.as_str())
                                    .is_none_or(|ps| ps.is_empty()) =>
                        {
                            Some(ts.iter().map(|t| self.sig_ty(t)).collect())
                        }
                        _ => None,
                    };
                    for (idx, n) in vars.iter().enumerate() {
                        let ty = field_tys
                            .as_ref()
                            .and_then(|ts| ts.get(idx).cloned())
                            .unwrap_or_else(|| self.u.fresh());
                        scope.insert(n.clone(), ty);
                    }
                }
                GrammarItem::Lit(_) => {}
            }
        }
        if let Some(x) = guard {
            self.expr(x, &scope, Some(Ty::Bool))?;
        }
        Ok(scope)
    }
    /// Type every sealed production of `g` against its token decoder types, nonterminal AST types
    /// and the constructor it builds.
    fn sealed_grammar(&mut self, g: &'a super::stage::StageGrammar) -> Checked<()> {
        use super::ast::GrammarRhs;
        let mut tok_types: BTreeMap<&'a str, Ty> = BTreeMap::new();
        for t in &g.tokens {
            let ty = if t.ty == TypeExpr::Unit {
                Ty::Str
            } else {
                self.sig_ty(&t.ty)
            };
            tok_types.insert(&t.name, ty);
        }
        let mut nt_types: BTreeMap<&'a str, Ty> = BTreeMap::new();
        let mut nt_params: BTreeMap<&'a str, Vec<Ty>> = BTreeMap::new();
        for nt in &g.nonterms {
            nt_types.insert(&nt.name, self.named_grammar_ty(&nt.ast_ty));
            nt_params.insert(&nt.name, nt.params.iter().map(|p| self.ty(&p.ty)).collect());
        }
        let gctx = GrammarTypeCtx {
            tok_types,
            nt_types,
            nt_params,
        };
        for nt in &g.nonterms {
            let cur_nt_ty = self.named_grammar_ty(&nt.ast_ty);
            let params = self.params(&nt.params);
            for rule in &nt.rules {
                let sp = rule.guard.as_ref().map(Expr::span).unwrap_or_default();
                let scope = self.grammar_rule(
                    &rule.items,
                    rule.guard.as_ref(),
                    params.clone(),
                    &gctx,
                    &cur_nt_ty,
                    sp,
                )?;
                match &rule.rhs {
                    GrammarRhs::Ctor {
                        enum_name,
                        variant,
                        args,
                    } => {
                        if let Some(VariantKind::Tuple(ts)) = self.d.variant(enum_name, variant) {
                            arity(ts.len(), args.len(), sp, "ctor-arity-mismatch")?;
                            let (_, vars) = self.owner(enum_name, sp);
                            for (a, t) in args.iter().zip(ts) {
                                if let Some(have) = scope.get(a).cloned() {
                                    let want = self.subst(t, &vars);
                                    self.u.unify(have, want, sp, "type-mismatch")?;
                                }
                            }
                        }
                    }
                    GrammarRhs::BracketVar(v) => {
                        if let Some(have) = scope.get(v).cloned() {
                            let want = self.named_grammar_ty(&nt.ast_ty);
                            self.u.unify(have, want, sp, "type-mismatch")?;
                        }
                    }
                    GrammarRhs::UnitCtor { .. } => {}
                }
            }
        }
        Ok(())
    }
    fn law(&mut self, l: &'a LawDecl) -> Checked<()> {
        let mut scope = Scope::new();
        let body = match &l.body {
            LawBody::Expr(e) => e,
            LawBody::ForallVal { params, body } => {
                scope = self.params(params);
                body
            }
            LawBody::Steps {
                machine,
                explicit_type_args,
                s1,
                s2,
                kind,
                body,
            } => {
                if !self.d.machines.contains(machine.as_str()) {
                    return Err(LangError::refusal(
                        "unknown-law-machine",
                        l.span,
                        format!("law `{}` references unknown machine `{machine}`", l.name),
                    ));
                }
                self.law_domain_args(machine, kind, explicit_type_args, l.span)?;
                let args = self.own_args(machine);
                for n in [s1, s2] {
                    scope.insert(n.clone(), Ty::Step(machine.clone(), args.clone()));
                }
                body
            }
            LawBody::Runs {
                machine,
                explicit_type_args,
                first,
                mid,
                last,
                kind,
                body,
            } => {
                if !self.d.machines.contains(machine.as_str()) {
                    return Err(LangError::refusal(
                        "unknown-law-machine",
                        l.span,
                        format!("law `{}` references unknown machine `{machine}`", l.name),
                    ));
                }
                self.law_domain_args(machine, kind, explicit_type_args, l.span)?;
                let args = self.own_args(machine);
                for n in [first, last] {
                    scope.insert(n.clone(), Ty::Step(machine.clone(), args.clone()));
                }
                if let Some(n) = mid {
                    scope.insert(n.clone(), Ty::Trace(machine.clone(), args, StateSet::Any));
                }
                body
            }
        };
        let outer = Rc::clone(&self.u.bounds);
        if let LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } = &l.body {
            let params = self.d.machine_generics.get(machine.as_str()).copied();
            self.u.bounds = Rc::new(resolve::nat_bounds(params.unwrap_or_default()));
        }
        let mut active: BTreeSet<String> = self.u.bounds.keys().cloned().collect();
        if self.effect_scope.is_some() {
            active.extend(self.active_type_params.iter().cloned());
        }
        let outer_params = std::mem::replace(&mut self.active_type_params, active);
        self.context = BodyContext::Proof;
        let typed = self.expr(body, &scope, Some(Ty::Bool));
        self.context = BodyContext::Exec;
        self.u.bounds = outer;
        self.active_type_params = outer_params;
        typed.map(|_| ())
    }
    /// A law domain ranges over every instance of its machine: Core cannot restrict it to one.
    fn law_domain_args(
        &self,
        machine: &str,
        domain: &str,
        args: &[TypeExpr],
        sp: Span,
    ) -> Checked<()> {
        if args.is_empty() {
            return Ok(());
        }
        if !matches!(domain, "steps" | "runs" | "traces") {
            return Err(LangError::refusal(
                "invalid-law-domain",
                sp,
                format!("`{machine}::{domain}` is not a law domain; use `steps`, `runs` or `traces`"),
            ));
        }
        let params = self.d.machine_generics.get(machine).copied().unwrap_or_default();
        self.validate_generic_args(machine, params, args, sp)?;
        Err(mismatch(
            sp,
            format!("a law domain cannot select the instance of generic machine `{machine}`"),
        ))
    }
    /// The `relation` that a call of `callee` evaluates.
    fn called_relation(&self, callee: &str) -> Option<&'a RelationDecl> {
        let d = self.d;
        if d.functions.contains_key(callee)
            || d.queries.contains_key(callee)
            || d.generated.contains_key(callee)
        {
            return None;
        }
        self.relational_laws
            .get(callee)
            .or_else(|| d.relations.get(callee))
            .copied()
    }
    /// Types the rule `r` of `m`, which finds the tapes with the types `entry`. The written types of
    /// the tapes are `tapes`.
    fn rule(
        &mut self,
        m: &str,
        r: &'a RuleDecl,
        tapes: &Scope,
        entry: &Scope,
    ) -> Checked<Vec<Edge>> {
        let mut scope = entry.clone();
        let stay = BTreeSet::from([source_state(r).to_owned()]);
        let mut edges = Vec::new();
        let mut head = Scope::new();
        if let Some(st) = &r.state_trans {
            let mut bound = Scope::new();
            let vars = self.param_scope();
            self.state_pat(m, &st.from, &vars, &mut bound, st.span)?;
            self.join_head(&mut head, bound, st.span)?;
        }
        for d in &r.diffs {
            if let Some(t) = entry.get(&d.tape) {
                let mut bound = Scope::new();
                self.bind(&d.pat, t.clone(), &mut bound)?;
                if let Ty::Machine(sub, args, states) = t {
                    let states = self.kept(states, &self.pat_states(sub, &d.pat).0);
                    let t = Ty::Machine(sub.clone(), args.clone(), states);
                    self.mark_dead(&mut scope, &t);
                    scope.insert(d.tape.clone(), t);
                }
                self.join_head(&mut head, bound, d.span)?;
            } else {
                return Err(LangError::refusal(
                    "unknown-tape",
                    d.span,
                    format!("unknown tape {}", d.tape),
                ));
            }
        }
        scope.extend(head);
        for (n, t) in r.input.iter().chain(&r.extra_inputs) {
            scope.insert(n.clone(), self.ty(t));
        }
        for clause in &r.where_clauses {
            match clause {
                WhereClause::Let(p, e, span) => {
                    let t = self.expr(e, &scope, None)?;
                    self.bind_clause(p, t, &mut scope, *span)?;
                }
                WhereClause::Requires(e, _) => {
                    self.expr(e, &scope, Some(Ty::Bool))?;
                    scope = self.branches(e, &scope).0.into_owned();
                }
                WhereClause::Emit(e, _) => {
                    self.expr(e, &scope, self.d.events.get(m).map(|t| self.ty(t)))?;
                }
                WhereClause::RequiresElse(e, arm, _) => {
                    self.expr(e, &scope, Some(Ty::Bool))?;
                    let (yes, no) = self.branches(e, &scope);
                    let edge = Edge { targets: stay.clone(), tapes: entry.clone() };
                    edges.push(self.else_arm(m, arm, &no, tapes, edge, r.state_trans.is_some())?);
                    scope = yes.into_owned();
                }
                WhereClause::LetElse(p, e, arm, span) => {
                    self.let_else_top_try = matches!(e, Expr::Try(..));
                    let t = self.expr(e, &scope, None);
                    self.let_else_top_try = false;
                    let t = t?;
                    let edge = Edge { targets: stay.clone(), tapes: entry.clone() };
                    edges.push(self.else_arm(m, arm, &scope, tapes, edge, r.state_trans.is_some())?);
                    self.bind_clause(p, t, &mut scope, *span)?;
                }
            }
        }
        let mut left = entry.clone();
        for d in &r.diffs {
            if let Some(e) = &d.after {
                let t = self.expr(e, &scope, tapes.get(&d.tape).cloned())?;
                self.leave_tape(&mut left, &d.tape, t);
            }
        }
        if let Some(e) = &r.ret_expr {
            self.expr(e, &scope, r.ret_ty.as_ref().map(|t| self.ty(t)))?;
        }
        let mut targets = stay;
        if let Some(st) = &r.state_trans {
            targets = self.state(m, &st.to, &scope, st.span)?;
        } else if scope.contains_key(DEAD) {
            targets.clear();
        }
        edges.push(Edge { targets, tapes: left });
        Ok(edges)
    }
    /// Binds the names of `p`, the pattern of a `let` clause of a rule, in `scope`.
    fn bind_clause(&mut self, p: &Pat, t: Ty, scope: &mut Scope, span: Span) -> Checked<()> {
        let mut bound = Scope::new();
        self.bind(p, t, &mut bound)?;
        for n in bound.keys() {
            if scope.get(n).is_some_and(|old| self.resource(old)) {
                let why = format!("cannot shadow resource {n}");
                return Err(LangError::refusal("linear-shadowing", span, why));
            }
        }
        scope.extend(bound);
        Ok(())
    }
    /// Records in `left` that a rule writes a value of type `t` to `tape`. Only the states of a tape
    /// that is a machine are known more exactly than its written type.
    fn leave_tape(&self, left: &mut Scope, tape: &str, t: Ty) {
        if let (Some(old @ Ty::Machine(..)), t @ Ty::Machine(..)) =
            (left.get_mut(tape), self.u.resolve(t))
        {
            *old = t;
        }
    }
    /// Type an else arm in the rule's left-hand-side scope plus the earlier clauses' binders.
    /// `edge` leaves every tape and the state unchanged; the result has what the arm writes.
    fn else_arm(
        &mut self,
        m: &str,
        arm: &'a ElseArm,
        outer: &Scope,
        tapes: &Scope,
        mut edge: Edge,
        has_state_trans: bool,
    ) -> Checked<Edge> {
        let mut scope = outer.clone();
        for item in &arm.items {
            match item {
                ElseItem::Let(p, e, _) => {
                    let t = self.expr(e, &scope, None)?;
                    let mut bound = Scope::new();
                    self.bind(p, t, &mut bound)?;
                    scope.extend(bound);
                }
                ElseItem::Emit(e, _) => {
                    self.expr(e, &scope, self.d.events.get(m).map(|t| self.ty(t)))?;
                }
                ElseItem::Update(tape, e, sp) => {
                    let Some(t) = tapes.get(tape).cloned() else {
                        return Err(LangError::refusal(
                            "else-arm-unknown-tape",
                            *sp,
                            format!("else arm updates unknown tape `{tape}`"),
                        ));
                    };
                    let t = self.expr(e, &scope, Some(t))?;
                    self.leave_tape(&mut edge.tapes, tape, t);
                }
                ElseItem::Goto(st, sp) => {
                    if !has_state_trans {
                        return Err(mismatch(
                            *sp,
                            "else arm `->` target requires a rule state transition",
                        ));
                    }
                    edge.targets = self.state(m, st, &scope, *sp)?;
                }
            }
        }
        if scope.contains_key(DEAD) {
            edge.targets.clear();
        }
        Ok(edge)
    }
    fn join_head(&mut self, head: &mut Scope, bound: Scope, sp: Span) -> Checked<()> {
        for (n, t) in bound {
            if let Some(prev) = head.get(&n).cloned() {
                self.u.unify(widened(prev), widened(t), sp, "type-mismatch")?;
            } else {
                head.insert(n, t);
            }
        }
        Ok(())
    }
    fn state_pat(
        &mut self,
        m: &str,
        p: &StatePat,
        vars: &Scope,
        scope: &mut Scope,
        sp: Span,
    ) -> Checked<()> {
        match p {
            StatePat::Unit(n) => {
                if let Some(VariantKind::Struct(_) | VariantKind::Tuple(_)) = self.d.variant(m, n) {
                    return Err(mismatch(sp, "missing state pattern payload"));
                }
            }
            StatePat::Tuple(n, ps) => {
                if let Some(VariantKind::Tuple(ts)) = self.d.variant(m, n) {
                    arity(ts.len(), ps.len(), sp, "ctor-arity-mismatch")?;
                    let mut local = Scope::new();
                    for (p, t) in ps.iter().zip(ts) {
                        let mut bound = Scope::new();
                        self.bind(p, self.subst(t, vars), &mut bound)?;
                        self.join_head(&mut local, bound, sp)?;
                    }
                    scope.extend(local);
                } else if self.d.variant(m, n).is_some() {
                    return Err(mismatch(sp, "unexpected state tuple pattern"));
                }
            }
            StatePat::Struct(n, fs) => {
                if let Some(VariantKind::Struct(ds)) = self.d.variant(m, n) {
                    let mut bound = Scope::new();
                    self.pat_fields(fs, ds, vars, &mut bound, sp)?;
                    scope.extend(bound);
                } else if self.d.variant(m, n).is_some() {
                    return Err(mismatch(sp, "unexpected state field pattern"));
                }
            }
        }
        Ok(())
    }
    /// Types `s`, a state of `m`, and returns the states that it can be.
    fn state(
        &mut self,
        m: &str,
        s: &'a StateExpr,
        scope: &Scope,
        sp: Span,
    ) -> Checked<BTreeSet<String>> {
        let mut targets = BTreeSet::new();
        match s {
            StateExpr::Unit(n) | StateExpr::Tuple(n, _) | StateExpr::Struct(n, _)
                if !scope.contains_key(DEAD) =>
            {
                targets.insert(n.clone());
            }
            _ => {}
        }
        match s {
            StateExpr::Unit(n) => {
                if let Some(VariantKind::Struct(_) | VariantKind::Tuple(_)) = self.d.variant(m, n) {
                    return Err(mismatch(sp, "missing state payload"));
                }
            }
            StateExpr::Tuple(n, es) => {
                if let Some(VariantKind::Tuple(ts)) = self.d.variant(m, n) {
                    arity(ts.len(), es.len(), sp, "ctor-arity-mismatch")?;
                    for (e, t) in es.iter().zip(ts) {
                        self.expr(e, scope, Some(self.ty(t)))?;
                    }
                } else if self.d.variant(m, n).is_some() {
                    return Err(mismatch(sp, "unexpected state tuple"));
                }
            }
            StateExpr::Struct(n, fs) => {
                if let Some(VariantKind::Struct(ds)) = self.d.variant(m, n) {
                    self.fields(fs, ds, scope, &Scope::new(), sp, true)?;
                } else if self.d.variant(m, n).is_some() {
                    return Err(mismatch(sp, "unexpected state fields"));
                }
            }
            StateExpr::Match { scrutinee, arms } => {
                let mut t = self.expr(scrutinee, scope, None)?;
                let mut rows = vec![];
                for (p, st) in arms {
                    self.uncertain = false;
                    let inner = self.arm_scope(scrutinee, &mut t, p, scope)?;
                    if !self.uncertain {
                        rows.push(p);
                    }
                    targets.append(&mut self.state(m, st, &inner, sp)?);
                }
                self.matches.push((scrutinee.span(), scrutinee, rows));
            }
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                self.expr(cond, scope, Some(Ty::Bool))?;
                let (yes, no) = self.branches(cond, scope);
                targets.append(&mut self.state(m, then_st, &yes, sp)?);
                targets.append(&mut self.state(m, else_st, &no, sp)?);
            }
        }
        Ok(targets)
    }
    fn resource(&self, t: &Ty) -> bool {
        super::compose::type_linearity(&self.u.resolve(t.clone()).surface(), self.resources)
            != super::ast::Linearity::Copyable
    }
    fn bind(&mut self, p: &Pat, t: Ty, scope: &mut Scope) -> Checked<()> {
        let mut bindings = Scope::new();
        self.pat(p, t, &mut bindings)?;
        for (n, t) in bindings {
            self.table.bindings.insert((pat_id(p), n.clone()), t.clone());
            self.mark_dead(scope, &t);
            scope.insert(n, t);
        }
        Ok(())
    }
    fn name(&mut self, scope: &mut Scope, n: &str, t: Ty, sp: Span) -> Checked<()> {
        if let Some(prev) = scope.insert(n.into(), t.clone()) {
            self.u.unify(widened(prev), widened(t), sp, "invalid-ctor-pattern")?;
        }
        Ok(())
    }
    fn pat_fields(
        &mut self,
        fs: &[FieldPat],
        ds: &[FieldDecl],
        vars: &Scope,
        out: &mut Scope,
        sp: Span,
    ) -> Checked<()> {
        for f in fs {
            let (FieldPat::Named(n, _) | FieldPat::Shorthand(n)) = f else {
                continue;
            };
            let Some(d) = ds.iter().find(|d| d.name == *n) else {
                return Err(LangError::refusal(
                    "unknown-struct-field",
                    sp,
                    format!("unknown field {n}"),
                ));
            };
            let t = self.subst(&d.ty, vars);
            if let FieldPat::Named(_, p) = f {
                self.pat(p, t, out)?;
            } else {
                self.name(out, n, t, sp)?;
            }
        }
        Ok(())
    }
    #[expect(
        clippy::large_stack_frames,
        clippy::too_many_lines,
        reason = "exhaustive pattern typing"
    )]
    fn pat(&mut self, p: &Pat, t: Ty, out: &mut Scope) -> Checked<()> {
        let t = self.u.resolve(t);
        let code = "invalid-ctor-pattern";
        self.table.patterns.insert(pat_id(p), t.clone());
        if (t == Ty::Discarded || matches!(t, Ty::Var(i) if !self.u.numbers.contains(&i)))
            && !matches!(p, Pat::Wild(_) | Pat::Var(..) | Pat::At(..) | Pat::Or(..))
        {
            self.uncertain = true;
        }
        match p {
            Pat::Neg(inner, _) => {
                let d = super::desugar::desugar_pat(p);
                if matches!(d, Pat::Neg(..)) {
                    self.pat(inner, t, out)?;
                } else {
                    self.pat(&d, t, out)?;
                }
            }
            Pat::TupleList(..) => {
                let d = super::desugar::desugar_pat(p);
                self.pat(&d, t, out)?;
            }
            Pat::Wild(_) => {}
            Pat::Var(n, sp) => self.name(out, n, t, *sp)?,
            Pat::At(n, q, sp) => {
                if self.resource(&t) {
                    return Err(LangError::refusal(
                        "linear-at-alias",
                        *sp,
                        format!("cannot alias resource as {n}"),
                    ));
                }
                let whole = match &t {
                    Ty::Machine(m, args, s) => {
                        Ty::Machine(m.clone(), args.clone(), self.kept(s, &self.pat_states(m, q).0))
                    }
                    _ => t.clone(),
                };
                self.name(out, n, whole, *sp)?;
                self.pat(q, t, out)?;
            }
            Pat::Or(a, b, span) => {
                let mut left = Scope::new();
                let mut right = Scope::new();
                self.pat(a, t.clone(), &mut left)?;
                self.pat(b, t, &mut right)?;
                if left.keys().ne(right.keys()) {
                    return Err(LangError::refusal(
                        "or-pat-binder-mismatch",
                        *span,
                        "both alternatives must bind the same names",
                    ));
                }
                for ((n, a), b) in left.into_iter().zip(right.into_values()) {
                    self.u.unify(widened(a.clone()), widened(b.clone()), *span, code)?;
                    let ty = self.join(self.u.resolve(a), self.u.resolve(b));
                    self.name(out, &n, ty, *span)?;
                }
            }
            Pat::Float(raw, sp) => {
                let want = super::core_ir::FloatWidth::from_literal_suffix(raw)
                    .map_or_else(|| self.u.float_literal(), Ty::Float);
                self.u.unify(t, want, *sp, code)?;
            }
            Pat::Int(_, sp) | Pat::BigInt(_, sp) => {
                let numeric = self.u.literal();
                let ty = self.u.unify(t, numeric, *sp, code)?;
                match p {
                    Pat::Int(n, _) => self.numeric_patterns.push((ty, *sp, (*n).into())),
                    Pat::BigInt(n, _) => self.numeric_patterns.push((
                        ty,
                        *sp,
                        n.parse().map_err(|()| mismatch(*sp, "invalid integer"))?,
                    )),
                    _ => {}
                }
            }
            Pat::Bits(bs, sp) => {
                let numeric = self.u.literal();
                let ty = self.u.unify(t, numeric, *sp, code)?;
                check_bit_fields(bs, &self.u.resolve(ty), *sp)?;
                for b in bs {
                    if let BitField::Var {
                        name,
                        width,
                        span,
                    } = b
                    {
                        self.name(out, name, Ty::Int(W::for_bit_width(*width)), *span)?;
                    }
                }
            }
            Pat::Str(_, sp) => {
                self.u.unify(t, Ty::Str, *sp, code)?;
            }
            Pat::Bool(_, sp) => {
                self.u.unify(t, Ty::Bool, *sp, code)?;
            }
            Pat::None(sp) | Pat::Some(_, sp) => {
                let a = if let Ty::Option(a) = t {
                    *a
                } else {
                    let a = self.u.fresh();
                    self.u.unify(t, opt(a.clone()), *sp, code)?;
                    a
                };
                if let Pat::Some(q, _) = p {
                    self.pat(q, a, out)?;
                }
            }
            Pat::Ok(q, sp) | Pat::Err(q, sp) => {
                let (a, b) = if let Ty::Result(a, b) = t {
                    (*a, *b)
                } else {
                    let (a, b) = (self.u.fresh(), self.u.fresh());
                    self.u.unify(t, res(a.clone(), b.clone()), *sp, code)?;
                    (a, b)
                };
                self.pat(q, if matches!(p, Pat::Ok(..)) { a } else { b }, out)?;
            }
            Pat::Tuple(a, b, flat, sp) => {
                let flat = *flat;
                let (x, y) = match t {
                    Ty::Tuple(mut ts) if (ts.len() > 2) == flat && ts.len() >= 2 => {
                        let x = ts.remove(0);
                        (x, if flat { Ty::Tuple(ts) } else { ts.remove(0) })
                    }
                    Ty::Var(i) if !self.u.numbers.contains(&i) => {
                        let x = self.u.fresh();
                        let y = self.u.fresh();
                        self.u.unify(t, pair(x.clone(), y.clone()), *sp, code)?;
                        (x, y)
                    }
                    _ => {
                        return Err(LangError::refusal(
                            "tuple-arity-mismatch",
                            *sp,
                            "tuple pattern has wrong arity",
                        ));
                    }
                };
                self.pat(a, x, out)?;
                self.pat(b, y, out)?;
            }
            Pat::ListEmpty(sp) | Pat::ListSingle(_, sp) | Pat::ListCons { span: sp, .. } => {
                let elem = match &t {
                    Ty::Trace(n, args, _) => Ty::Step(n.clone(), args.clone()),
                    Ty::List(a) => (**a).clone(),
                    _ => {
                        let a = self.u.fresh();
                        self.u.unify(t.clone(), list(a.clone()), *sp, code)?;
                        a
                    }
                };
                if let Pat::ListSingle(q, _) = p {
                    self.pat(q, elem, out)?;
                } else if let Pat::ListCons { head, tail, .. } = p {
                    self.pat(head, elem, out)?;
                    self.pat(tail, t, out)?;
                }
            }
            Pat::Struct { name, fields, span } => {
                if let Ty::Tapes(m, args) = &t
                    && name.is_none()
                {
                    for f in fields {
                        let (FieldPat::Named(n, _) | FieldPat::Shorthand(n)) = f else {
                            continue;
                        };
                        let ty = self.d.tapes.get(&(m, n)).ok_or_else(|| {
                            LangError::refusal(
                                "unknown-struct-field",
                                *span,
                                format!("unknown tape {n}"),
                            )
                        })?;
                        let ty = self.machine_ty(ty, m, args);
                        if let FieldPat::Named(_, q) = f {
                            self.pat(q, ty, out)?;
                        } else {
                            self.name(out, n, ty, *span)?;
                        }
                    }
                    return Ok(());
                }
                let repr;
                let n = name.as_deref().or(match &t {
                    Ty::Struct(n, _) => Some(n.as_str()),
                    Ty::Machine(m, args, _) => {
                        repr = machine_repr(m, args);
                        Some(repr.as_str())
                    }
                    _ => None,
                });
                let invalid = || {
                    LangError::refusal("unknown-struct-pattern", *span, "invalid record pattern")
                };
                let Some(n) = n else { return Err(invalid()) };
                let ds = self.d.records.get(n).ok_or_else(invalid)?;
                let (owner, vars) = self.owner(n, *span);
                self.u.unify(t, owner, *span, "unknown-struct-pattern")?;
                self.pat_fields(fields, ds, &vars, out, *span)?;
            }
            Pat::Ctor {
                enum_name: n,
                variant: v,
                span: sp,
                ..
            }
            | Pat::CtorStruct {
                enum_name: n,
                variant: v,
                span: sp,
                ..
            } => {
                let vars = match &t {
                    Ty::Machine(m, args, _) if m == n => self.machine_vars(n, args),
                    _ => {
                        let (owner, vars) = self.owner(n, *sp);
                        self.u.unify(t, owner, *sp, code)?;
                        vars
                    }
                };
                let invalid =
                    || LangError::refusal(code, *sp, format!("invalid pattern for {n}::{v}"));
                let kind = self.d.variant(n, v).ok_or_else(invalid)?;
                if let Pat::Ctor { args, .. } = p {
                    let ts = match kind {
                        VariantKind::Tuple(ts) => ts.as_slice(),
                        VariantKind::Unit => &[],
                        VariantKind::Struct(_) => return Err(invalid()),
                    };
                    arity(ts.len(), args.len(), *sp, "ctor-arity-mismatch")?;
                    for (q, ty) in args.iter().zip(ts) {
                        self.pat(q, self.subst(ty, &vars), out)?;
                    }
                } else if let (Pat::CtorStruct { fields, .. }, VariantKind::Struct(ds)) = (p, kind)
                {
                    self.pat_fields(fields, ds, &vars, out, *sp)?;
                } else {
                    return Err(invalid());
                }
            }
        }
        Ok(())
    }
    fn fields(
        &mut self,
        fs: &'a [(String, Expr)],
        ds: &[FieldDecl],
        scope: &Scope,
        vars: &Scope,
        sp: Span,
        complete: bool,
    ) -> Checked<()> {
        let mut seen = BTreeSet::new();
        for (n, e) in fs {
            let Some(d) = ds.iter().find(|d| d.name == *n) else {
                return Err(LangError::refusal(
                    "unknown-struct-field",
                    sp,
                    format!("unknown field {n}"),
                ));
            };
            if !seen.insert(n) {
                return Err(mismatch(sp, format!("duplicate field {n}")));
            }
            self.expr(e, scope, Some(self.subst(&d.ty, vars)))?;
        }
        if complete && seen.len() != ds.len() {
            return Err(mismatch(sp, "missing field"));
        }
        Ok(())
    }
    fn lookup(&self, n: &str, scope: &Scope, sp: Span) -> Checked<Ty> {
        scope
            .get(n)
            .cloned()
            .or_else(|| self.u.bounds.contains_key(n).then_some(Ty::Int(W::Int)))
            .or_else(|| self.d.constants.get(n).map(|t| self.ty(t)))
            .ok_or_else(|| mismatch(sp, format!("unknown variable {n}")))
    }
    fn field(&mut self, t: Ty, n: &str, sp: Span) -> Checked<Ty> {
        let unknown =
            || LangError::refusal("unknown-struct-field", sp, format!("unknown field {n}"));
        Ok(match t {
            Ty::Tuple(ts) => n
                .parse::<usize>()
                .ok()
                .and_then(|i| ts.get(i).cloned())
                .ok_or_else(|| {
                    LangError::refusal("tuple-index-out-of-bounds", sp, "invalid tuple field")
                })?,
            Ty::Trace(m, args, _) if matches!(n, "first" | "last") => Ty::Step(m, args),
            Ty::List(x) if matches!(n, "first" | "last") => *x,
            Ty::Step(m, args) if n == "tapes" => Ty::Tapes(m, args),
            Ty::Step(m, args) if n == "state" => {
                if self.d.variants.get(m.as_str()).is_none_or(|vs| vs.is_empty()) {
                    Ty::Unit
                } else {
                    Ty::Enum(m, args)
                }
            }
            Ty::Step(m, args) if n == "event" => opt(match self.d.events.get(m.as_str()) {
                Some(t) => self.machine_ty(t, &m, &args),
                None => self.u.fresh(),
            }),
            // The members of a representation that are not tapes.
            Ty::Machine(m, args, _) if !self.d.tapes.contains_key(&(m.as_str(), n)) => {
                self.repr_field(&machine_repr(&m, &args), n).ok_or_else(unknown)?
            }
            Ty::Pool(x) => {
                let Ty::Machine(m, args, _) = *x else { return Err(unknown()) };
                let repr = pool_repr_name(&instance_name(&m, &args));
                self.repr_field(&repr, n).ok_or_else(unknown)?
            }
            Ty::Tapes(m, args) | Ty::Machine(m, args, _) => {
                let t = self
                    .d
                    .tapes
                    .get(&(m.as_str(), n))
                    .copied()
                    .ok_or_else(unknown)?;
                self.machine_ty(t, &m, &args)
            }
            Ty::Cst(x) if n == "ast" => *x,
            Ty::Cst(_) if n == "text" => Ty::Str,
            Ty::Cst(_) if n == "span" => Ty::Struct("Span".into(), vec![]),
            Ty::Struct(s, _)
                if s == "Span"
                    && !self.d.records.contains_key("Span")
                    && matches!(n, "start" | "end" | "line" | "col") =>
            {
                Ty::Int(W::U64)
            }
            Ty::Struct(s, ts) => {
                let ds = self.d.records.get(s.as_str()).ok_or_else(unknown)?;
                let d = ds.iter().find(|d| d.name == n).ok_or_else(unknown)?;
                self.subst(&d.ty, &self.member_vars(&s, &ts))
            }
            _ => return Err(unknown()),
        })
    }
    /// Type of the field `n` of the representation `repr`.
    fn repr_field(&self, repr: &str, n: &str) -> Option<Ty> {
        self.d.reprs.types.get(repr)?;
        let ds = self.d.records.get(repr)?;
        ds.iter().find(|d| d.name == n).map(|d| self.ty(&d.ty))
    }
    fn effect(&self, n: &str, op: &str) -> Option<Ty> {
        let f = self.d.effects.get(n)?.fns.iter().find(|f| f.name == op)?;
        Some(fun(
            f.params.iter().map(|p| self.ty(&p.ty)).collect(),
            self.ty(&f.ret_ty),
        ))
    }
    fn hooks(&mut self, hooks: &'a [HookBind], scope: &Scope) -> Checked<()> {
        for h in hooks {
            if self
                .d
                .effects
                .get(h.hook.as_str())
                .is_some_and(|e| !e.generic_params.is_empty())
            {
                return Err(LangError::refusal(
                    "generic-effect-call-unsupported",
                    h.span,
                    format!(
                        "cannot bind hook `{}.{}` on generic `effect {}`; generic effects are only supported as machine-header contracts",
                        h.hook, h.op, h.hook
                    ),
                ));
            }
            let t = self.apply(self.effect(&h.hook, &h.op), &h.args, scope, None, h.span)?;
            self.expr(&h.result, scope, Some(t))?;
        }
        Ok(())
    }
    fn apply(
        &mut self,
        sig: Option<Ty>,
        args: &'a [Expr],
        scope: &Scope,
        expected: Option<Ty>,
        sp: Span,
    ) -> Checked<Ty> {
        self.apply_args(sig, args, scope, expected, sp, false)
    }
    /// [`Self::apply`] for a call that adds its last argument to a pool if `spawns` is `true`.
    fn apply_args(
        &mut self,
        sig: Option<Ty>,
        args: &'a [Expr],
        scope: &Scope,
        expected: Option<Ty>,
        sp: Span,
        spawns: bool,
    ) -> Checked<Ty> {
        let Some(Ty::Fn(ps, r)) = sig else {
            self.unresolved
                .get_or_insert_with(|| mismatch(sp, "unknown operation"));
            for arg in args {
                self.expr(arg, scope, None)?;
            }
            return Ok(Ty::Discarded);
        };
        if ps.len() != args.len() {
            return Err(LangError::refusal(
                "ctor-arity-mismatch",
                sp,
                format!("expected {} arguments, found {}", ps.len(), args.len()),
            ));
        }
        if let Some(t) = expected {
            self.u.unify(*r.clone(), t, sp, "type-mismatch")?;
        }
        // `Pool::map_step` gives its callback the members, and no pool holds a terminal one.
        let of_members = matches!(ps.first(), Some(Ty::Pool(_)));
        for (i, (e, mut t)) in args.iter().zip(ps).enumerate() {
            if spawns && i + 1 == args.len() {
                let want = self.u.resolve(t);
                let mut own = self.synth(e, scope, Some(want.clone()))?;
                // The member of a pool is a machine, never the trace of one.
                if let Some(init) = self.u.initializer(&self.u.resolve(own.clone())) {
                    let (m, args) = (init.machine.clone(), init.args.clone());
                    let member = Ty::Machine(m, args, init.states.clone());
                    own = self.u.unify(own, member, sp, "type-mismatch")?;
                }
                self.settle(e, own.clone(), Some(want))?;
                self.check_spawn(e, own)?;
                continue;
            }
            if of_members && let Ty::Fn(params, _) = &mut t {
                for p in params {
                    *p = self.live(self.u.resolve(p.clone()));
                }
            }
            self.expr(e, scope, Some(t))?;
        }
        Ok(self.u.resolve(*r))
    }
    fn qualified(
        &mut self,
        n: &str,
        op: &str,
        len: usize,
        explicit: &[TypeExpr],
        sp: Span,
    ) -> Checked<Option<Ty>> {
        let constructor = if explicit.is_empty() {
            None
        } else {
            constructor_signature(n, op)
        };
        if let Some(t) = constructor.or_else(|| signature(n, op, len)) {
            // Unsupported callbacks retain their signatures solely for higher-priority
            // linearity and pattern diagnostics during check_recovering.
            if matches!(
                (n, op),
                ("List", "flat_map" | "all" | "any" | "find" | "sort_by")
                    | ("Option" | "Result", "map" | "and_then")
            ) {
                self.unresolved.get_or_insert_with(|| {
                    mismatch(sp, format!("unsupported operation {n}::{op}"))
                });
            }
            let first = self.u.vars.len();
            let t = self.u.instantiate(t);
            self.seed_builtin((n, op, len), first, explicit, sp)?;
            return Ok(Some(t));
        }
        if let Some(eff) = self.d.effects.get(n) {
            if !eff.generic_params.is_empty() {
                return Err(LangError::refusal(
                    "generic-effect-call-unsupported",
                    sp,
                    format!(
                        "cannot call `{n}::{op}` directly on generic `effect {n}`; generic effects are only supported as machine-header contracts (`machine M : {n}<...>`)"
                    ),
                ));
            }
            if let Some(t) = self.effect(n, op) {
                generic_arity(n, 0, explicit.len(), sp)?;
                return Ok(Some(t));
            }
        }
        if let Some(k) = self.d.variant(n, op) {
            let params = self.d.params.get(n).copied().unwrap_or_default();
            let (r, vars) = self.owner(n, sp);
            self.seed(n, params, &vars, explicit, sp)?;
            let args = match k {
                VariantKind::Unit => vec![],
                VariantKind::Tuple(ts) => ts.iter().map(|t| self.subst(t, &vars)).collect(),
                VariantKind::Struct(_) => return Err(mismatch(sp, "expected named fields")),
            };
            return Ok(Some(fun(args, r)));
        }
        if self.d.params.contains_key(n) {
            return Err(mismatch(sp, format!("unknown variant {n}::{op}")));
        }
        let scalar = width(n).is_some() || super::core_ir::FloatWidth::from_namespace(n).is_some();
        if scalar {
            generic_arity(n, 0, explicit.len(), sp)?;
        }
        if width(n).is_some_and(|w| !w.supports_fixed_width_bits())
            && super::builtin::FIXED_WIDTH_BIT_OPS.contains(&op)
        {
            return Err(LangError::refusal(
                "builtin-width-unsupported",
                sp,
                format!(
                    "`{n}::{op}` is defined only on the fixed-width types U8, U16, U32, U64 and U256"
                ),
            ));
        }
        if scalar {
            return Err(LangError::refusal(
                "unknown-width-op",
                sp,
                format!("unknown operation {n}::{op}"),
            ));
        }
        self.unresolved
            .get_or_insert_with(|| mismatch(sp, format!("unknown operation {n}::{op}")));
        Ok(None)
    }
    /// Signature of the generic function call `id`, whose arguments are recorded.
    fn generic_call(
        &mut self,
        f: &'a super::ast::FnDecl,
        id: NodeId,
        explicit: &[TypeExpr],
        sp: Span,
    ) -> Checked<Ty> {
        let vars = self.variables(&f.generic_params, sp);
        self.seed(&f.name, &f.generic_params, &vars, explicit, sp)?;
        if !f.generic_params.is_empty() {
            let args: Vec<_> = f.generic_params.iter().map(|p| vars[p.name()].clone()).collect();
            if has_abi_bound(&f.generic_params) && !self.u.copy {
                self.bounded_calls.push(BoundedCall {
                    callee: &f.name,
                    params: &f.generic_params,
                    args: args.clone(),
                    scope: Rc::clone(&self.abi_bounds),
                    host: self.host,
                    span: sp,
                });
            }
            self.generic_calls.push((id, &f.generic_params, args));
        }
        Ok(fun(
            f.params.iter().map(|p| self.subst(&p.ty, &vars)).collect(),
            self.subst(&f.ret_ty, &vars),
        ))
    }
    /// Makes a machine of every `init` that the call `id` passes for a parameter with an `abi`
    /// bound: a trace has no `abi`.
    fn initialize_bounded(&mut self, id: NodeId) -> Checked<()> {
        let Some((call, params, args)) = self.generic_calls.last() else {
            return Ok(());
        };
        if *call != id || !has_abi_bound(params) {
            return Ok(());
        }
        let args: Vec<_> = params
            .iter()
            .zip(args)
            .filter(|(p, _)| matches!(p, GenericParam::Type { abi_bound: Some(_), .. }))
            .map(|(_, t)| self.u.resolve(t.clone()))
            .collect();
        for t in args {
            if let Ty::Var(i) = t
                && let Some(init) = self.u.initializer(&t)
            {
                let machine =
                    Ty::Machine(init.machine.clone(), init.args.clone(), init.initial.clone());
                self.u.bind(i, machine)?;
            }
        }
        Ok(())
    }
    /// Arguments of the `abi` `name` that values of type `t` declare.
    fn declared_abi_args(&self, t: &Ty, name: &str) -> Option<Vec<Ty>> {
        match t {
            Ty::Machine(m, args, _) => {
                let vars = self.machine_vars(m, args);
                self.d.machine_ifaces.get(m.as_str())?.iter().find_map(|iface| match iface {
                    TypeExpr::Named(n, iargs) if n == name => {
                        Some(iargs.iter().map(|a| self.subst(a, &vars)).collect())
                    }
                    _ => None,
                })
            }
            Ty::Param(p) => {
                let vars = self.param_scope();
                match self.abi_bounds.get(p)? {
                    TypeExpr::Named(n, args) if n == name => {
                        Some(args.iter().map(|a| self.subst(a, &vars)).collect())
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
    /// Gives the generic arguments that the bounds of the call `id` mention the state sets that the
    /// `abi` of the bounded argument has. An `abi` is invariant in its arguments, but the values of
    /// `args`, passed for parameters of the types `params`, solve them to every state.
    fn fit_bounds(&mut self, id: NodeId, args: &[Expr], params: &[Ty]) {
        let Some((_, generics, solved)) = self.generic_calls.iter().rfind(|c| c.0 == id) else {
            return;
        };
        let vars: Scope =
            generics.iter().map(|p| p.name().to_owned()).zip(solved.iter().cloned()).collect();
        let mut found = Vec::new();
        for (p, t) in generics.iter().zip(solved) {
            if let GenericParam::Type { abi_bound: Some(TypeExpr::Named(abi, wanted)), .. } = p
                && let Some(declared) = self.declared_abi_args(&self.u.resolve(t.clone()), abi)
            {
                for (w, mut t) in wanted.iter().zip(declared) {
                    holes(&mut self.subst(w, &vars), &mut t, &mut found);
                }
            }
        }
        for (i, t) in found {
            self.refit(i, t, args, params);
        }
    }
    /// Gives each bounded parameter that a machine solves in the call `id` the states of the values
    /// in `args` that are passed for it: its bound depends on the states of the machine.
    fn fit_receivers(&mut self, id: NodeId, args: &[Expr], params: &[Ty]) {
        let Some((_, generics, solved)) = self.generic_calls.iter().rfind(|c| c.0 == id) else {
            return;
        };
        let bounded = generics.iter().zip(solved).filter_map(|(p, t)| match (p, t) {
            (GenericParam::Type { abi_bound: Some(_), .. }, Ty::Var(i)) => Some(*i),
            _ => None,
        });
        let bounded: Vec<usize> = bounded.collect();
        let mut found = Vec::new();
        for (e, p) in args.iter().zip(params) {
            if let Some(t) = self.table.expressions.get(&expr_id(e)) {
                holes(&mut p.clone(), &mut self.u.resolve(t.clone()), &mut found);
            }
        }
        for i in bounded {
            let passed = found.iter().filter(|(j, _)| *j == i).map(|(_, t)| t.clone());
            if let Some(t @ Ty::Machine(..)) = passed.reduce(|a, b| self.join(a, b)) {
                self.refit(i, t, args, params);
            }
        }
    }
    /// Solves the variable `i` to `t`, which differs from its solution in state sets only, if
    /// `args` still fit the parameters of the types `params`.
    fn refit(&mut self, i: usize, t: Ty, args: &[Expr], params: &[Ty]) {
        let old = self.u.resolve(Ty::Var(i));
        if old == t || widened(old) != widened(t.clone()) {
            return;
        }
        let before = self.u.vars.clone();
        self.u.vars[i] = Some(t);
        let fits = args.iter().zip(params).all(|(e, p)| {
            self.table.expressions.get(&expr_id(e)).cloned().is_some_and(|t| {
                self.u.unify(t, p.clone(), e.span(), "type-mismatch").is_ok()
            })
        });
        if !fits {
            self.u.vars = before;
        }
    }
    fn call(&mut self, n: &str) -> Option<Ty> {
        if let Some(q) = self.d.queries.get(n) {
            return Some(fun(
                q.params.iter().map(|p| self.sig_ty(&p.ty)).collect(),
                self.sig_ty(&q.ret_ty),
            ));
        }
        if let Some((input, output)) = self.d.generated.get(n) {
            return Some(fun(vec![self.sig_ty(input)], self.sig_ty(output)));
        }
        if n == resolve::SPAN_OF {
            return Some(fun(vec![self.u.fresh()], Ty::Struct("Span".into(), vec![])));
        }
        if let Some(law) = self.d.laws.get(n) {
            let args = match law {
                LawBody::Expr(_) => vec![],
                LawBody::ForallVal { params, .. } => {
                    params.iter().map(|p| self.ty(&p.ty)).collect()
                }
                LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => {
                    let params = self.d.machine_generics.get(machine.as_str()).copied();
                    let args = params.unwrap_or_default().iter().map(|_| self.u.fresh()).collect();
                    vec![Ty::Trace(machine.clone(), args, StateSet::Any)]
                }
            };
            return Some(fun(args, Ty::Bool));
        }
        if let Some(r) = self.d.relations.get(n) {
            return Some(fun(r.params.iter().map(|p| self.ty(&p.ty)).collect(), Ty::Bool));
        }
        None
    }
    fn element(&mut self, t: Ty, sp: Span) -> Checked<Ty> {
        match self.u.resolve(t) {
            Ty::Trace(m, args, _) => Ok(Ty::Step(m, args)),
            Ty::List(x) => Ok(*x),
            t => {
                let a = self.u.fresh();
                self.u.unify(t, list(a.clone()), sp, "type-mismatch")?;
                Ok(self.u.resolve(a))
            }
        }
    }
    /// A `#[decreases(e)]` measure ranges over a well-founded order: `Int`, an unsigned
    /// fixed-width integer, or a `List` (measured by its length).
    fn decreases_measure(&mut self, t: Ty, sp: Span) -> Checked<()> {
        match self.u.resolve(t) {
            Ty::Int(W::Int | W::U8 | W::U16 | W::U32 | W::U64 | W::U256) | Ty::List(_) => Ok(()),
            t @ Ty::Var(_) => {
                let integer = self.u.literal();
                self.u.unify(t, integer, sp, "type-mismatch").map(|_| ())
            }
            t => Err(mismatch(
                sp,
                format!(
                    "`#[decreases(...)]` measure must be `Int`, `U8`, `U16`, `U32`, `U64`, `U256` or a `List`, found {t:?}"
                ),
            )),
        }
    }
    fn trace_as_list(&self, t: Ty) -> Ty {
        match self.u.resolve(t) {
            Ty::Trace(m, args, _) => list(Ty::Step(m, args)),
            t => t,
        }
    }
    fn binary(
        &mut self,
        op: BinOp,
        a: &'a Expr,
        b: &'a Expr,
        scope: &Scope,
        sp: Span,
    ) -> Checked<Ty> {
        use BinOp as B;
        let want = match op {
            B::And | B::Or | B::Implies => Some(Ty::Bool),
            B::Eq | B::Ne | B::Concat => None,
            B::Lt
            | B::Le
            | B::Gt
            | B::Ge
            | B::Add
            | B::Sub
            | B::Mul
            | B::Div
            | B::Rem => Some(self.u.scalar()),
            B::BitAnd | B::BitOr | B::BitXor | B::Shl | B::Shr => Some(self.u.literal()),
        };
        let x = self.expr(a, scope, want.clone())?;
        let rhs_scope = match op {
            B::And => self.branches(a, scope).0,
            B::Or => self.branches(a, scope).1,
            _ => Cow::Borrowed(scope),
        };
        let y = self.expr(b, &rhs_scope, want)?;
        let (x, y) = if op == B::Concat {
            (self.trace_as_list(x), self.trace_as_list(y))
        } else {
            (x, y)
        };

        let (x, y) = (self.u.resolve(x), self.u.resolve(y));
        let mut t = self.u.unify(widened(x.clone()), widened(y.clone()), sp, "type-mismatch")?;
        if op == B::Concat && holds_machine(&t) {
            t = self.join(x, self.u.resolve(y));
        }
        if op == B::Concat {
            self.concat_exprs.push((sp, t.clone()));
        }
        Ok(
            if matches!(op, B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge) {
                Ty::Bool
            } else {
                t
            },
        )
    }
    /// Check a `?` operand of type `t` against the enclosing `fn`, `query` or rule target and
    /// return the unwrapped success type.
    fn try_target(&mut self, t: Ty, let_else_top: bool, sp: Span) -> Checked<Ty> {
        let t = self.u.resolve(t);
        if self.context == BodyContext::Rule {
            if let (true, Ty::Result(ok, _)) = (let_else_top, &t) {
                let ok = (**ok).clone();
                return Ok(self.u.resolve(ok));
            }
            if matches!(t, Ty::Result(..)) {
                return Err(LangError::refusal(
                    "result-try-in-rule",
                    sp,
                    "`?` on `Result` is forbidden inside machine rules (use `Option` only)",
                ));
            }
            if let Ty::Option(ok) = t {
                return Ok(*ok);
            }
            let ok = self.u.fresh();
            self.u.unify(t, opt(ok.clone()), sp, "type-mismatch")?;
            return Ok(self.u.resolve(ok));
        }
        let Some(ret_ty) = self.current_ret_ty.clone() else {
            return match t {
                Ty::Result(t, _) | Ty::Option(t) => Ok(*t),
                Ty::Var(_) => Ok(self.u.fresh()),
                _ => Err(mismatch(sp, "expected Option or Result")),
            };
        };
        let ret_ty = self.u.resolve(ret_ty);
        match (t, ret_ty) {
            (Ty::Option(ok), Ty::Option(_)) => Ok(*ok),
            (Ty::Result(ok, err), Ty::Result(_, ret_err)) => {
                self.u.unify(*err, *ret_err, sp, "type-mismatch")?;
                Ok(*ok)
            }
            (t @ Ty::Var(_), Ty::Option(_)) => {
                let ok = self.u.fresh();
                self.u.unify(t, opt(ok.clone()), sp, "type-mismatch")?;
                Ok(self.u.resolve(ok))
            }
            (t @ Ty::Var(_), Ty::Result(_, ret_err)) => {
                let ok = self.u.fresh();
                self.u.unify(t, res(ok.clone(), *ret_err), sp, "type-mismatch")?;
                Ok(self.u.resolve(ok))
            }
            (Ty::Option(_) | Ty::Result(..), _) => Err(mismatch(
                sp,
                "`?` requires enclosing function to return matching Option or Result",
            )),
            _ => Err(mismatch(sp, "expected Option or Result")),
        }
    }
    /// Check the `?` sites of a lambda or fold callback body whose result type is `ret`: the
    /// callback must itself return the matching `Option` or `Result`, and the enclosing target
    /// must accept the residual.
    fn closure_try_targets(&mut self, tries: Vec<(Span, Ty)>, ret: &Ty) -> Checked<()> {
        for (sp, t) in tries {
            let t = self.u.resolve(t);
            match (t.clone(), self.u.resolve(ret.clone())) {
                (Ty::Option(_), Ty::Option(_)) => {}
                (Ty::Result(_, err), Ty::Result(_, ret_err)) => {
                    self.u.unify(*err, *ret_err, sp, "type-mismatch")?;
                }
                (Ty::Option(_), r @ Ty::Var(_)) => {
                    let ok = self.u.fresh();
                    self.u.unify(r, opt(ok), sp, "type-mismatch")?;
                }
                (Ty::Result(_, err), r @ Ty::Var(_)) => {
                    let ok = self.u.fresh();
                    self.u.unify(r, res(ok, *err), sp, "type-mismatch")?;
                }
                _ => {
                    return Err(LangError::refusal(
                        "try-without-target",
                        sp,
                        "`?` inside a closure requires the closure to return the matching Option or Result",
                    ));
                }
            }
            self.try_target(t, false, sp)?;
        }
        Ok(())
    }
    /// Refuses a call of `rule` on `base` where its source state is not certain, or on a trace
    /// where it is impossible: a trace that may be in several states is checked when it runs.
    fn check_enabled(&self, call: &Expr, base: &Ty, rule: Option<&RuleDecl>) -> Checked<()> {
        let (Ty::Machine(m, _, states) | Ty::Trace(m, _, states)) = base else {
            return Ok(());
        };
        let Some(rule) = rule else { return Ok(()) };
        let Some(from) = rule.state_trans.as_ref().map(|t| super::check::state_pat_name(&t.from))
        else {
            return Ok(());
        };
        let Some(all) = self.d.states.get(m.as_str()) else {
            return Ok(());
        };
        let enabled = match base {
            // Pruned code is not refused: a value in no state never makes the call.
            _ if self.prunes && states.states(all).is_empty() => true,
            Ty::Machine(..) => states.is_only(from, all),
            _ => states.contains(from),
        };
        if enabled { Ok(()) } else { Err(wrong_state(m, rule, states, call.span())) }
    }
    fn expr(&mut self, e: &'a Expr, scope: &Scope, expected: Option<Ty>) -> Checked<Ty> {
        let expected = expected.map(|t| self.u.resolve(t));
        let t = self.synth(e, scope, expected.clone())?;
        self.settle(e, t, expected)
    }
    /// Records the type of `e`, which is `t` where its context needs the type `expected`.
    fn settle(&mut self, e: &'a Expr, mut t: Ty, expected: Option<Ty>) -> Checked<Ty> {
        self.numeric_exprs.push((e, t.clone()));
        let mut recorded = None;
        if let Some(want) = expected {
            let joined = self.u.unify(t.clone(), want, e.span(), "type-mismatch")?;
            if let actual @ Ty::Trace(..) = self.u.resolve(t)
                && matches!(joined, Ty::List(_))
            {
                recorded = Some(actual);
            }
            t = joined;
        }
        if self.has_nat.get() {
            self.nat_exprs
                .push((e.span(), t.clone(), Rc::clone(&self.u.bounds)));
        }
        self.table
            .expressions
            .insert(expr_id(e), recorded.unwrap_or_else(|| t.clone()));
        Ok(t)
    }
    #[expect(
        clippy::large_stack_frames,
        clippy::too_many_lines,
        reason = "exhaustive expression typing"
    )]
    fn synth(&mut self, e: &'a Expr, scope: &Scope, expected: Option<Ty>) -> Checked<Ty> {
        let sp = e.span();
        Ok(match e {
            Expr::Unit(_) => Ty::Unit,
            Expr::Bool(..) => Ty::Bool,
            Expr::Int(..) | Expr::BigInt(..) => self.u.literal(),
            Expr::Float(raw, _) => super::core_ir::FloatWidth::from_literal_suffix(raw)
                .map_or_else(|| self.u.float_literal(), Ty::Float),
            Expr::Str(..) => Ty::Str,
            Expr::Var(n, _) => self.lookup(n, scope, sp)?,
            Expr::Pipe { lhs, rhs, .. } => {
                let _ = self.expr(lhs, scope, None)?;
                self.expr(rhs, scope, expected)?
            }
            Expr::TupleList(es, _) => {
                let expected_elems = match expected {
                    Some(Ty::Tuple(ts)) => {
                        if ts.len() != es.len() {
                            return Err(LangError::refusal(
                                "tuple-arity-mismatch",
                                sp,
                                "tuple arity",
                            ));
                        }
                        Some(ts)
                    }
                    _ => None,
                };
                let mut out = Vec::with_capacity(es.len());
                for (i, item) in es.iter().enumerate() {
                    let exp = expected_elems.as_ref().and_then(|ts| ts.get(i).cloned());
                    out.push(self.expr(item, scope, exp)?);
                }
                Ty::Tuple(out)
            }
            Expr::Tuple(a, b, flat, _) => {
                let flat = *flat;
                let (x, y) = if let Some(Ty::Tuple(mut ts)) = expected {
                    if (ts.len() > 2) != flat || ts.len() < 2 {
                        return Err(LangError::refusal(
                            "tuple-arity-mismatch",
                            sp,
                            "tuple arity",
                        ));
                    }
                    (
                        Some(ts.remove(0)),
                        Some(if flat { Ty::Tuple(ts) } else { ts.remove(0) }),
                    )
                } else {
                    (None, None)
                };
                tuple(self.expr(a, scope, x)?, self.expr(b, scope, y)?, flat)
            }
            Expr::None(_) => opt(self.u.fresh()),
            Expr::Some(x, _) => opt(self.expr(
                x,
                scope,
                if let Some(Ty::Option(a)) = expected {
                    Some(*a)
                } else {
                    None
                },
            )?),
            Expr::Ok(x, _) => res(
                self.expr(
                    x,
                    scope,
                    if let Some(Ty::Result(a, _)) = expected {
                        Some(*a)
                    } else {
                        None
                    },
                )?,
                self.u.fresh(),
            ),
            Expr::Err(x, _) => res(
                self.u.fresh(),
                self.expr(
                    x,
                    scope,
                    if let Some(Ty::Result(_, b)) = expected {
                        Some(*b)
                    } else {
                        None
                    },
                )?,
            ),
            Expr::List(es, _) => {
                let elem = if let Some(Ty::List(a)) = expected {
                    *a
                } else {
                    self.u.fresh()
                };
                let mut joined = None;
                for x in es {
                    let t = self.expr(x, scope, Some(elem.clone()))?;
                    let t = self.u.resolve(t);
                    joined = Some(match joined {
                        Some(prior) if holds_machine(&t) => self.join(prior, t),
                        _ => t,
                    });
                }
                list(joined.unwrap_or(elem))
            }
            Expr::ListCons { head, tail, .. } => {
                let h = self.expr(head, scope, None)?;
                self.branch(tail, scope, expected.as_ref(), Some(list(h)), false)?
            }
            Expr::ListFold {
                list: xs,
                init,
                acc_var,
                elem_var,
                body,
                explicit_type_args,
                ..
            } => {
                let first = self.u.vars.len();
                let signature = signature("List", "fold", 3)
                    .ok_or_else(|| mismatch(sp, "missing fold signature"))?;
                let Ty::Fn(ps, ret) = self.u.instantiate(signature) else {
                    return Err(mismatch(sp, "invalid fold signature"));
                };
                let [seq, acc, callback @ Ty::Fn(params, result)] = ps.as_slice() else {
                    return Err(mismatch(sp, "invalid fold callback"));
                };
                self.seed_builtin(("List", "fold", 3), first, explicit_type_args, sp)?;
                if let Some(t) = expected {
                    self.u.unify(*ret.clone(), t, sp, "type-mismatch")?;
                }
                self.expr(xs, scope, Some(seq.clone()))?;
                let start = self.expr(init, scope, Some(acc.clone()))?;
                let mut start = self.u.resolve(start);
                // The states of an accumulator of a solved type are those of `init` and of every step.
                let tracked = widened(start.clone()) != start && !has_var(&start);
                let mut inner = scope.clone();
                for (name, ty) in [acc_var, elem_var].into_iter().zip(params) {
                    let t = self.u.resolve(ty.clone());
                    self.mark_dead(&mut inner, &t);
                    inner.insert(name.clone(), t);
                }
                self.table.callbacks.insert(expr_id(e), callback.clone());
                // A polymorphic numeric seed can acquire a concrete width from
                // the callback, even if arithmetic first defaulted it to Int.
                let outer = self.closure_tries.replace(Vec::new());
                let step = loop {
                    if tracked {
                        inner.insert(acc_var.clone(), start.clone());
                        self.closure_tries = Some(Vec::new());
                    }
                    let step = self.expr(body, &inner, Some(*result.clone()));
                    let (true, Ok(t)) = (tracked, &step) else { break step };
                    let next = self.join(start.clone(), self.u.resolve(t.clone()));
                    if next == start {
                        break step;
                    }
                    start = next;
                };
                let tries = std::mem::replace(&mut self.closure_tries, outer);
                let step = step?;
                let step = if step == Ty::Discarded {
                    step
                } else {
                    self.u.unify(step, *ret.clone(), sp, "type-mismatch")?;
                    if tracked { start } else { self.u.resolve(*ret) }
                };
                self.closure_try_targets(tries.unwrap_or_default(), &step)?;
                step
            }
            Expr::Lambda { params, body, .. } => {
                let (ts, r) = if let Some(Ty::Fn(ts, r)) = expected {
                    (ts, Some(*r))
                } else {
                    (params.iter().map(|_| self.u.fresh()).collect(), None)
                };
                arity(ts.len(), params.len(), sp, "type-mismatch")?;
                let mut inner = scope.clone();
                for (p, t) in params.iter().zip(&ts) {
                    self.bind(p, t.clone(), &mut inner)?;
                }
                let outer = self.closure_tries.replace(Vec::new());
                let out = self.expr(body, &inner, r);
                let tries = std::mem::replace(&mut self.closure_tries, outer);
                let out = out?;
                self.closure_try_targets(tries.unwrap_or_default(), &out)?;
                fun(ts, out)
            }
            Expr::QualCall {
                ns,
                op,
                args,
                explicit_type_args,
                ..
            } => {
                if self
                    .d
                    .effects
                    .get(ns.as_str())
                    .is_some_and(|e| !e.generic_params.is_empty())
                {
                    return Err(LangError::refusal(
                        "generic-effect-call-unsupported",
                        sp,
                        format!(
                            "cannot call `{ns}::{op}` directly on generic `effect {ns}`; generic effects are only supported as machine-header contracts (`machine M : {ns}<...>`)"
                        ),
                    ));
                }
                let es = args.as_deref().unwrap_or_default();
                let nullary_effect = self
                    .d
                    .effects
                    .get(ns.as_str())
                    .and_then(|e| e.fns.iter().find(|f| f.name == *op))
                    .is_some_and(|f| f.params.is_empty());
                if args.is_none() && (signature(ns, op, 0).is_some() || nullary_effect) {
                    return Err(mismatch(sp, format!("expected arguments for {ns}::{op}")));
                }
                let sig = self.qualified(ns, op, es.len(), explicit_type_args, sp)?;
                if (ns.as_str(), op.as_str()) == ("Option", "None")
                    && !explicit_type_args.is_empty()
                    && args.is_some()
                {
                    return Err(LangError::refusal(
                        "ctor-arity-mismatch",
                        sp,
                        "unit constructor `Option::None` takes no argument list",
                    ));
                }
                let spawns = (ns.as_str(), op.as_str()) == ("Pool", "spawn");
                self.apply_args(sig, es, scope, expected, sp, spawns)?
            }
            Expr::Unconstrained(ty, _) => {
                self.validate_type_expr(ty, sp)?;
                self.ty(ty)
            }
            Expr::Call {
                callee,
                args,
                explicit_type_args,
                ..
            } if callee == resolve::UNDEF => {
                generic_arity(callee, 0, explicit_type_args.len(), sp)?;
                if resolve::undef_literal(args).is_none() {
                    return Err(mismatch(sp, "`undef` takes one identifier string literal"));
                }
                self.u.fresh()
            }
            Expr::Call {
                callee,
                args,
                explicit_type_args,
                ..
            } => {
                if self.context == BodyContext::Rule
                    && self.d.queries.contains_key(callee.as_str())
                    && !self.d.functions.contains_key(callee.as_str())
                {
                    return Err(LangError::refusal(
                        "query-in-where",
                        sp,
                        format!("query {callee} in rule"),
                    ));
                }
                if self.context != BodyContext::Proof
                    && let Some(r) = self.called_relation(callee)
                {
                    return Err(relation_in_exec(r, callee, sp));
                }
                let sig = if let Some(f) = self.d.functions.get(callee.as_str()).copied() {
                    let own;
                    let explicit = if self.d.reprs.open_fns.contains(callee) {
                        own = f.generic_params.iter().map(param_arg).collect();
                        &own
                    } else {
                        explicit_type_args
                    };
                    Some(self.generic_call(f, expr_id(e), explicit, sp)?)
                } else {
                    generic_arity(callee, 0, explicit_type_args.len(), sp)?;
                    self.call(callee)
                        .or_else(|| self.effect_scope.and_then(|ns| self.effect(ns, callee)))
                };
                if sig.is_none() {
                    return Err(mismatch(sp, format!("unknown function {callee}")));
                }
                let bounded = self
                    .d
                    .functions
                    .get(callee.as_str())
                    .is_some_and(|f| has_abi_bound(&f.generic_params))
                    .then(|| sig.clone())
                    .flatten();
                let mut t = self.apply(sig, args, scope, expected, sp)?;
                self.initialize_bounded(expr_id(e))?;
                if let Some(Ty::Fn(params, ret)) = bounded {
                    if explicit_type_args.is_empty() {
                        self.fit_receivers(expr_id(e), args, &params);
                    }
                    self.fit_bounds(expr_id(e), args, &params);
                    t = *ret;
                }
                self.u.resolve(t)
            }
            Expr::StructLit {
                name,
                base,
                fields,
                explicit_type_args,
                ..
            } => {
                let (owner, vars) = self.owner(name, sp);
                let params = self.d.params.get(name.as_str()).copied().unwrap_or_default();
                self.seed(name, params, &vars, explicit_type_args, sp)?;
                if let Some(t) = expected {
                    self.u.unify(owner.clone(), t, sp, "type-mismatch")?;
                }
                if let Some(b) = base {
                    self.expr(b, scope, Some(owner.clone()))?;
                }
                let ds = self
                    .d
                    .records
                    .get(name.as_str())
                    .ok_or_else(|| mismatch(sp, format!("unknown record {name}")))?;
                self.fields(fields, ds, scope, &vars, sp, base.is_none())?;
                self.u.resolve(owner)
            }
            Expr::CtorStruct {
                enum_name,
                variant,
                explicit_type_args,
                fields,
                ..
            } => {
                let (owner, vars) = self.owner(enum_name, sp);
                let params =
                    self.d.params.get(enum_name.as_str()).copied().unwrap_or_default();
                self.seed(enum_name, params, &vars, explicit_type_args, sp)?;
                let Some(VariantKind::Struct(ds)) = self.d.variant(enum_name, variant) else {
                    return Err(mismatch(sp, "invalid record constructor"));
                };
                self.fields(fields, ds, scope, &vars, sp, true)?;
                self.u.resolve(owner)
            }
            Expr::Field { base, field, .. } => {
                let t = self.expr(base, scope, None)?;
                let b = self.u.default_trace(t);
                if self.context == BodyContext::Rule
                    && self.d.reprs.types.is_empty()
                    && let Ty::Machine(m, ..) = &b
                {
                    return Err(LangError::refusal(
                        "private-submachine-tape",
                        sp,
                        format!("cannot access private tape `.{field}` of sub-machine `{m}`"),
                    ));
                }
                self.field(b, field, sp)?
            }
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => {
                if let Some(t) = ty {
                    self.validate_type_expr(t, sp)?;
                }
                let written = ty.as_ref().map(|t| self.ty(t));
                let mut v = self.expr(value, scope, written.clone())?;
                if let Some(t) = written
                    && holds_machine(&t)
                {
                    v = t;
                }
                let mut inner = scope.clone();
                self.bind(pat, v, &mut inner)?;
                self.expr(body, &inner, expected)?
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                self.expr(cond, scope, Some(Ty::Bool))?;
                let (yes, no) = self.branches(cond, scope);
                let t = self.branch(then_br, &yes, expected.as_ref(), None, false)?;
                self.branch(else_br, &no, expected.as_ref(), Some(t), is_none(then_br))?
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                let mut t = self.expr(scrutinee, scope, None)?;
                let mut out = None;
                let mut absent = true;
                let mut rows = vec![];
                for (p, x) in arms {
                    self.uncertain = false;
                    let inner = self.arm_scope(scrutinee, &mut t, p, scope)?;
                    if !self.uncertain {
                        rows.push(p);
                    }
                    out = Some(self.branch(x, &inner, expected.as_ref(), out, absent)?);
                    absent &= is_none(x);
                }
                self.matches.push((sp, scrutinee, rows));
                out.or(expected).unwrap_or_else(|| self.u.fresh())
            }
            Expr::IsPat { expr, pat, .. } => {
                let t = self.expr(expr, scope, None)?;
                self.bind(pat, t, &mut Scope::new())?;
                Ty::Bool
            }
            Expr::Try(x, _) => {
                let let_else_top = std::mem::take(&mut self.let_else_top_try);
                let raw_t = self.expr(x, scope, None)?;
                let t = self.u.resolve(raw_t);
                if self.closure_tries.is_none() {
                    return self.try_target(t, let_else_top, sp);
                }
                let ok = match &t {
                    Ty::Option(ok) | Ty::Result(ok, _) => (**ok).clone(),
                    _ => self.try_target(t.clone(), let_else_top, sp)?,
                };
                let t = self.u.resolve(t);
                if let Some(tries) = &mut self.closure_tries {
                    tries.push((sp, t));
                }
                ok
            }
            Expr::Assert { cond, rest, .. } => {
                self.expr(cond, scope, Some(Ty::Bool))?;
                if let Some(x) = rest {
                    self.expr(x, scope, expected)?
                } else {
                    Ty::Unit
                }
            }
            Expr::Discard(x, _) => {
                self.expr(x, scope, None)?;
                Ty::Unit
            }
            Expr::Unary { expr, op, .. } => {
                let want = match op {
                    UnOp::Not => Ty::Bool,
                    UnOp::Neg => self.u.scalar(),
                };
                self.expr(expr, scope, Some(want))?
            }
            Expr::Binary { op, lhs, rhs, .. } => self.binary(*op, lhs, rhs, scope, sp)?,
            Expr::Exists {
                var, list_id, pred, ..
            }
            | Expr::Forall {
                var, list_id, pred, ..
            } => {
                let mut inner = scope.clone();
                let t = self.lookup(list_id, scope, sp)?;
                inner.insert(var.clone(), self.element(t, sp)?);
                self.expr(pred, &inner, Some(Ty::Bool))?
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
            } => {
                let mut inner = scope.clone();
                let xs = self.expr(trace, scope, None)?;
                let t = self.element(xs.clone(), sp)?;
                inner.insert(s1.clone(), t.clone());
                inner.insert(mid.clone(), xs);
                inner.insert(s2.clone(), t);
                for clause in clauses {
                    match clause {
                        QueryClause::Let(p, x, _) => {
                            let t = self.expr(x, &inner, None)?;
                            self.bind(p, t, &mut inner)?;
                        }
                        QueryClause::Requires(x, _) => {
                            self.expr(x, &inner, Some(Ty::Bool))?;
                            inner = self.branches(x, &inner).0.into_owned();
                        }
                        QueryClause::RequiresForall {
                            var, list_id, pred, ..
                        } => {
                            let mut sub = inner.clone();
                            let t = self.lookup(list_id, &inner, sp)?;
                            sub.insert(var.clone(), self.element(t, sp)?);
                            self.expr(pred, &sub, Some(Ty::Bool))?;
                        }
                    }
                }
                let y = self.branch(then_br, &inner, expected.as_ref(), None, false)?;
                self.branch(else_br, scope, expected.as_ref(), Some(y), is_none(then_br))?
            }
            Expr::MachineInit {
                machine,
                explicit_type_args,
                fields,
                hook_binds,
                ..
            }
            | Expr::MachineRun {
                machine,
                explicit_type_args,
                fields,
                hook_binds,
                ..
            } => {
                if !self.d.methods.contains_key(&(machine.as_str(), "run")) {
                    return Err(mismatch(sp, format!("unknown machine `{machine}`")));
                }
                let machine_args = self.machine_args(e, machine, explicit_type_args, sp)?;
                let vars = self.machine_vars(machine, &machine_args);
                self.hooks(hook_binds, scope)?;
                let expected_tapes: BTreeMap<&str, &TypeExpr> = self
                    .d
                    .tapes
                    .iter()
                    .filter(|((m, _), _)| *m == machine.as_str())
                    .map(|((_, k), t)| (*k, *t))
                    .collect();
                let mut seen = BTreeSet::new();
                for (n, x) in fields {
                    if !seen.insert(n.as_str()) {
                        return Err(LangError::refusal(
                            "duplicate-tape",
                            sp,
                            format!("duplicate tape `{n}` in `{machine}` initializer"),
                        ));
                    }
                    let Some(tape_ty) = expected_tapes.get(n.as_str()) else {
                        return Err(LangError::refusal(
                            "unknown-tape",
                            sp,
                            format!("unknown tape `{n}` in `{machine}` initializer"),
                        ));
                    };
                    let want = self.initial_tape(self.subst(tape_ty, &vars));
                    self.expr(x, scope, Some(want))?;
                }
                if seen.len() < expected_tapes.len() {
                    let missing: Vec<&str> = expected_tapes
                        .keys()
                        .copied()
                        .filter(|k| !seen.contains(k))
                        .collect();
                    return Err(mismatch(
                        sp,
                        format!(
                            "missing tape(s) in `{machine}` initializer: {}",
                            missing.join(", ")
                        ),
                    ));
                }
                if let Expr::MachineRun { handle_arms, .. } = e {
                    for arm in handle_arms {
                        let state = super::check::state_pat_name(&arm.state_pat);
                        if self.d.variant(machine, state).is_none() {
                            return Err(LangError::refusal(
                                "unknown-machine-state",
                                arm.span,
                                format!("handle arm matches undeclared state `{state}` of `{machine}`"),
                            ));
                        }
                        let mut inner = Scope::new();
                        self.state_pat(machine, &arm.state_pat, &vars, &mut inner, sp)?;
                        let inner = {
                            let mut s = scope.clone();
                            s.extend(inner);
                            s
                        };
                        let Some(rule) = self.d.rules.get(&(machine.as_str(), arm.rule_name.as_str()))
                        else {
                            return Err(LangError::refusal(
                                "unknown-submachine-rule",
                                arm.span,
                                format!("unknown handle rule `{}` on `{machine}`", arm.rule_name),
                            ));
                        };
                        if !rule.has_input_parens && rule.input.is_none() {
                            return Err(LangError::refusal(
                                "unknown-submachine-rule",
                                arm.span,
                                format!("handle target `{}` on `{machine}` is not an input rule", arm.rule_name),
                            ));
                        }
                        let mut params = rule.input.iter().chain(&rule.extra_inputs);
                        let arg_ty = params.next().map(|(_, t)| self.subst(t, &vars));
                        let extra = params.count();
                        if arg_ty.is_none() || extra != 0 {
                            return Err(LangError::refusal(
                                "ctor-arity-mismatch",
                                arm.span,
                                format!(
                                    "handle target `{}` on `{machine}` takes {} argument(s), found 1",
                                    arm.rule_name,
                                    usize::from(arg_ty.is_some()) + extra
                                ),
                            ));
                        }
                        if let Some(t) = &rule.state_trans
                            && super::check::state_pat_name(&t.from) != state
                        {
                            return Err(wrong_state(
                                machine,
                                rule,
                                &self.state_set(machine, [state.to_owned()]),
                                arm.span,
                            ));
                        }
                        self.expr(&arm.arg, &inner, arg_ty)?;
                    }
                }
                let states = if matches!(e, Expr::MachineInit { .. }) {
                    self.initial_states(machine)
                } else {
                    StateSet::Any
                };
                if self.context == BodyContext::Rule || matches!(expected, Some(Ty::Machine(..))) {
                    Ty::Machine(machine.clone(), machine_args, states)
                } else if matches!(e, Expr::MachineInit { .. }) {
                    self.u.initial(machine, machine_args, states, sp)
                } else {
                    Ty::Trace(machine.clone(), machine_args, states)
                }
            }
            Expr::MethodCall {
                base, method, args, ..
            } => {
                let mut t = self.expr(base, scope, None)?;
                if let Some(states) = self.d.receivers.get(&expr_id(e))
                    && let Ty::Machine(m, args, _) = self.u.resolve(t.clone())
                {
                    t = Ty::Machine(m, args, StateSet::Exact(states.clone()));
                    self.table.expressions.insert(expr_id(base), t.clone());
                }
                let base = self.u.default_trace(t);
                if let Ty::Param(p) = &base
                    && self.abi_bounds.contains_key(p)
                {
                    let Some((params, ret)) = self.abi_method(p, method) else {
                        return Err(LangError::refusal(
                            "unknown-submachine-rule",
                            sp,
                            format!("the `abi` bound of `{p}` has no member `{method}`"),
                        ));
                    };
                    arity(params.len(), args.len(), sp, "ctor-arity-mismatch")?;
                    for (a, t) in args.iter().zip(params) {
                        self.expr(a, scope, Some(t))?;
                    }
                    return Ok(ret);
                }
                let trace_builtin_resume =
                    matches!(&base, Ty::Trace(..)) && method == "resume" && args.is_empty();
                let params = if trace_builtin_resume {
                    None
                } else if let Ty::Machine(m, margs, _) | Ty::Trace(m, margs, _) = &base {
                    self.d
                        .rules
                        .get(&(m.as_str(), method))
                        .filter(|rule| {
                            matches!(base, Ty::Machine(..))
                                || rule.has_input_parens
                                || rule.input.is_some()
                        })
                        .map(|rule| {
                            rule.input
                                .iter()
                                .chain(&rule.extra_inputs)
                                .map(|(_, t)| self.machine_ty(t, m, margs))
                                .collect::<Vec<_>>()
                        })
                } else {
                    None
                };
                let builtin = match &base {
                    // Composition replaces every call of a rule on a machine value.
                    Ty::Machine(..) if !self.d.reprs.types.is_empty() => {
                        return Err(mismatch(sp, format!("unknown method {method} on {base:?}")));
                    }
                    Ty::Machine(..) => method == "run",
                    Ty::Trace(..) => method == "resume",
                    _ => false,
                };
                if params.is_none() && !builtin {
                    let code = if matches!(base, Ty::Machine(..)) {
                        "unknown-submachine-rule"
                    } else {
                        "type-mismatch"
                    };
                    return Err(LangError::refusal(
                        code,
                        sp,
                        format!("unknown method {method} on {base:?}"),
                    ));
                }
                let ts = params.unwrap_or_default();
                arity(ts.len(), args.len(), sp, "ctor-arity-mismatch")?;
                for (a, t) in args.iter().zip(ts) {
                    self.expr(a, scope, Some(t))?;
                }
                // A state set of a machine value never covers a user rule named `run`.
                let rule = if trace_builtin_resume {
                    None
                } else if let Ty::Machine(m, ..) | Ty::Trace(m, ..) = &base {
                    self.d.rules.get(&(m.as_str(), method)).copied()
                } else {
                    None
                };
                self.check_enabled(e, &base, rule)?;
                let after = |m: &str, states: &StateSet| {
                    rule.map_or(StateSet::Any, |r| self.states_after(m, r, states))
                };
                match base {
                    Ty::Machine(n, margs, states) => {
                        let states = after(&n, &states);
                        let t = self
                            .d
                            .methods
                            .get(&(n.as_str(), method))
                            .ok_or_else(|| mismatch(sp, format!("unknown method {method}")))?;
                        self.method_ty(t, &n, &margs, states)
                    }
                    Ty::Trace(n, margs, states) => {
                        let states = after(&n, &states);
                        Ty::Trace(n, margs, states)
                    }
                    _ => return Err(mismatch(sp, format!("invalid receiver for {method}"))),
                }
            }
            Expr::HandleEffect { expr, handlers, .. } => {
                let t = self.expr(expr, scope, None)?;
                let guarded = matches!(t, Ty::Option(_));
                let t = if let Ty::Option(x) = t { *x } else { t };
                let mut parts = if let Ty::Tuple(ts) = t { ts } else { vec![t] };
                for (i, (_, h)) in handlers.iter().enumerate() {
                    parts.insert(i + 1, self.expr(h, scope, None)?);
                }
                let out = Ty::Tuple(parts);
                if guarded { opt(out) } else { out }
            }
        })
    }
}

#[cfg(test)]
mod refinement_tests {
    fn typecheck(src: &str) -> Result<(), crate::lang::LangError> {
        let parsed = crate::lang::parser::parse_program(src).expect("parse");
        let program = crate::lang::desugar::desugar_program(&parsed)?;
        super::check(&program).map(|_| ())
    }

    #[test]
    fn field_on_type_param_is_refused() {
        let err = typecheck("fn transmute<T>(x: T) -> Str { x.n }")
            .expect_err("a type parameter has no fields");
        assert_eq!(err.refusal_code(), Some("unknown-struct-field"), "{err}");
    }

    #[test]
    fn unknown_tape_projection_is_refused() {
        let err = typecheck(
            "machine B { tapes { done: Bool } rule finish { done: false => true, } }
             query q(t: Trace<B>) -> Bool { t.last.tapes.missing }",
        )
        .expect_err("an undeclared tape must not project");
        assert_eq!(err.refusal_code(), Some("unknown-struct-field"), "{err}");
    }

    #[test]
    fn rule_head_names_unify_across_state_and_diffs() {
        let err = typecheck(
            "machine M {
                 tapes { s: Str, }
                 states { Start, Ready { v: U8 }, terminal Done, }
                 rule begin(): Start -> Ready { v: 7 } { s: _ => \"a\", }
                 rule set(): Ready { v } -> Done { s: v => \"b\", }
             }",
        )
        .expect_err("a rule head name has a single type");
        assert_eq!(err.refusal_code(), Some("type-mismatch"), "{err}");
    }

    const BASE: &str = "machine B { tapes { done: Bool }
        rule finish { done: false => true, }
        rule extra { done: true => false, } }\n";

    fn refused(src: &str) -> Option<&'static str> {
        typecheck(src).err().and_then(|e| e.refusal_code())
    }

    #[test]
    fn list_of_steps_is_not_a_trace() {
        assert_eq!(
            refused(&format!(
                "{BASE}query q(t: Trace<B>, c: Bool) -> Bool {{
                     let xs = if c {{ t ++ [] }} else {{ t }};
                     let u: Trace<B> = xs;
                     u.last.tapes.done
                 }}"
            )),
            Some("type-mismatch")
        );
    }

    #[test]
    fn type_namespace_collisions_are_refused() {
        assert_eq!(
            refused(&format!("enum B {{ A }}\n{BASE}")),
            Some("duplicate-declaration")
        );
    }

    #[test]
    fn bits_pattern_requires_unsigned_fixed_width_scrutinee() {
        assert_eq!(
            refused(
                "enum Tiny { Tag(U8) }
                 mapping bad : Int <-> Tiny { bits![1:2, x:6] <-> Tiny::Tag(x), }"
            ),
            Some("bits-width-mismatch")
        );
        assert_eq!(
            refused(
                "enum Tiny { Tag(U8) }
                 mapping bad : U8 <-> Tiny { bits![4:2, x:6] <-> Tiny::Tag(x), }"
            ),
            Some("bits-width-mismatch")
        );
    }

    #[test]
    fn retired_v1_remove_rule_is_refused_at_parse_time() {
        let src = "machine B { tapes { done: Bool }
            rule finish() { done: false => true, }
            rule extra() { done: true => false, } }
            machine D refines B { remove rule extra; }\n";
        let err = crate::lang::parser::parse_program(src).expect_err("`refines` is retired");
        assert_eq!(err.refusal_code(), Some("retired-v1-refines"), "{err}");
    }

    #[test]
    fn type_params_shadow_declared_types() {
        assert_eq!(
            refused("struct Foo { a: Int } fn forge<Foo>(x: Foo) -> Int { x.a }"),
            Some("unknown-struct-field")
        );
        assert_eq!(refused("struct Foo { a: Int } fn get(x: Foo) -> Int { x.a }"), None);
    }

    #[test]
    fn duplicate_type_params_are_refused() {
        for src in [
            "fn f<T, T>(x: T) -> T { x }",
            "struct P<A, A> { x: A }",
            "enum Q<A, A> { V(A) }",
        ] {
            assert_eq!(refused(src), Some("duplicate-type-param"), "{src}");
        }
        assert_eq!(refused("fn f<T, U>(x: T, y: U) -> T { x }"), None);
    }

    #[test]
    fn decreases_measure_must_be_well_founded() {
        assert_eq!(
            refused("#[decreases(s)] fn f(s: Str) -> Str { s }"),
            Some("type-mismatch")
        );
        assert_eq!(refused("#[decreases(n)] fn f(n: U64) -> U64 { n }"), None);
    }

    #[test]
    fn bare_nullary_effect_call_is_refused() {
        assert_eq!(
            refused(
                "effect Clk { fn tick() -> Int; }
                 machine M [Clk] { tapes { x: Int } rule r() { x: _ => Clk::tick } }"
            ),
            Some("type-mismatch")
        );
        assert_eq!(
            refused(
                "effect Clk { fn tick() -> Int; }
                 machine M [Clk] { tapes { x: Int } rule r() { x: _ => Clk::tick() } }"
            ),
            None
        );
        assert_eq!(
            refused(
                "effect Bus { fn read(addr: U8) -> U8; }
                 machine M [Bus] { tapes { x: U8 } rule r { x: _ => Bus::read } }"
            ),
            Some("ctor-arity-mismatch")
        );
        assert_eq!(
            refused("fn f() -> Map<Int, Int> { Map::empty }"),
            Some("type-mismatch")
        );
        assert_eq!(
            refused("enum E { Unit } fn f() -> E { E::Unit }"),
            None
        );
    }
}

#[cfg(test)]
mod call_args_tests {
    use super::*;

    /// Solved generic arguments of every call in `src`, in source order.
    fn call_args(src: &str) -> Vec<Vec<Ty>> {
        let program = crate::lang::parse_program(src).expect("parses");
        let program = crate::lang::desugar::desugar_program(&program).expect("desugars");
        let (typed, unresolved) = check_recovering(&program).expect("typechecks");
        assert!(unresolved.is_none(), "{unresolved:?}");
        let args = &typed.decls.types.call_args;
        args.values().cloned().collect()
    }

    #[test]
    fn inferred_and_explicit_calls_record_the_same_arguments() {
        let decls = "struct Word<const N: Nat> { bits: U8 }\n\
            fn both<const N: Nat, T>(w: Word<N>, v: T) -> T { v }\n";
        let inferred = call_args(&format!("{decls}fn f(w: Word<3>) -> Bool {{ both(w, true) }}\n"));
        let explicit =
            call_args(&format!("{decls}fn f(w: Word<3>) -> Bool {{ both::<3, Bool>(w, true) }}\n"));
        let three = ConstNatExpr::lit(3).expect("literal");
        let three = Ty::Nat(NatTerm::from_expr(&three, |_| None));
        assert_eq!(inferred, [[three, Ty::Bool]]);
        assert_eq!(inferred, explicit);
        assert!(call_args("fn g(x: U8) -> U8 { x }\nfn f() -> U8 { g(1) }\n").is_empty());
    }
}
