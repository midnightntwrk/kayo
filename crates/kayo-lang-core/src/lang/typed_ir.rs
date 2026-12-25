#![forbid(unsafe_code)]
//! Types attached to nodes of an immutable, resolved program.

use super::ast::{ConstNatExpr, Expr, GenericParam, Pat, Program, TypeExpr, fmt_linear};
use super::core_ir::{FloatWidth, IntWidth};
use super::resolve::{Declarations, NameTable, NatBounds};
use super::usefulness::{EnumSigs, analyze_typed_pats};
use super::{LangError, Span};
use kayo_native_rt::KayoInt;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
pub(crate) struct NodeIdHasher(u64);

impl Hasher for NodeIdHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = h.rotate_left(5).wrapping_add(u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        self.0 = h;
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = u64::from(i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

pub(crate) type NodeMap<V> = HashMap<NodeId, V, BuildHasherDefault<NodeIdHasher>>;

/// Name with a coefficient in a [`NatTerm`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum NatAtom {
    /// Universally quantified source parameter.
    Param(String),
    /// Unification variable, numbered like [`Ty::Var`].
    Var(usize),
    /// A type that was supplied where a const `Nat` is needed. The checker refuses it.
    Type(String),
}

impl std::fmt::Display for NatAtom {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Param(n) | Self::Type(n) => f.write_str(n),
            Self::Var(i) => write!(f, "?{i}"),
        }
    }
}

/// Linear const-`Nat` form `constant + Σ coeff·atom` without zero coefficients, so equal forms are
/// structurally equal.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NatTerm {
    constant: KayoInt,
    terms: BTreeMap<NatAtom, KayoInt>,
}

/// Consequence of requiring a [`NatTerm`] to be zero.
pub(crate) enum NatSolution {
    Holds,
    Fails,
    /// The equation is equivalent to this binding.
    Bind(usize, NatTerm),
    /// Several variables are free and none has a non-negative form in the others.
    Open,
}

impl NatTerm {
    fn atom(a: NatAtom) -> Self {
        Self {
            constant: KayoInt::default(),
            terms: BTreeMap::from([(a, KayoInt::from(1_i64))]),
        }
    }

    pub(crate) fn constant(value: KayoInt) -> Self {
        Self { constant: value, terms: BTreeMap::new() }
    }

    /// Raises the first variable in `least`, the least value of each variable, until this form is
    /// at least `min` for all values of its parameters that `bounds` allows.
    pub(crate) fn raise_to(
        &self,
        min: u64,
        bounds: &NatBounds,
        least: &mut BTreeMap<usize, KayoInt>,
    ) {
        let mut missing = KayoInt::from(min) - self.constant.clone();
        for (atom, coeff) in &self.terms {
            let value = match atom {
                NatAtom::Var(i) => least.entry(*i).or_default().clone(),
                NatAtom::Param(p) => bounds.get(p).copied().unwrap_or(0).into(),
                NatAtom::Type(_) => KayoInt::default(),
            };
            missing = missing - coeff.clone() * value;
        }
        let one = KayoInt::from(1_i64);
        if missing < one {
            return;
        }
        if let Some(i) = self.vars().next()
            && let Some(coeff) = self.terms.get(&NatAtom::Var(i))
            && *coeff >= one
            && let Some(raise) = (missing + coeff.clone() - one).trunc_div(coeff.clone())
        {
            let slot = least.entry(i).or_default();
            *slot = std::mem::take(slot) + raise;
        }
    }

    /// The form of `t` as an index: itself, a lone parameter, or a lone variable.
    pub(crate) fn from_ty(t: &Ty) -> Option<Self> {
        match t {
            Ty::Nat(n) => Some(n.clone()),
            Ty::Param(p) => Some(Self::atom(NatAtom::Param(p.clone()))),
            Ty::Var(i) => Some(Self::atom(NatAtom::Var(*i))),
            _ => None,
        }
    }

    fn index(t: &Ty) -> Self {
        Self::from_ty(t).unwrap_or_else(|| Self::atom(NatAtom::Type(format!("{t:?}"))))
    }

    /// Replaces every parameter of `e` for which `lookup` returns a type. The replacement is
    /// simultaneous, so a parameter inside a replacement is never replaced again.
    pub(crate) fn from_expr<'t>(
        e: &ConstNatExpr,
        mut lookup: impl FnMut(&str) -> Option<&'t Ty>,
    ) -> Self {
        let mut out = Self {
            constant: e.constant().into(),
            terms: BTreeMap::new(),
        };
        for (name, coeff) in e.terms() {
            let value = lookup(name)
                .map_or_else(|| Self::atom(NatAtom::Param(name.clone())), Self::index);
            out.add_scaled(&(*coeff).into(), &value);
        }
        out
    }

    /// Replaces every variable for which `lookup` returns a type.
    pub(crate) fn resolve(&self, mut lookup: impl FnMut(usize) -> Option<Ty>) -> Self {
        let mut out = Self {
            constant: self.constant.clone(),
            terms: BTreeMap::new(),
        };
        for (atom, coeff) in &self.terms {
            let bound = match atom {
                NatAtom::Var(i) => lookup(*i),
                NatAtom::Param(_) | NatAtom::Type(_) => None,
            };
            let value = bound.map_or_else(|| Self::atom(atom.clone()), |t| Self::index(&t));
            out.add_scaled(coeff, &value);
        }
        out
    }

    fn add_scaled(&mut self, k: &KayoInt, other: &Self) {
        self.constant = self.constant.clone() + k.clone() * other.constant.clone();
        for (atom, coeff) in &other.terms {
            let slot = self.terms.entry(atom.clone()).or_default();
            *slot = std::mem::take(slot) + k.clone() * coeff.clone();
        }
        self.terms.retain(|_, c| *c != KayoInt::default());
    }

    pub(crate) fn minus(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.add_scaled(&KayoInt::from(-1_i64), other);
        out
    }

    pub(crate) fn vars(&self) -> impl Iterator<Item = usize> {
        self.terms.keys().filter_map(|a| match a {
            NatAtom::Var(i) => Some(*i),
            NatAtom::Param(_) | NatAtom::Type(_) => None,
        })
    }

    /// The first type supplied where a const `Nat` is needed.
    pub(crate) fn ill_kinded(&self) -> Option<&str> {
        self.terms.keys().find_map(|a| match a {
            NatAtom::Type(t) => Some(t.as_str()),
            NatAtom::Param(_) | NatAtom::Var(_) => None,
        })
    }

    /// `true` when the constant and every coefficient lie in `0..=i64::MAX`.
    pub(crate) fn in_range(&self) -> bool {
        [&self.constant]
            .into_iter()
            .chain(self.terms.values())
            .all(|n| !n.negative() && i64::try_from(n.clone()).is_ok())
    }

    fn div_exact(&self, d: &KayoInt) -> Option<Self> {
        let zero = KayoInt::default();
        let div = |n: &KayoInt| {
            (n.clone().trunc_rem(d.clone())? == zero).then(|| n.clone().trunc_div(d.clone()))?
        };
        Some(Self {
            constant: div(&self.constant)?,
            terms: self
                .terms
                .iter()
                .map(|(a, c)| Some((a.clone(), div(c)?)))
                .collect::<Option<_>>()?,
        })
    }

    /// Solves `self = 0`. A variable is bound only to a form that is non-negative for every value
    /// of its atoms.
    pub(crate) fn solve(&self) -> NatSolution {
        if self.vars().next().is_none() {
            return if *self == Self::default() {
                NatSolution::Holds
            } else {
                NatSolution::Fails
            };
        }
        for v in self.vars() {
            let mut rest = self.clone();
            let Some(coeff) = rest.terms.remove(&NatAtom::Var(v)) else {
                continue;
            };
            if let Some(value) = rest.div_exact(&-coeff)
                && !value.constant.negative()
                && value.terms.values().all(|c| !c.negative())
            {
                return NatSolution::Bind(v, value);
            }
        }
        if self.vars().nth(1).is_none() {
            NatSolution::Fails
        } else {
            NatSolution::Open
        }
    }

    /// The type-argument form; a lone atom is the parameter or variable itself.
    pub(crate) fn into_ty(self) -> Ty {
        if self.constant == KayoInt::default()
            && self.terms.len() == 1
            && let Some((atom, coeff)) = self.terms.first_key_value()
            && *coeff == KayoInt::from(1_i64)
        {
            match atom {
                NatAtom::Param(p) => return Ty::Param(p.clone()),
                NatAtom::Var(i) => return Ty::Var(*i),
                NatAtom::Type(_) => {}
            }
        }
        Ty::Nat(self)
    }

    /// `None` when a variable is unsolved, an atom is a type, or a number exceeds `i64`.
    pub(crate) fn to_expr(&self) -> Option<ConstNatExpr> {
        let terms = self
            .terms
            .iter()
            .map(|(a, c)| match a {
                NatAtom::Param(p) => Some((p.clone(), i64::try_from(c.clone()).ok()?)),
                NatAtom::Var(_) | NatAtom::Type(_) => None,
            })
            .collect::<Option<_>>()?;
        let constant = i64::try_from(self.constant.clone()).ok()?;
        Some(ConstNatExpr::from_parts(constant, terms))
    }
}

impl std::fmt::Display for NatTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        fmt_linear(f, &self.constant, self.terms.iter().map(|(a, c)| (a, c.clone())))
    }
}

/// The states that a machine value, or the last step of a trace, may be in.
///
/// The set of every declared state is always [`StateSet::Any`], so equal sets are structurally
/// equal. A machine without states only has [`StateSet::Any`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum StateSet {
    /// Every state.
    #[default]
    Any,
    /// Exactly these states, a proper subset of the declared ones. The empty set types a value
    /// that cannot exist.
    Exact(BTreeSet<String>),
}

impl StateSet {
    /// The set `states` of a machine that declares `all`.
    #[must_use]
    pub fn new(states: BTreeSet<String>, all: &BTreeSet<String>) -> Self {
        if all.is_subset(&states) {
            Self::Any
        } else {
            Self::Exact(states)
        }
    }

    /// `true` when every state of `self` is in `other`.
    #[must_use]
    pub fn is_subset(&self, other: &Self) -> bool {
        match (self, other) {
            (_, Self::Any) => true,
            (Self::Any, Self::Exact(_)) => false,
            (Self::Exact(a), Self::Exact(b)) => a.is_subset(b),
        }
    }

    /// The states in `self` or `other`.
    #[must_use]
    pub fn join(&self, other: &Self, all: &BTreeSet<String>) -> Self {
        match (self, other) {
            (Self::Any, _) | (_, Self::Any) => Self::Any,
            (Self::Exact(a), Self::Exact(b)) => Self::new(a | b, all),
        }
    }

    /// The states in both `self` and `other`.
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Any, s) | (s, Self::Any) => s.clone(),
            (Self::Exact(a), Self::Exact(b)) => Self::Exact(a & b),
        }
    }

    /// The states in `self` that are not in `other`.
    #[must_use]
    pub fn subtract(&self, other: &Self, all: &BTreeSet<String>) -> Self {
        match (self, other) {
            (_, Self::Any) => Self::new(BTreeSet::new(), all),
            (Self::Any, Self::Exact(b)) => Self::new(all - b, all),
            (Self::Exact(a), Self::Exact(b)) => Self::Exact(a - b),
        }
    }

    /// `true` when `self` is exactly the state `state`, of a machine that declares `all`.
    pub(crate) fn is_only(&self, state: &str, all: &BTreeSet<String>) -> bool {
        let states = self.states(all);
        states.len() == 1 && states.contains(state)
    }

    /// `true` when `state` is in the set.
    pub(crate) fn contains(&self, state: &str) -> bool {
        match self {
            Self::Any => true,
            Self::Exact(states) => states.contains(state),
        }
    }

    /// The members of `self`, a set of states of a machine that declares `all`.
    pub(crate) fn states<'s>(&'s self, all: &'s BTreeSet<String>) -> &'s BTreeSet<String> {
        match self {
            Self::Any => all,
            Self::Exact(states) => states,
        }
    }
}

/// Replaces in `t` every machine type with all the states of the machine, which `all` gives, by the
/// machine.
pub(crate) fn drop_full_sets<'s>(
    t: &mut TypeExpr,
    all: &impl Fn(&str) -> Option<&'s BTreeSet<String>>,
) {
    if let TypeExpr::MachineStates(m, states) = t
        && let TypeExpr::Named(n, _) = &**m
        && all(n) == Some(&**states)
    {
        *t = std::mem::replace(&mut **m, TypeExpr::Unit);
    }
    t.children_mut().for_each(|t| drop_full_sets(t, all));
}

/// State sets in a type, by the position of their machine in the type without its state sets.
pub(crate) type StateSetsAt = BTreeMap<usize, BTreeSet<String>>;

/// The state sets in `t`.
pub(crate) fn state_sets(t: &TypeExpr) -> StateSetsAt {
    let mut at = 0_usize;
    let mut out = BTreeMap::new();
    super::instantiate::visit_types(t, &mut |t| {
        if let TypeExpr::MachineStates(_, states) = t {
            out.insert(at, (**states).clone());
        } else {
            at += 1;
        }
    });
    out
}

/// A tuple has exactly one entry per source element, including nested tuples.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    /// Empty product.
    Unit,
    /// Boolean.
    Bool,
    /// UTF-8 text.
    Str,
    /// Byte sequence.
    Bytes,
    /// Checked or fixed-width integer.
    Int(IntWidth),
    /// Deterministic IEEE-754 floating-point number.
    Float(FloatWidth),
    /// Product.
    Tuple(Vec<Ty>),
    /// Homogeneous sequence.
    List(Box<Ty>),
    /// Optional value.
    Option(Box<Ty>),
    /// Success and error types.
    Result(Box<Ty>, Box<Ty>),
    /// Key and value types.
    Map(Box<Ty>, Box<Ty>),
    /// Distinct elements.
    Set(Box<Ty>),
    /// Record and instantiated parameters.
    Struct(String, Vec<Ty>),
    /// Sum and instantiated parameters.
    Enum(String, Vec<Ty>),
    /// Embedded machine, its generic arguments and the states it may be in.
    Machine(String, Vec<Ty>, StateSet),
    /// Effect interface.
    Effect(String),
    /// Execution history of a machine applied to generic arguments, and the states its last step
    /// may be in.
    Trace(String, Vec<Ty>, StateSet),
    /// A trace element.
    Step(String, Vec<Ty>),
    /// A snapshot of machine tapes.
    Tapes(String, Vec<Ty>),
    /// Machine pool.
    Pool(Box<Ty>),
    /// Lossless parse tree.
    Cst(Box<Ty>),
    /// Function parameters and return type.
    Fn(Vec<Ty>, Box<Ty>),
    /// Callback result constraint. A bare machine denotes an update with unit output.
    Update(Box<Ty>, Box<Ty>),
    /// An unused join whose alternatives need no common representation.
    Discarded,
    /// Universally quantified source parameter.
    Param(String),
    /// Const-`Nat` index that is not a lone parameter or variable.
    /// Those are [`Ty::Param`] and [`Ty::Var`], so that every index has one representation.
    Nat(NatTerm),
    /// An unconstrained component, e.g. the element of an empty list.
    Var(usize),
}

impl Ty {
    pub(crate) fn children(&mut self, f: &mut impl FnMut(&mut Self)) {
        match self {
            Self::Tuple(ts)
            | Self::Struct(_, ts)
            | Self::Enum(_, ts)
            | Self::Machine(_, ts, _)
            | Self::Trace(_, ts, _)
            | Self::Step(_, ts)
            | Self::Tapes(_, ts) => ts.iter_mut().for_each(f),
            Self::List(t) | Self::Set(t) | Self::Pool(t) | Self::Option(t) | Self::Cst(t) => f(t),
            Self::Map(k, v) | Self::Result(k, v) | Self::Update(k, v) => {
                f(k);
                f(v);
            }
            Self::Fn(args, ret) => {
                args.iter_mut().for_each(&mut *f);
                f(ret);
            }
            Self::Unit
            | Self::Discarded
            | Self::Bool
            | Self::Str
            | Self::Bytes
            | Self::Int(_)
            | Self::Float(_)
            | Self::Effect(_)
            | Self::Param(_)
            | Self::Nat(_)
            | Self::Var(_) => {}
        }
    }

    /// The written form of the type. It omits state sets, which only the checker uses.
    pub(crate) fn surface(&self) -> TypeExpr {
        self.spelled(false)
    }

    /// The written form of the type with the state set of each machine value.
    pub(crate) fn written(&self) -> TypeExpr {
        self.spelled(true)
    }

    fn spelled(&self, sets: bool) -> TypeExpr {
        use TypeExpr as T;
        let spell = |t: &Self| t.spelled(sets);
        let bx = |t: &Self| Box::new(spell(t));
        let named = |n: &str| T::Named(n.into(), vec![]);
        let applied = |n: &str, ts: &[Self]| T::Named(n.into(), ts.iter().map(spell).collect());
        match self {
            Self::Unit => T::Unit,
            Self::Str => T::Str,
            Self::Bytes => T::Bytes,
            Self::Bool => T::Bool,
            Self::Int(w) => match w {
                IntWidth::U8 => T::U8,
                IntWidth::U16 => T::U16,
                IntWidth::U32 => T::U32,
                IntWidth::U64 => T::U64,
                IntWidth::I64 => T::I64,
                IntWidth::U256 => T::U256,
                IntWidth::Int => T::Int,
            },
            Self::Float(w) => w.to_type_expr(),
            Self::List(t) => T::List(bx(t)),
            Self::Option(t) => T::Option(bx(t)),
            Self::Set(t) => T::Set(bx(t)),
            Self::Pool(t) => T::Pool(bx(t)),
            Self::Cst(t) => T::Named("Cst".into(), vec![spell(t)]),
            Self::Result(a, b) => T::Result(bx(a), bx(b)),
            Self::Update(a, b) => T::pair(bx(a), bx(b)),
            Self::Map(a, b) => T::Map(bx(a), bx(b)),
            Self::Tuple(ts) => {
                let mut it = ts.iter().rev().map(spell);
                let last = it.next().unwrap_or(T::Unit);
                it.enumerate().fold(last, |tail, (i, t)| {
                    T::Tuple(Box::new(t), Box::new(tail), i > 0)
                })
            }
            Self::Machine(n, ts, StateSet::Exact(states)) if sets => {
                T::MachineStates(Box::new(applied(n, ts)), states.clone().into())
            }
            Self::Struct(n, ts) | Self::Enum(n, ts) | Self::Machine(n, ts, _) => applied(n, ts),
            Self::Effect(n) | Self::Param(n) => named(n),
            Self::Nat(n) => n.to_expr().map_or_else(|| named(""), T::ConstNat),
            Self::Trace(n, ts, _) => T::Trace(Box::new(applied(n, ts))),
            Self::Step(n, ts) => T::Named("#step".into(), vec![applied(n, ts)]),
            Self::Tapes(n, ts) => T::Named("#tapes".into(), vec![applied(n, ts)]),
            Self::Discarded | Self::Var(_) => named(""),
            Self::Fn(ps, r) => T::Named(
                "#fn".into(),
                ps.iter().chain([r.as_ref()]).map(spell).collect(),
            ),
        }
    }

    pub(crate) fn lowered(&self) -> Option<TypeExpr> {
        let name = |n| TypeExpr::Named(n, vec![]);
        match self {
            Self::Machine(m, args, _) => Some(name(machine_repr(m, args))),
            Self::Pool(t) => {
                if let Self::Machine(m, args, _) = t.as_ref() {
                    Some(name(pool_repr_name(&instance_name(m, args))))
                } else {
                    None
                }
            }
            Self::Map(k, v) => Some(TypeExpr::Map(Box::new(k.surface()), Box::new(v.lowered()?))),
            _ => None,
        }
    }
}

/// Name of the machine `m` applied to `args`, as monomorphization spells it.
pub(crate) fn instance_name(m: &str, args: &[Ty]) -> String {
    super::instantiate::InstantiationSpec::machine(m, args.iter().map(Ty::surface).collect())
        .mangled_name()
}

const MACHINE_REPR_SUFFIX: &str = "__Inst";
const POOL_REPR_PREFIX: &str = "Pool__";

/// Name of the `struct` that represents a value of the machine instance `instance`.
#[must_use]
pub fn machine_repr_name(instance: &str) -> String {
    format!("{instance}{MACHINE_REPR_SUFFIX}")
}

/// Name of the `struct` that represents a value of the machine `name` applied to `args`.
#[must_use]
pub fn machine_repr(name: &str, args: &[Ty]) -> String {
    machine_repr_name(&instance_name(name, args))
}

/// Name of the `struct` that represents a pool of the machine instance `instance`.
#[must_use]
pub fn pool_repr_name(instance: &str) -> String {
    format!("{POOL_REPR_PREFIX}{instance}")
}

/// Inverse of [`machine_repr_name`].
#[must_use]
pub fn machine_of_repr(repr: &str) -> Option<&str> {
    repr.strip_suffix(MACHINE_REPR_SUFFIX)
}

/// Inverse of [`pool_repr_name`].
#[must_use]
pub fn machine_of_pool_repr(repr: &str) -> Option<&str> {
    repr.strip_prefix(POOL_REPR_PREFIX)
}

/// The generic parameters that `args` mention, in order of their first mention: the generic
/// arguments of the `struct` that represents a machine applied to `args`.
pub(crate) fn mentioned_params(args: &[Ty]) -> Vec<Ty> {
    fn collect(t: &Ty, out: &mut Vec<Ty>) {
        let mut add = |p: Ty| {
            if !out.contains(&p) {
                out.push(p);
            }
        };
        match t {
            Ty::Param(_) => add(t.clone()),
            Ty::Nat(n) => {
                for atom in n.terms.keys() {
                    if let NatAtom::Param(_) = atom {
                        add(Ty::Nat(NatTerm::atom(atom.clone())));
                    }
                }
            }
            _ => t.clone().children(&mut |c| collect(c, out)),
        }
    }
    let mut out = Vec::new();
    for a in args {
        collect(a, &mut out);
    }
    out
}

/// What a synthesized representation `struct` stands for in source types.
#[derive(Debug, Clone)]
pub(crate) struct MachineRepr {
    /// Generic parameters of the `struct`.
    pub(crate) params: Vec<String>,
    /// The machine applied to its arguments, or a pool of it.
    pub(crate) source: TypeExpr,
}

/// The generic argument that names the parameter `p` itself.
pub(crate) fn param_arg(p: &GenericParam) -> TypeExpr {
    match p {
        GenericParam::ConstNat { name, .. } => TypeExpr::ConstNat(ConstNatExpr::var(name.clone())),
        GenericParam::Type { name, .. } | GenericParam::RefBound { name, .. } => {
            TypeExpr::Named(name.clone(), Vec::new())
        }
    }
}

/// What the declarations that composition synthesizes stand for in source types.
#[derive(Debug, Clone, Default)]
pub(crate) struct MachineReprs {
    /// Every representation `struct` by name.
    pub(crate) types: BTreeMap<String, MachineRepr>,
    /// Functions quantified over the parameters of the declarations that call them. A call names
    /// no generic argument and means the parameters of the same names.
    pub(crate) open_fns: BTreeSet<String>,
}

/// Stable dense AST node identifier surviving clones and reordering across elaboration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

/// Node types indexed by stable [`NodeId`] stamped onto every AST expression and pattern.
#[derive(Default)]
pub struct TypeTable {
    pub(crate) callbacks: NodeMap<Ty>,
    pub(crate) expressions: NodeMap<Ty>,
    pub(crate) patterns: NodeMap<Ty>,
    pub(crate) bindings: HashMap<(NodeId, String), Ty>,
    /// Solved generic arguments of each generic call, machine `init` and machine `run`, in
    /// declaration order.
    pub(crate) call_args: NodeMap<Vec<Ty>>,
    /// The states of each sub-machine tape whose written type excludes some, by the machine that
    /// declares it and its name.
    pub(crate) tape_states: BTreeMap<(String, String), std::collections::BTreeSet<String>>,
}

pub(crate) const fn expr_id(node: &Expr) -> NodeId {
    NodeId(node.span().node_id())
}

pub(crate) const fn pat_id(node: &Pat) -> NodeId {
    NodeId(node.span().node_id())
}

impl TypeTable {
    /// Adds the entries of `part`, whose nodes are disjoint from those of `self`.
    pub(crate) fn merge(&mut self, part: Self) {
        let Self {
            callbacks,
            expressions,
            patterns,
            bindings,
            call_args,
            tape_states,
        } = part;
        self.callbacks.extend(callbacks);
        self.expressions.extend(expressions);
        self.patterns.extend(patterns);
        self.bindings.extend(bindings);
        self.call_args.extend(call_args);
        self.tape_states.extend(tape_states);
    }
    pub(crate) fn expression_types(&self) -> impl Iterator<Item = &Ty> {
        self.expressions.values()
    }
    /// Takes the types in `precise` of the nodes that `self` types.
    pub(crate) fn refine(&mut self, precise: Self) {
        for (id, t) in precise.expressions {
            self.expressions.entry(id).and_modify(|old| *old = t);
        }
        for (id, t) in precise.patterns {
            self.patterns.entry(id).and_modify(|old| *old = t);
        }
        for (id, t) in precise.bindings {
            self.bindings.entry(id).and_modify(|old| *old = t);
        }
        self.tape_states = precise.tape_states;
    }
    /// Type at a source expression.
    #[must_use]
    pub fn expr(&self, e: &Expr) -> Option<&Ty> {
        self.expressions.get(&expr_id(e))
    }
    /// Type at a source pattern.
    #[must_use]
    pub fn pat(&self, p: &Pat) -> Option<&Ty> {
        self.patterns.get(&pat_id(p))
    }
    /// Type of a name introduced by a pattern.
    #[must_use]
    pub fn binding(&self, p: &Pat, n: &str) -> Option<&Ty> {
        self.bindings.get(&(pat_id(p), n.into()))
    }
    /// Solved generic arguments of a call, machine `init` or machine `run`, if it has any.
    pub(crate) fn arguments(&self, e: &Expr) -> Option<&[Ty]> {
        self.call_args.get(&expr_id(e)).map(Vec::as_slice)
    }
    /// Callback function type recorded at a `ListFold` expression.
    #[must_use]
    pub(crate) fn callback(&self, e: &Expr) -> Option<&Ty> {
        self.callbacks.get(&expr_id(e))
    }
    pub(crate) fn surface(&self, e: &Expr) -> Option<TypeExpr> {
        self.expr(e).map(Ty::surface)
    }
}

/// Typed view of the input, before desugaring and machine synthesis.
pub struct TypedProgram<'a> {
    /// Immutable source nodes.
    pub program: &'a Program,
    /// Resolved module identities.
    pub names: NameTable<'a>,
    pub(crate) resources: BTreeMap<String, super::ast::Linearity>,
    pub(crate) decls: Declarations<'a>,
    pub(crate) matches: Vec<(Span, &'a Expr, Vec<&'a Pat>)>,
    /// The first const-`Nat` argument that is out of range or may be negative.
    pub(crate) out_of_range: Option<LangError>,
}
impl TypedProgram<'_> {
    /// Expression, pattern and binding types.
    #[must_use]
    pub fn types(&self) -> &TypeTable {
        &self.decls.types
    }
    pub(crate) fn check_coverage(&self, enums: &EnumSigs) -> Result<(), LangError> {
        let types = self.types();
        let results = kayo_par::map_chunks(&self.matches, 32, 4, |chunk| {
            for (span, subject, pats) in chunk {
                let cov = analyze_typed_pats(pats, enums, types.expr(subject));
                if !cov.exhaustive {
                    return Err(LangError::refusal(
                        "non-exhaustive-match",
                        *span,
                        format!(
                            "non-exhaustive `match`: pattern `{}` is not covered",
                            cov.witness.unwrap_or_else(|| "_".to_owned())
                        ),
                    ));
                }
            }
            Ok(())
        });
        results.into_iter().collect()
    }
}

#[cfg(test)]
mod state_set_tests {
    use super::StateSet;
    use std::collections::BTreeSet;

    #[test]
    fn state_sets_form_a_lattice() {
        let names = |s: &str| s.split_whitespace().map(str::to_owned).collect::<BTreeSet<_>>();
        let all = names("A B C");
        let set = |s: &str| StateSet::new(names(s), &all);
        let (a, ab, bc, none, any) = (set("A"), set("A B"), set("B C"), set(""), StateSet::Any);
        assert_eq!(set("A B C"), any);
        assert_eq!(StateSet::new(BTreeSet::new(), &BTreeSet::new()), any);
        for s in [&a, &ab, &bc, &none, &any] {
            assert!(none.is_subset(s) && s.is_subset(s) && s.is_subset(&any));
            assert_eq!(s.join(&none, &all), *s);
            assert_eq!(s.intersect(&any), *s);
            assert_eq!(s.join(&any, &all), any);
            assert_eq!(s.subtract(s, &all), none);
        }
        assert!(a.is_subset(&ab) && !ab.is_subset(&a) && !any.is_subset(&ab));
        assert_eq!(a.join(&bc, &all), any);
        assert_eq!(ab.intersect(&bc), set("B"));
        assert_eq!(any.subtract(&a, &all), bc);
    }
}
