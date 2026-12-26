#![forbid(unsafe_code)]
//! Surface AST matching finalized `kayo-lang` (`docs/dsl-design.md` & `semantics/kayo-lang/spec/`).

use crate::lang::span::{LangError, Span};
use kayo_native_rt::KayoInt;

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Source module provenance recorded during multi-file `.kayo` loading.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ModuleInfo {
    /// Module identifier (e.g. `"ast"`, `"eval_base"`, `"main"`).
    pub id: String,
    /// Relative source filename/path (e.g. `"ast.kayo"`).
    pub rel_path: String,
    /// Direct `import` module identifiers in declaration order.
    pub imports: Vec<String>,
    /// Range of declarations in the merged source program.
    pub items: std::ops::Range<usize>,
    /// Explicit exports: this module's `pub` declarations and its `pub import` re-exports.
    pub exports: BTreeSet<DeclKey>,
    /// Exports re-exported by `pub import`, each to the module that declares it.
    pub reexports: BTreeMap<DeclKey, String>,
}

/// Declaration namespaces used by module resolution.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DeclNamespace {
    /// Constants referenced without a call.
    Constant,
    /// Functions, including generated functions.
    Value,
    /// World-2 queries.
    Query,
    /// Structs and enums.
    Type,
    /// Machines and compositions.
    Machine,
    /// Grammars.
    Grammar,
    /// Bidirectional mappings.
    Mapping,
    /// Laws.
    Law,
    /// External hook interfaces.
    Effect,
    /// Tape groups.
    Tapes,
    /// Token groups.
    Tokens,
    /// `abi` interfaces.
    Abi,
    /// Standalone `refinement` declarations.
    Refinement,
    /// `law_group` declarations and `use law_group` bindings.
    LawGroup,
    /// `relation` declarations.
    Relation,
}

/// Namespace and local declaration name.
pub type DeclKey = (DeclNamespace, String);

/// Published identity of a package: `[package] name` and `version` of its `kayo.toml`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct PackageId {
    /// `[package] name`.
    pub name: String,
    /// `[package] version`.
    pub version: String,
}

/// Owning module for each declaration.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct DeclModules(Box<DeclTables>);

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
#[serde(transparent)]
struct DeclTables {
    owners: BTreeMap<DeclNamespace, BTreeMap<String, String>>,
    /// Owner-qualified canonical name -> source spelling, for renamed declarations only.
    #[serde(skip)]
    spellings: BTreeMap<String, String>,
    /// Identity of each package, by loader package id (`""` is the package being compiled).
    #[serde(skip)]
    packages: BTreeMap<String, PackageId>,
}

impl DeclModules {
    #[doc(hidden)]
    #[must_use]
    pub fn get(&self, ns: DeclNamespace, name: &str) -> Option<&String> {
        self.0.owners.get(&ns)?.get(name)
    }

    pub(crate) fn insert(&mut self, (ns, name): DeclKey, owner: String) {
        self.0.owners
            .entry(ns)
            .or_default()
            .entry(name)
            .or_insert(owner);
    }

    /// Whether the program was loaded from modules, so that every declaration has an owner.
    pub(crate) fn is_tracked(&self) -> bool {
        !self.0.owners.is_empty()
    }

    pub(crate) fn record_spelling(&mut self, canonical: String, source: String) {
        self.0.spellings.insert(canonical, source);
    }

    /// `(canonical, source)` spelling of every declaration with an owner-qualified name.
    pub(crate) fn renamed(&self) -> &BTreeMap<String, String> {
        &self.0.spellings
    }

    /// `text` with every owner-qualified name (also inside a derived name such as
    /// `Step_m3lib__Inst`) replaced by `show(source_spelling, canonical)`.
    pub(crate) fn respell<'t>(
        &self,
        text: &'t str,
        show: impl Fn(&str, &str) -> String,
    ) -> std::borrow::Cow<'t, str> {
        let mut hits: Vec<(&String, &String)> = self.0
            .spellings
            .iter()
            .filter(|(canonical, _)| text.contains(canonical.as_str()))
            .collect();
        if hits.is_empty() {
            return std::borrow::Cow::Borrowed(text);
        }
        hits.sort_by_key(|(canonical, _)| std::cmp::Reverse(canonical.len()));
        let mut out = text.to_owned();
        for (canonical, source) in hits {
            if out.contains(canonical.as_str()) {
                out = out.replace(canonical, &show(source, canonical));
            }
        }
        std::borrow::Cow::Owned(out)
    }

    /// Name of a declaration as written in its source module.
    #[must_use]
    pub fn source_name<'t>(&self, canonical: &'t str) -> std::borrow::Cow<'t, str> {
        self.respell(canonical, |source, _| source.to_owned())
    }

    pub(crate) fn set_package(&mut self, loader_id: String, id: PackageId) {
        self.0.packages.insert(loader_id, id);
    }

    /// Identity of the package a loader package id names (`""` is the package being compiled).
    #[must_use]
    pub fn package(&self, loader_id: &str) -> Option<&PackageId> {
        self.0.packages.get(loader_id)
    }
}

/// Top-level parsed `.kayo` module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Program {
    /// World-1 & World-2 declarations.
    pub items: Vec<TopItem>,
    /// Named World-2 `test` blocks (ignored on module import).
    pub tests: Vec<TestDecl>,
    /// Topologically sorted source modules, the entry module last (empty for single-string parses).
    pub modules: Vec<ModuleInfo>,
    /// Declaration namespace and name -> owning module identifier (empty for single-string parses).
    pub decl_modules: DeclModules,
    /// Declarations explicitly marked `pub` (mapped to Lean `@[expose]` and enforced on explicit imports).
    pub pub_decls: BTreeSet<DeclKey>,
}

impl Program {
    /// Public surface of the entry module: its own `pub` declarations and its `pub import`
    /// re-exports, by canonical name.
    ///
    /// Unlike [`Self::pub_decls`], this excludes `pub` declarations of other modules that the
    /// entry module does not re-export.
    #[must_use]
    pub fn entry_exports(&self) -> &BTreeSet<DeclKey> {
        self.modules.last().map_or(&self.pub_decls, |entry| &entry.exports)
    }
}

/// Top-level declaration item.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum TopItem {
    /// `[pub] import [pkg::]mod::{a, b};`
    Import {
        /// `pub import` re-exports the imported names from the importing module.
        is_pub: bool,
        /// Dependency package (`None` for a module of the current package). Loading resolves it
        /// to the package identifier of the dependency it names.
        package: Option<String>,
        /// Module name.
        module: String,
        /// Imported item names (empty means all public items).
        names: Vec<String>,
        /// Source span.
        span: Span,
    },
    /// `const NAME: Type = Expr;`
    Const {
        /// Constant name.
        name: String,
        /// Declared type.
        ty: TypeExpr,
        /// Constant initializer expression.
        value: Expr,
        /// Source span.
        span: Span,
    },
    /// `struct Name[<T>] { fields }`
    Struct(StructDecl),
    /// `enum Name[<T>] { variants }`
    Enum(EnumDecl),
    /// `[#[decreases(expr)]] [pub [transparent]] [partial] fn name(params) -> Ret [requires e] { body }`
    Fn(Box<FnDecl>),
    /// `tapes Group { decls }`
    TapesGroup {
        /// Group name.
        name: String,
        /// Tape declarations (may include `..OtherGroup` spreads).
        decls: Vec<TapeDecl>,
        /// Source span.
        span: Span,
    },
    /// `effect Name { fn ...; law ...; }` (`kind` is [`IfaceKind::Effect`]).
    Effect(HookDecl),
    /// `abi Name<Generics> { fn ...; rule ...(); law ...; }` (`kind` is [`IfaceKind::Abi`]).
    Abi(HookDecl),
    /// `law name: LawBody;` or `premise name: LawBody;`
    Law(LawDecl),
    /// `law_group name@"ver" { laws and premises }`
    LawGroup(LawGroupDecl),
    /// `use law_group [pkg::]mod::name@"ver";`
    UseLawGroup(UseLawGroupDecl),
    /// `[#[proof_only]] relation name(params);`
    Relation(RelationDecl),
    /// `refinement Name<Generics> : Impl => Spec { ... } [using ...];`
    Refinement(Box<RefinementDecl>),
    /// `mapping name : Src <-> Dst { arms }`
    Mapping(MappingDecl),
    /// `tokens Group { entries }`
    TokensGroup {
        /// Token group name.
        name: String,
        /// Token declarations and `..BaseGroup` spreads in declaration order.
        entries: Vec<TokenGroupEntry>,
        /// Source span.
        span: Span,
    },
    /// `grammar Name : Source <-> AstType { decls }`
    Grammar(GrammarDeclBlock),
    /// `machine Name<Generics> [: Abi] [Effects] [emits Ev] { items }`
    Machine(MachineDecl),
    /// `query name(params) -> Ret { body }`
    Query(QueryDecl),
}

/// Type expression.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum TypeExpr {
    /// `Unit`
    Unit,
    /// `Bool`
    Bool,
    /// `U8`
    U8,
    /// `U16`
    U16,
    /// `U32`
    U32,
    /// `U64`
    U64,
    /// `I64`
    I64,
    /// `U256`
    U256,
    /// `F32` (IEEE-754 binary32)
    F32,
    /// `F64` (IEEE-754 binary64)
    F64,
    /// `Int`
    Int,
    /// `Str`
    Str,
    /// `Bytes`
    Bytes,
    /// `Option<T>`
    Option(Box<TypeExpr>),
    /// `Result<T, E>`
    Result(Box<TypeExpr>, Box<TypeExpr>),
    /// `List<T>`
    List(Box<TypeExpr>),
    /// `Trace<M>`
    Trace(Box<TypeExpr>),
    /// `Map<K, V>`
    Map(Box<TypeExpr>, Box<TypeExpr>),
    /// `Set<T>`
    Set(Box<TypeExpr>),
    /// `Pool<M>` (auto-keyed dynamic machine collection inside `tapes`)
    Pool(Box<TypeExpr>),
    /// Right-nested pair representation. The last field indicates whether the
    /// right child continues this tuple, distinguishing (A, B, C) from (A, (B, C)).
    Tuple(Box<TypeExpr>, Box<TypeExpr>, bool),
    /// User-defined or generic type `Name` / `Name<T, ...>`
    Named(String, Vec<TypeExpr>),
    /// Type-level natural number argument (e.g. `32` in `ChipAbi<32>`, `N + 1` in `BitVec<N + 1>`).
    ConstNat(ConstNatExpr),
    /// Machine type restricted to the named states: `Conn::Open`, `Fifo<4>::{Ready, Full}`.
    ///
    /// `Conn::Open` and `Conn::{Open}` are one type, and so are two spellings of one set.
    MachineStates(Box<TypeExpr>, AdmittedStates),
}

/// The states that a [`TypeExpr::MachineStates`] admits.
///
/// Dereferences to the states of the machine itself.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize)]
pub struct AdmittedStates {
    own: BTreeSet<String>,
    /// The proper state sets in the generic arguments of the machine, by the path of child indices
    /// from the list of arguments to the restricted machine.
    ///
    /// Only a Core type has them. The name of the representation `struct` of `Sw<Conn::Open>`
    /// replaces the arguments, and every state set of an argument has the same representation.
    ///
    /// `None` for an empty map, in a box that keeps [`TypeExpr`] small.
    #[serde(skip_serializing_if = "Option::is_none")]
    in_args: Option<Box<StatesByPath>>,
}

/// State sets by the path of child indices to the restricted machine.
type StatesByPath = BTreeMap<Vec<usize>, BTreeSet<String>>;

impl AdmittedStates {
    /// The states `own`, and the state sets `in_args` in the generic arguments.
    #[must_use]
    pub fn with_args(
        own: BTreeSet<String>,
        in_args: BTreeMap<Vec<usize>, BTreeSet<String>>,
    ) -> Self {
        let in_args = (!in_args.is_empty()).then(|| Box::new(in_args));
        Self { own, in_args }
    }

    /// The state sets in the generic arguments `args` of a machine that itself may be in any state.
    #[must_use]
    pub fn of_args(args: &[TypeExpr]) -> Self {
        let mut in_args = BTreeMap::new();
        for (path, states) in TypeExpr::Named(String::new(), args.to_vec()).state_sets() {
            for (inner, own) in states.in_args() {
                in_args.insert([path.as_slice(), inner].concat(), own.clone());
            }
            if !states.is_empty() {
                in_args.insert(path, states.own);
            }
        }
        Self::with_args(BTreeSet::new(), in_args)
    }

    /// The state sets in the generic arguments that the representation of the machine omits.
    #[must_use]
    pub fn in_args(&self) -> &BTreeMap<Vec<usize>, BTreeSet<String>> {
        static NONE: StatesByPath = BTreeMap::new();
        self.in_args.as_deref().unwrap_or(&NONE)
    }

    /// The generic arguments `args` of the machine, restricted by [`Self::in_args`].
    #[must_use]
    pub fn restrict_args(&self, args: &[TypeExpr]) -> Vec<TypeExpr> {
        let mut args = args.to_vec();
        // A path precedes the longer paths that it starts, so the reverse order restricts a type
        // before the type around it, and no restriction is on the way to a later place.
        for (path, own) in self.in_args().iter().rev() {
            let place = path.split_first().and_then(|(first, rest)| {
                let arg = args.get_mut(*first)?;
                rest.iter().try_fold(arg, |t, i| t.children_mut().nth(*i))
            });
            if let Some(place) = place {
                let machine = std::mem::replace(place, TypeExpr::Unit);
                *place = TypeExpr::MachineStates(Box::new(machine), own.clone().into());
            }
        }
        args
    }
}

impl From<BTreeSet<String>> for AdmittedStates {
    fn from(own: BTreeSet<String>) -> Self {
        Self::with_args(own, BTreeMap::new())
    }
}

impl FromIterator<String> for AdmittedStates {
    fn from_iter<I: IntoIterator<Item = String>>(states: I) -> Self {
        states.into_iter().collect::<BTreeSet<_>>().into()
    }
}

impl std::ops::Deref for AdmittedStates {
    type Target = BTreeSet<String>;

    fn deref(&self) -> &Self::Target {
        &self.own
    }
}

/// Canonical linear Presburger expression over `const N: Nat` generic parameters.
///
/// The value is `constant + Σ coeff·name` over the entries of `terms`.
/// Every constructor and operation normalizes the representation:
/// terms with a zero coefficient are removed and `terms` is kept sorted by name,
/// so structural equality coincides with equality of linear forms
/// (`N + 0 == N`, `(N + 1) - 1 == N`, `(N + 2) + (M - 2) == M + N`).
/// Arithmetic is checked; an `i64` overflow yields `None` rather than wrapping.
///
/// Normalization erases how the form was written, so [`Self::differences`] keeps every
/// subtraction whose result may be negative, such as `N - 1` in `N - 1 + 1`.
/// The differences are an obligation of the checker, not a part of the value:
/// equality, order, hashing and serialization ignore them.
///
/// The parser cannot store every written expression in `i64` parts, and normalization erases a name
/// whose terms cancel. [`Self::written`] keeps such an expression until the const pass resolves its
/// names and refuses a value that does not fit.
#[derive(Clone, Default, Serialize, Deserialize)]
#[serde(from = "ConstNatExprRepr")]
pub struct ConstNatExpr {
    constant: i64,
    terms: BTreeMap<String, i64>,
    #[serde(skip)]
    notes: Option<Box<NatNotes>>,
}

/// What the normal form of a [`ConstNatExpr`] does not keep of the written expression.
#[derive(Clone, Default)]
struct NatNotes {
    differences: Vec<ConstNatExpr>,
    written: Option<WideNat>,
}

impl std::fmt::Debug for ConstNatExpr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut out = f.debug_struct("ConstNatExpr");
        out.field("constant", &self.constant).field("terms", &self.terms);
        if let Some(notes) = &self.notes {
            out.field("differences", &notes.differences).field("written", &notes.written);
        }
        out.finish()
    }
}

impl PartialEq for ConstNatExpr {
    fn eq(&self, other: &Self) -> bool {
        self.constant == other.constant && self.terms == other.terms
    }
}

impl Eq for ConstNatExpr {}

impl PartialOrd for ConstNatExpr {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ConstNatExpr {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.constant, &self.terms).cmp(&(other.constant, &other.terms))
    }
}

impl std::hash::Hash for ConstNatExpr {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.constant.hash(state);
        self.terms.hash(state);
    }
}

/// Unnormalized serde representation of [`ConstNatExpr`]; normalized on deserialization.
#[derive(Deserialize)]
struct ConstNatExprRepr {
    constant: i64,
    terms: BTreeMap<String, i64>,
}

impl From<ConstNatExprRepr> for ConstNatExpr {
    fn from(repr: ConstNatExprRepr) -> Self {
        Self::from_parts(repr.constant, repr.terms)
    }
}

impl ConstNatExpr {
    /// Builds a normalized expression from a constant and `(name -> coeff)` terms,
    /// dropping zero-coefficient terms.
    #[must_use]
    pub fn from_parts(constant: i64, mut terms: BTreeMap<String, i64>) -> Self {
        terms.retain(|_, coeff| *coeff != 0);
        Self {
            constant,
            terms,
            ..Self::default()
        }
    }

    /// Literal `n`; `None` when `n` exceeds `i64::MAX`.
    #[must_use]
    pub fn lit(n: u64) -> Option<Self> {
        Some(Self::from_parts(i64::try_from(n).ok()?, BTreeMap::new()))
    }

    /// Single const parameter reference `name` (coefficient `1`).
    #[must_use]
    pub fn var(name: String) -> Self {
        Self::from_parts(0, BTreeMap::from([(name, 1)]))
    }

    /// The written expression, when this form does not keep all of its names and numbers.
    pub(crate) fn written(&self) -> Option<&WideNat> {
        self.notes.as_ref()?.written.as_ref()
    }

    /// This form with unbounded numbers.
    pub(crate) fn widen(&self) -> WideNat {
        self.written().cloned().unwrap_or_else(|| WideNat {
            constant: self.constant.into(),
            terms: self.terms.iter().map(|(v, c)| (v.clone(), (*c).into())).collect(),
            differences: self.differences().iter().map(Self::widen).collect(),
        })
    }

    /// Constant part of the linear form.
    #[must_use]
    pub const fn constant(&self) -> i64 {
        self.constant
    }

    /// Non-zero `(const_param_name -> coeff)` terms, sorted by name.
    #[must_use]
    pub const fn terms(&self) -> &BTreeMap<String, i64> {
        &self.terms
    }

    /// Subtractions in the written expression whose result may be negative, innermost first.
    #[must_use]
    pub fn differences(&self) -> &[Self] {
        self.notes.as_ref().map_or(&[], |n| &n.differences)
    }

    /// `true` when the form is non-negative for every value of its parameters.
    #[must_use]
    pub fn is_non_negative(&self) -> bool {
        self.constant >= 0 && self.terms.values().all(|coeff| *coeff >= 0)
    }

    /// The first part of the expression that may be negative: one of [`Self::differences`], or the
    /// expression itself.
    #[must_use]
    pub fn possibly_negative(&self) -> Option<&Self> {
        self.differences()
            .iter()
            .chain([self])
            .find(|e| !e.is_non_negative())
    }

    /// `self + other`; `None` on `i64` overflow.
    #[must_use]
    pub fn add(&self, other: &Self) -> Option<Self> {
        self.widen().add(other.widen()).narrow()
    }

    /// `self - other`; `None` on `i64` overflow.
    #[must_use]
    pub fn sub(&self, other: &Self) -> Option<Self> {
        self.widen().sub(other.widen()).narrow()
    }

    /// `k * self`; `None` on `i64` overflow.
    #[must_use]
    pub fn scale(&self, k: i64) -> Option<Self> {
        self.widen().scale(&k.into()).narrow()
    }

    /// Evaluates under `env`; `None` when a parameter is unbound,
    /// the result is negative or exceeds `u64::MAX`, or an intermediate overflows.
    #[must_use]
    pub fn eval(&self, env: &BTreeMap<String, u64>) -> Option<u64> {
        let mut acc = i128::from(self.constant);
        for (name, coeff) in &self.terms {
            let value = i128::from(*env.get(name)?);
            acc = acc.checked_add(i128::from(*coeff).checked_mul(value)?)?;
        }
        u64::try_from(acc).ok()
    }

    /// Literal value when the expression has no parameter terms and a non-negative constant.
    #[must_use]
    pub fn is_lit(&self) -> Option<u64> {
        if self.terms.is_empty() {
            u64::try_from(self.constant).ok()
        } else {
            None
        }
    }

    /// Const parameter names referenced with a non-zero coefficient, sorted.
    pub fn vars(&self) -> impl Iterator<Item = &str> {
        self.terms.keys().map(String::as_str)
    }

    /// Substitutes const parameters by linear expressions: every term `coeff·name` for which
    /// `lookup(name)` returns `Some(e)` is replaced by `coeff·e`; other terms are kept.
    /// `None` when a constant or coefficient of the result does not fit `i64`; the order of the
    /// terms never matters.
    ///
    /// A difference that is non-negative after the substitution is dropped; the differences of the
    /// replacements are kept.
    #[must_use]
    pub fn subst(&self, mut lookup: impl FnMut(&str) -> Option<Self>) -> Option<Self> {
        self.widen().subst(|name| lookup(name).map(|e| e.widen())).narrow()
    }

    /// `true` when the expression mentions no const parameter.
    #[must_use]
    pub fn is_closed(&self) -> bool {
        self.terms.is_empty()
    }

    /// Renames const parameters via `rename`, merging terms that map to the same name.
    /// `None` on `i64` overflow while merging.
    #[must_use]
    pub fn rename_vars(&self, mut rename: impl FnMut(&str) -> String) -> Option<Self> {
        let renamed = self.widen().subst(|name| Some(WideNat::var(rename(name))));
        if self.written().is_some() {
            Some(renamed.into_expr())
        } else {
            renamed.narrow()
        }
    }
}

/// [`ConstNatExpr`] with unbounded numbers.
///
/// A name whose terms cancel keeps the coefficient zero, so `terms` holds every written name.
#[derive(Clone, Debug, Default)]
pub(crate) struct WideNat {
    constant: KayoInt,
    terms: BTreeMap<String, KayoInt>,
    differences: Vec<Self>,
}

impl WideNat {
    pub(crate) fn lit(n: KayoInt) -> Self {
        Self {
            constant: n,
            ..Self::default()
        }
    }

    pub(crate) fn var(name: String) -> Self {
        Self {
            terms: BTreeMap::from([(name, 1_i64.into())]),
            ..Self::default()
        }
    }

    /// Every written name, sorted.
    pub(crate) fn names(&self) -> impl Iterator<Item = &str> {
        self.terms.keys().map(String::as_str)
    }

    /// Every written name whose terms cancel, sorted.
    pub(crate) fn cancelled(&self) -> impl Iterator<Item = &str> {
        self.terms
            .iter()
            .filter(|(_, c)| **c == KayoInt::default())
            .map(|(v, _)| v.as_str())
    }

    fn is_closed(&self) -> bool {
        self.cancelled().count() == self.terms.len()
    }

    fn is_non_negative(&self) -> bool {
        !self.constant.negative() && self.terms.values().all(|c| !c.negative())
    }

    pub(crate) fn add(mut self, other: Self) -> Self {
        self.add_scaled(&1_i64.into(), other);
        self
    }

    pub(crate) fn sub(mut self, other: Self) -> Self {
        self.add_scaled(&(-1_i64).into(), other);
        if !self.is_non_negative() {
            self.differences.push(Self {
                constant: self.constant.clone(),
                terms: self.terms.clone(),
                differences: Vec::new(),
            });
        }
        self
    }

    /// `self * other`; `None` when both factors depend on a name.
    pub(crate) fn mul(self, other: Self) -> Option<Self> {
        let (k, mut e) = if self.is_closed() {
            (self, other)
        } else if other.is_closed() {
            (other, self)
        } else {
            return None;
        };
        for name in k.terms.into_keys() {
            e.terms.entry(name).or_default();
        }
        Some(e.scale(&k.constant))
    }

    fn scale(mut self, k: &KayoInt) -> Self {
        self.constant = self.constant * k.clone();
        for c in self.terms.values_mut() {
            *c = std::mem::take(c) * k.clone();
        }
        self
    }

    /// `self += k * other`, with the differences of `other`.
    fn add_scaled(&mut self, k: &KayoInt, other: Self) {
        self.constant = std::mem::take(&mut self.constant) + k.clone() * other.constant;
        for (name, c) in other.terms {
            let slot = self.terms.entry(name).or_default();
            *slot = std::mem::take(slot) + k.clone() * c;
        }
        self.differences.extend(other.differences);
    }

    /// Replaces each name for which `lookup` returns a form. A difference that is then non-negative
    /// is dropped, and the differences of the replacements are kept.
    pub(crate) fn subst(&self, mut lookup: impl FnMut(&str) -> Option<Self>) -> Self {
        let mut out = self.subst_form(&mut lookup);
        for d in &self.differences {
            let mut d = d.subst_form(&mut lookup);
            if !d.is_non_negative() {
                d.differences.clear();
                out.differences.push(d);
            }
        }
        out
    }

    fn subst_form(&self, lookup: &mut dyn FnMut(&str) -> Option<Self>) -> Self {
        let mut out = Self::lit(self.constant.clone());
        for (name, k) in &self.terms {
            out.add_scaled(k, lookup(name).unwrap_or_else(|| Self::var(name.clone())));
        }
        out
    }

    /// The normal form; `None` when a number of it or of a difference does not fit `i64`.
    pub(crate) fn narrow(&self) -> Option<ConstNatExpr> {
        let int = |n: &KayoInt| i64::try_from(n.clone()).ok();
        let terms = self
            .terms
            .iter()
            .map(|(v, c)| Some((v.clone(), int(c)?)))
            .collect::<Option<_>>()?;
        let differences: Vec<_> =
            self.differences.iter().map(Self::narrow).collect::<Option<_>>()?;
        let mut out = ConstNatExpr::from_parts(int(&self.constant)?, terms);
        if !differences.is_empty() {
            out.notes = Some(Box::new(NatNotes {
                differences,
                written: None,
            }));
        }
        Some(out)
    }

    /// The type argument that spells this expression, for the const pass to resolve.
    pub(crate) fn into_expr(self) -> ConstNatExpr {
        match self.narrow() {
            Some(e) if self.cancelled().next().is_none() => e,
            narrowed => {
                let mut out = narrowed.unwrap_or_default();
                out.notes.get_or_insert_default().written = Some(self);
                out
            }
        }
    }
}

impl std::fmt::Display for WideNat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let zero = KayoInt::default();
        let terms = self.terms.iter().filter(|(_, c)| **c != zero);
        fmt_linear(f, &self.constant, terms.map(|(name, c)| (name, c.clone())))
    }
}

impl std::fmt::Display for ConstNatExpr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(written) = self.written() {
            return written.fmt(f);
        }
        fmt_linear(
            f,
            &self.constant.into(),
            self.terms.iter().map(|(name, c)| (name, (*c).into())),
        )
    }
}

/// Writes `constant + Σ coeff·name` with the terms first.
pub(crate) fn fmt_linear(
    f: &mut std::fmt::Formatter<'_>,
    constant: &KayoInt,
    terms: impl Iterator<Item = (impl std::fmt::Display, KayoInt)>,
) -> std::fmt::Result {
    let zero = KayoInt::default();
    let magnitude = |n: &KayoInt| if *n < zero { -n.clone() } else { n.clone() };
    let mut first = true;
    for (name, coeff) in terms {
        f.write_str(match (first, coeff < zero) {
            (true, false) => "",
            (true, true) => "-",
            (false, false) => " + ",
            (false, true) => " - ",
        })?;
        let m = magnitude(&coeff);
        if m == KayoInt::from(1_i64) {
            write!(f, "{name}")?;
        } else {
            write!(f, "{m} * {name}")?;
        }
        first = false;
    }
    if first {
        write!(f, "{constant}")
    } else if *constant > zero {
        write!(f, " + {constant}")
    } else if *constant < zero {
        write!(f, " - {}", magnitude(constant))
    } else {
        Ok(())
    }
}

impl TypeExpr {
    /// The type without its machine state sets: the type of the runtime representation, which
    /// layouts, decoders and ABIs read.
    #[must_use]
    pub fn erased_states(&self) -> Self {
        let mut t = self.clone();
        t.erase_states();
        t
    }

    /// Replaces every machine state set in the type by its machine.
    pub fn erase_states(&mut self) {
        while let Self::MachineStates(m, _) = self {
            *self = std::mem::replace(&mut **m, Self::Unit);
        }
        self.children_mut().for_each(Self::erase_states);
    }

    /// The type without the state set of the machine itself; the types inside keep theirs.
    #[must_use]
    pub fn unrestricted(&self) -> &Self {
        let mut t = self;
        while let Self::MachineStates(m, _) = t {
            t = m;
        }
        t
    }

    /// Joins the state set of a machine with the state sets of its arguments when each is in a
    /// [`Self::MachineStates`] of its own.
    pub(crate) fn join_state_sets(&mut self) {
        let Self::MachineStates(machine, states) = self else { return };
        let Self::MachineStates(inner, in_args) = &mut **machine else { return };
        if in_args.is_empty() && states.in_args().is_empty() {
            states.in_args = in_args.in_args.take();
            let inner = std::mem::replace(&mut **inner, Self::Unit);
            **machine = inner;
        }
    }

    /// `true` when a machine state set restricts the type or a type inside it.
    #[must_use]
    pub fn has_state_sets(&self) -> bool {
        let mut found = false;
        super::instantiate::visit_types(self, &mut |t| {
            found |= matches!(t, Self::MachineStates(..));
        });
        found
    }

    /// The state sets in the type, each with the path of child indices from the type to the
    /// restricted machine. A state set itself adds no index.
    #[must_use]
    pub fn state_sets(&self) -> BTreeMap<Vec<usize>, AdmittedStates> {
        fn collect(
            t: &mut TypeExpr,
            path: &mut Vec<usize>,
            out: &mut BTreeMap<Vec<usize>, AdmittedStates>,
        ) {
            if let TypeExpr::MachineStates(m, states) = t {
                out.insert(path.clone(), states.clone());
                return collect(m, path, out);
            }
            for (i, child) in t.children_mut().enumerate() {
                path.push(i);
                collect(child, path, out);
                path.pop();
            }
        }
        let mut out = BTreeMap::new();
        collect(&mut self.clone(), &mut Vec::new(), &mut out);
        out
    }

    /// Direct components of the type, in source order.
    pub(crate) fn children_mut(&mut self) -> impl Iterator<Item = &mut Self> {
        let (first, second, rest): (_, _, &mut [Self]) = match self {
            Self::Option(a)
            | Self::List(a)
            | Self::Trace(a)
            | Self::Set(a)
            | Self::Pool(a)
            | Self::MachineStates(a, _) => (Some(&mut **a), None, &mut []),
            Self::Result(a, b) | Self::Map(a, b) | Self::Tuple(a, b, _) => {
                (Some(&mut **a), Some(&mut **b), &mut [])
            }
            Self::Named(_, args) => (None, None, args),
            Self::Unit
            | Self::Bool
            | Self::U8
            | Self::U16
            | Self::U32
            | Self::U64
            | Self::I64
            | Self::U256
            | Self::F32
            | Self::F64
            | Self::Int
            | Self::Str
            | Self::Bytes
            | Self::ConstNat(_) => (None, None, &mut []),
        };
        first.into_iter().chain(second).chain(rest)
    }

    #[doc(hidden)]
    #[must_use]
    pub fn pair(left: Box<Self>, right: Box<Self>) -> Self {
        Self::Tuple(left, right, false)
    }

    /// Resolve a tuple projection index `idx` on a right-nested `TypeExpr::Tuple`,
    /// returning `(element_type, binary_projection_path)` where each entry is `"0"` or `"1"`.
    /// Respects the `is_tail` flag so `(A, B, C).1` resolves to `(B, ["1", "0"])` and
    /// `(A, B, C).2` resolves to `(C, ["1", "1"])`, whereas `(A, (B, C)).1` resolves to
    /// `((B, C), ["1"])` and `(A, (B, C)).2` returns `None`.
    #[must_use]
    pub fn tuple_elem_path(&self, idx: usize) -> Option<(&Self, Vec<&'static str>)> {
        let mut cur = self;
        let mut rem = idx;
        let mut path = Vec::new();
        while let Self::Tuple(a, b, more) = cur {
            if rem == 0 {
                path.push("0");
                return Some((a.as_ref(), path));
            }
            if rem == 1 && !*more {
                path.push("1");
                return Some((b.as_ref(), path));
            }
            if *more {
                path.push("1");
                cur = b.as_ref();
                rem -= 1;
            } else {
                return None;
            }
        }
        None
    }
}

/// Struct field declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FieldDecl {
    /// Field name.
    pub name: String,
    /// Field type.
    pub ty: TypeExpr,
    /// Source span.
    pub span: Span,
}

/// Delivery / consumption linearity discipline on a `struct` type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize)]
pub enum Linearity {
    /// Default copyable / broadcast value (0..N uses).
    #[default]
    Copyable,
    /// `affine struct`: must be consumed at most once (0 or 1 use; explicit `discard(x)` allowed).
    Affine,
    /// `linear struct`: must be consumed exactly once (`discard(x)` forbidden).
    Linear,
}

/// `[linear | affine] struct` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StructDecl {
    /// Struct name.
    pub name: String,
    /// Linearity qualifier (`Copyable`, `Affine`, or `Linear`).
    pub linearity: Linearity,
    /// Generic parameters.
    pub generic_params: Vec<GenericParam>,
    /// Struct fields.
    pub fields: Vec<FieldDecl>,
    /// Source span.
    pub span: Span,
}

impl StructDecl {
    /// Names of the generic parameters, in declaration order.
    #[must_use]
    pub fn generic_param_names(&self) -> Vec<String> {
        GenericParam::names(&self.generic_params)
    }

    /// Whether `name` is one of the generic parameters.
    #[must_use]
    pub fn has_generic_param(&self, name: &str) -> bool {
        self.generic_params.iter().any(|p| p.name() == name)
    }
}

/// Enum / machine-state variant payload shape.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum VariantKind {
    /// Unit variant: `Halted`
    Unit,
    /// Tuple variant: `Add(Arith, Arith)`
    Tuple(Vec<TypeExpr>),
    /// Struct variant: `Ld { dst: U8, src: U8 }`
    Struct(Vec<FieldDecl>),
}

/// Variant declaration inside an `enum` or `states { ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VariantDecl {
    /// Variant name.
    pub name: String,
    /// Whether marked `terminal` inside `states { ... }` (auto-pruned by `Pool<M>`).
    pub is_terminal: bool,
    /// Variant payload kind.
    pub kind: VariantKind,
    /// Source span.
    pub span: Span,
}

/// `enum` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EnumDecl {
    /// Enum name.
    pub name: String,
    /// Generic parameters.
    pub generic_params: Vec<GenericParam>,
    /// Variants.
    pub variants: Vec<VariantDecl>,
    /// Source span.
    pub span: Span,
}

impl EnumDecl {
    /// Names of the generic parameters, in declaration order.
    #[must_use]
    pub fn generic_param_names(&self) -> Vec<String> {
        GenericParam::names(&self.generic_params)
    }

    /// Whether `name` is one of the generic parameters.
    #[must_use]
    pub fn has_generic_param(&self, name: &str) -> bool {
        self.generic_params.iter().any(|p| p.name() == name)
    }
}

/// Function / query / law parameter.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Param {
    /// Parameter name.
    pub name: String,
    /// Parameter type.
    pub ty: TypeExpr,
    /// Source span.
    pub span: Span,
}

/// Pure or partial function declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FnDecl {
    /// Function name.
    pub name: String,
    /// Generic parameters.
    pub generic_params: Vec<GenericParam>,
    /// Whether marked `transparent fn` (body is part of the reviewed interface).
    pub is_transparent: bool,
    /// Whether marked `partial fn`.
    pub is_partial: bool,
    /// Optional termination measure from `#[decreases(expr)]`.
    pub decreases: Option<Expr>,
    /// Optional refinement precondition (`requires expr`).
    pub requires: Option<Expr>,
    /// Parameters.
    pub params: Vec<Param>,
    /// Return type.
    pub ret_ty: TypeExpr,
    /// Body expression.
    pub body: Expr,
    /// Source span.
    pub span: Span,
}

impl FnDecl {
    /// Names of the generic parameters, in declaration order.
    #[must_use]
    pub fn generic_param_names(&self) -> Vec<String> {
        GenericParam::names(&self.generic_params)
    }

    /// Whether `name` is one of the generic parameters.
    #[must_use]
    pub fn has_generic_param(&self, name: &str) -> bool {
        self.generic_params.iter().any(|p| p.name() == name)
    }
}

/// Tape declaration inside `tapes Group { ... }` or `machine { tapes { ... } }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum TapeDecl {
    /// Mutable or `readonly` tape `name: Type`.
    Field {
        /// Tape name.
        name: String,
        /// Whether marked `readonly`.
        readonly: bool,
        /// Tape type.
        ty: TypeExpr,
        /// Source span.
        span: Span,
    },
    /// Disjoint spread `..GroupName`.
    Spread {
        /// Referenced tape group name.
        group: String,
        /// Source span.
        span: Span,
    },
}

/// Spelling of an interface declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum IfaceKind {
    /// `effect Name { ... }`: external hook capability.
    Effect,
    /// `abi Name { ... }`: security-agnostic machine interface.
    Abi,
}

/// Generic parameter on a declaration header.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum GenericParam {
    /// `T` or `S: StepAbi`
    Type {
        /// Parameter name.
        name: String,
        /// Optional `abi` bound.
        abi_bound: Option<TypeExpr>,
        /// Source span.
        span: Span,
    },
    /// `const N: Nat` or `const N: Nat >= min`
    ConstNat {
        /// Parameter name.
        name: String,
        /// Least accepted value (`0` when unbounded).
        min: u64,
        /// Source span.
        span: Span,
    },
    /// `R: Impl => Spec`
    RefBound {
        /// Parameter name.
        name: String,
        /// Implementation side of the bound.
        impl_ty: TypeExpr,
        /// Specification side of the bound.
        spec_ty: TypeExpr,
        /// Source span.
        span: Span,
    },
}

impl GenericParam {
    /// Unbounded type parameter `name`.
    #[must_use]
    pub const fn unbounded(name: String, span: Span) -> Self {
        Self::Type {
            name,
            abi_bound: None,
            span,
        }
    }

    /// Names of `params`, in declaration order.
    #[must_use]
    pub fn names(params: &[Self]) -> Vec<String> {
        params.iter().map(|p| p.name().to_owned()).collect()
    }

    /// Parameter name.
    #[must_use]
    pub fn name(&self) -> &str {
        match self {
            Self::Type { name, .. } | Self::ConstNat { name, .. } | Self::RefBound { name, .. } => {
                name
            }
        }
    }

    /// Source span.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Type { span, .. } | Self::ConstNat { span, .. } | Self::RefBound { span, .. } => {
                *span
            }
        }
    }
}

/// Unified `effect` / `abi` interface declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HookDecl {
    /// Interface name.
    pub name: String,
    /// Declaration spelling.
    pub kind: IfaceKind,
    /// Generic parameters.
    pub generic_params: Vec<GenericParam>,
    /// Operations.
    pub fns: Vec<HookFnSig>,
    /// `rule name(params) [-> Ret];` signatures (always empty for [`IfaceKind::Effect`]).
    pub rules: Vec<AbiRuleSig>,
    /// Algebraic laws.
    pub laws: Vec<LawDecl>,
    /// Source span.
    pub span: Span,
}

/// `rule name(params) [-> Ret];` signature inside an `abi`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbiRuleSig {
    /// Rule name.
    pub name: String,
    /// Parameters.
    pub params: Vec<Param>,
    /// Optional return type.
    pub ret_ty: Option<TypeExpr>,
    /// Source span.
    pub span: Span,
}

/// Signature of a foreign hook function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HookFnSig {
    /// Operation name.
    pub name: String,
    /// Parameters.
    pub params: Vec<Param>,
    /// Return type.
    pub ret_ty: TypeExpr,
    /// `#[functional]`: the operation is a deterministic function of its arguments, so it may
    /// appear in the condition of a rule-local `requires … else` / `let … else` clause.
    pub functional: bool,
    /// Source span.
    pub span: Span,
}

/// `law` or `premise` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LawDecl {
    /// Law name.
    pub name: String,
    /// Whether spelled `premise` (an unproved assumption).
    pub is_premise: bool,
    /// Law body.
    pub body: LawBody,
    /// `using G@"ver" [except { L }]` activations.
    pub using_groups: Vec<UsingLawGroup>,
    /// Source span.
    pub span: Span,
}

/// `using G@"ver" [except { L, ... }]` activation of a law group.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UsingLawGroup {
    /// Law group name bound in scope.
    pub group: String,
    /// Pinned law group version.
    pub version: String,
    /// Excluded member laws.
    pub except: Vec<String>,
    /// Source span.
    pub span: Span,
}

/// `law_group name@"ver" { laws and premises }` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LawGroupDecl {
    /// Law group name.
    pub name: String,
    /// Law group version.
    pub version: String,
    /// Member laws and premises.
    pub laws: Vec<LawDecl>,
    /// Source span.
    pub span: Span,
}

/// `use law_group [pkg::]mod::name@"ver";` binding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UseLawGroupDecl {
    /// Dependency package name (`None` for a module of the current package).
    pub package: Option<String>,
    /// Module name.
    pub module: String,
    /// Law group name.
    pub name: String,
    /// Pinned law group version.
    pub version: String,
    /// Source span.
    pub span: Span,
}

/// `[#[proof_only]] relation name(params);` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RelationDecl {
    /// Relation name.
    pub name: String,
    /// Relation parameters.
    pub params: Vec<Param>,
    /// Whether marked `#[proof_only]` (an existential witness, never executable).
    pub proof_only: bool,
    /// Source span.
    pub span: Span,
}

/// Tape-qualified rule reference `tape.rule` inside `refinement { crash = { ... }; }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CrashRuleRef {
    /// Tape of the implementation machine.
    pub tape: String,
    /// Rule of the tape's machine.
    pub rule: String,
    /// Source span.
    pub span: Span,
}

/// Contextual `crash = { ... };` specification inside a `refinement` block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CrashClause {
    /// `persist = tape.rule;` or `persist = { a.rule, b.rule };` crash rule of each persistent medium.
    pub persist: Vec<CrashRuleRef>,
    /// Optional `faults = ...;` fault-enumerator rules of persistent media.
    pub faults: Vec<CrashRuleRef>,
    /// Optional `barrier = ...;` flush-barrier rules of persistent media.
    pub barrier: Vec<CrashRuleRef>,
    /// Optional `reboot = State;` typestate (`None` is the initial state of the implementation).
    pub reboot: Option<String>,
    /// Deferred duplicate/missing-`persist` parse error enforced in `check.rs` so `parse_program`
    /// stays bidirectionally equivalent to `syntax.kayo`.
    #[serde(skip)]
    pub parse_error: Option<(Span, String)>,
    /// Source span.
    pub span: Span,
}

/// Interface observation policy of a refinement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub enum ObservationSelection {
    /// Observe every row answer and emitted variant.
    #[default]
    Default,
    /// Observe exactly these members.
    Explicit(Vec<String>),
}

impl ObservationSelection {
    /// The lowerer retains the selection while the CLI report takes a list of explicit names.
    #[expect(
        clippy::should_implement_trait,
        reason = "Clone is derived. The legacy CLI report still requires a Vec at this call site."
    )]
    #[must_use]
    pub fn clone<T: From<Self>>(&self) -> T {
        Clone::clone(self).into()
    }
}

impl From<ObservationSelection> for Vec<String> {
    fn from(selection: ObservationSelection) -> Self {
        match selection {
            ObservationSelection::Default => Vec::new(),
            ObservationSelection::Explicit(names) => names,
        }
    }
}

impl std::ops::Deref for ObservationSelection {
    type Target = [String];

    fn deref(&self) -> &[String] {
        match self {
            Self::Default => &[],
            Self::Explicit(names) => names,
        }
    }
}

impl<'a> IntoIterator for &'a ObservationSelection {
    type Item = &'a String;
    type IntoIter = std::slice::Iter<'a, String>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<const N: usize> PartialEq<[&str; N]> for ObservationSelection {
    fn eq(&self, names: &[&str; N]) -> bool {
        matches!(self, Self::Explicit(selected) if selected == names)
    }
}

impl PartialEq<Vec<&str>> for ObservationSelection {
    fn eq(&self, names: &Vec<&str>) -> bool {
        matches!(self, Self::Explicit(selected) if selected == names)
    }
}

/// `refinement Name<Generics> : Impl => Spec { map = ...; observes = { ... }; allow_undef = { ... }; crash = { ... }; } [using ...];`
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RefinementDecl {
    /// Refinement name.
    pub name: String,
    /// Generic parameters.
    pub generic_params: Vec<GenericParam>,
    /// Implementation machine type.
    pub impl_ty: TypeExpr,
    /// Specification machine type.
    pub spec_ty: TypeExpr,
    /// Optional `map = expr;` state abstraction.
    pub map_expr: Option<Expr>,
    /// `observes = { ... };` observed interface members.
    pub observes: ObservationSelection,
    /// `allow_undef = { ... };` permitted undefined-behavior labels.
    pub allow_undef: Vec<String>,
    /// `crash = { ... };` crash-recovery specification.
    pub crash: Option<CrashClause>,
    /// `using G@"ver" [except { L }]` activations.
    pub using_groups: Vec<UsingLawGroup>,
    /// Source span.
    pub span: Span,
}

/// Uniform `forall` + `==>` law body.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum LawBody {
    /// Plain boolean expression.
    Expr(Expr),
    /// `forall a: T, ... . expr`
    ForallVal {
        /// Quantified parameters.
        params: Vec<Param>,
        /// Predicate body.
        body: Expr,
    },
    /// `forall [s1, s2] in M::steps. expr`
    Steps {
        /// Pre-step binding name.
        s1: String,
        /// Post-step binding name.
        s2: String,
        /// Machine name.
        machine: String,
        /// Explicit `::<...>` generic arguments, in declaration order (empty when omitted).
        explicit_type_args: Vec<TypeExpr>,
        /// Domain kind (`"steps"`).
        kind: String,
        /// Predicate body.
        body: Expr,
    },
    /// `forall [first, [mid @] .., last] in M::runs. expr`
    Runs {
        /// Initial step binding.
        first: String,
        /// Optional intermediate slice binding (`mid @ ..`).
        mid: Option<String>,
        /// Final step binding.
        last: String,
        /// Machine name.
        machine: String,
        /// Explicit `::<...>` generic arguments, in declaration order (empty when omitted).
        explicit_type_args: Vec<TypeExpr>,
        /// Domain kind (`"runs"` or `"traces"`).
        kind: String,
        /// Predicate body.
        body: Expr,
    },
}

impl LawBody {
    /// Predicate under the quantifiers.
    #[must_use]
    pub const fn predicate(&self) -> &Expr {
        match self {
            Self::Expr(body)
            | Self::ForallVal { body, .. }
            | Self::Steps { body, .. }
            | Self::Runs { body, .. } => body,
        }
    }
}

/// Bit-field element inside `bits![...]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum BitField {
    /// Constant bit tag `val:width`.
    Lit {
        /// Tag value.
        value: i128,
        /// Bit width.
        width: u32,
        /// Source span.
        span: Span,
    },
    /// Variable capture `name:width`.
    Var {
        /// Variable name.
        name: String,
        /// Bit width.
        width: u32,
        /// Source span.
        span: Span,
    },
}

/// Bidirectional `mapping` arm `lhs <-> rhs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MappingArm {
    /// Encoded / wire pattern.
    pub lhs: Pat,
    /// Structured / AST pattern.
    pub rhs: Pat,
    /// Source span.
    pub span: Span,
}

/// Bidirectional `mapping name : Src <-> Dst { arms }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MappingDecl {
    /// Mapping base name (generates `*_decode` and `*_encode`).
    pub name: String,
    /// Encoded wire type.
    pub src_ty: TypeExpr,
    /// Decoded AST type.
    pub dst_ty: TypeExpr,
    /// Bidirectional arms.
    pub arms: Vec<MappingArm>,
    /// Source span.
    pub span: Span,
}

/// Token attribute (`#[skip]`, `#[highlight(scope)]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum AttrItem {
    /// `skip`
    Skip,
    /// `highlight(scope)`
    Highlight(String),
}

/// Lexical token declaration inside `tokens Group { ... }` or inline `token ...;` in `grammar`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TokenDecl {
    /// Attributes (`#[skip]`, `#[highlight(scope)]`).
    pub attrs: Vec<AttrItem>,
    /// Token name.
    pub name: String,
    /// Optional value type (omitted on `#[skip]` tokens).
    pub ty: Option<TypeExpr>,
    /// Regex pattern string.
    pub pattern: String,
    /// Source span.
    pub span: Span,
}

/// Associativity in `precedence { ... }`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Assoc {
    /// `left`
    Left,
    /// `right`
    Right,
    /// `non_assoc`
    NonAssoc,
}

/// Single line inside `precedence { ... }` (ordered tightest to loosest).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PrecLevel {
    /// Associativity (defaults to `Right` when omitted).
    pub assoc: Assoc,
    /// Constructors `(EnumName, VariantName)` at this precedence level.
    pub ctors: Vec<(String, String)>,
    /// Source span.
    pub span: Span,
}

/// Entry inside `tokens Group { ... }`: either a `..BaseGroup` spread or a token declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum TokenGroupEntry {
    /// `..BaseGroup`
    Spread {
        /// Referenced `tokens` group name.
        group: String,
        /// Source span.
        span: Span,
    },
    /// `[attrs] Name [: Ty] = "regex"`
    Token(TokenDecl),
}

/// Multiplicity / EBNF repetition qualifier on a typed nonterminal reference in a grammar rule.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum GrammarRepeat {
    /// Single occurrence: `x:Nt`
    One,
    /// Optional occurrence: `x:Nt?` -> `Option<NtAst>`
    Opt,
    /// Zero or more: `x:Nt*` -> `List<NtAst>`
    Many0,
    /// One or more: `x:Nt+` -> `List<NtAst>`
    Many1,
    /// Zero or more separated by `sep`: `x:{Nt "sep"}*` -> `List<NtAst>`
    Sep0(String),
    /// One or more separated by `sep`: `x:{Nt "sep"}+` -> `List<NtAst>`
    Sep1(String),
    /// Zero or more separated by `sep`, optional trailing `sep`: `x:{Nt "sep"?}*`
    /// (accepts `ε | Nt (sep Nt)* sep?`) -> `List<NtAst>`
    Sep0Trailing(String),
    /// One or more separated by `sep`, optional trailing `sep`: `x:{Nt "sep"?}+`
    /// (accepts `Nt (sep Nt)* sep?`) -> `List<NtAst>`
    Sep1Trailing(String),
}

impl GrammarRepeat {
    /// The separator of any separated-list repeat (trailing or not).
    #[must_use]
    pub fn separator(&self) -> Option<&str> {
        match self {
            Self::Sep0(s) | Self::Sep1(s) | Self::Sep0Trailing(s) | Self::Sep1Trailing(s) => {
                Some(s)
            }
            Self::One | Self::Opt | Self::Many0 | Self::Many1 => None,
        }
    }

    /// `true` for the one-or-more separated forms (`Sep1`, `Sep1Trailing`).
    #[must_use]
    pub const fn is_sep1(&self) -> bool {
        matches!(self, Self::Sep1(_) | Self::Sep1Trailing(_))
    }
}

/// Built-in binary wire-stream read primitive inside `grammar G : Bytes <-> Ast`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum ByteReadKind {
    /// `Bytes::u8` (1 byte unsigned integer)
    U8,
    /// `Bytes::u16_be` (2-byte big-endian unsigned integer)
    U16Be,
    /// `Bytes::u16_le` (2-byte little-endian unsigned integer)
    U16Le,
    /// `Bytes::u32_be` (4-byte big-endian unsigned integer)
    U32Be,
    /// `Bytes::u32_le` (4-byte little-endian unsigned integer)
    U32Le,
    /// `Bytes::take(n)` (`n`-byte slice as `Bytes`)
    Take,
}

/// Item on the LHS of a `syntax <-> AST;` grammar production.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum GrammarItem {
    /// Literal keyword/operator/delimiter string (e.g. `"+"`, `"("`, `"rule"`).
    Lit(String),
    /// Named lexical token capture `TokName(var)`.
    TokCap {
        /// Token name.
        tok_name: String,
        /// Captured variable name.
        var: String,
    },
    /// Enum-variant terminal matched from a World-1 scanner `machine` (`PyTok::Indent`, `PyTok::Ident(x)`).
    TokVariant {
        /// Token enum type name.
        enum_name: String,
        /// Token variant name.
        variant: String,
        /// Optional captured payload variable names.
        vars: Vec<String>,
    },
    /// Built-in binary stream primitive in `grammar G : Bytes <-> Ast` (`len:Bytes::u16_be`, `payload:Bytes::take(len)`).
    ByteRead {
        /// Captured variable name.
        var: String,
        /// Stream read primitive kind.
        kind: ByteReadKind,
        /// Length expression for `ByteReadKind::Take`.
        len_expr: Option<Box<Expr>>,
    },
    /// Recursive nonterminal variable binding `a` (refers to the enclosing nonterminal).
    NonTerm(String),
    /// Typed nonterminal, token, or `mapping` reference with optional call arguments and EBNF repetition
    /// (`x:Expr`, `ps:{Param ","}*`, `body:RawBody(n)`, `tag:tlv_tag`).
    TypedNonTerm {
        /// Captured variable name.
        var: String,
        /// Target nonterminal, token, or mapping name.
        nonterm: String,
        /// Optional arguments passed to a parameterized nonterminal (`Nt(arg1, ...)`).
        args: Vec<Expr>,
        /// Repetition qualifier.
        repeat: GrammarRepeat,
    },
}

/// RHS of a `syntax => AST;` grammar rule.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum GrammarRhs {
    /// Constructor with arguments: `Enum::Variant(a, b)`
    Ctor {
        /// Enum type name.
        enum_name: String,
        /// Variant name.
        variant: String,
        /// Bound argument names.
        args: Vec<String>,
    },
    /// Unit constructor: `Enum::Variant`
    UnitCtor {
        /// Enum type name.
        enum_name: String,
        /// Variant name.
        variant: String,
    },
    /// Bare variable pass-through (grouping bracket): `"(" a ")" => a;`
    BracketVar(String),
}

/// Target of a declarative `format { ... }` directive inside `grammar`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FormatTarget {
    /// Whole AST constructor (`KTopItem::Struct`, `KExpr::Call`).
    Ctor {
        /// Enum name (`KTopItem`).
        enum_name: String,
        /// Variant name (`Struct`).
        variant: String,
    },
    /// Specific named child binding inside an AST constructor (`KProgram::Program.items`).
    CtorField {
        /// Enum name (`KProgram`).
        enum_name: String,
        /// Variant name (`Program`).
        variant: String,
        /// Named binding on the production (`items`).
        field: String,
    },
    /// Nonterminal name (`KFieldDeclList`, `KParamList`).
    NonTerm(String),
}

/// Declarative World-2 formatting directive inside `grammar G { ... format { ... } }` (`FMT-1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum FormatDirective {
    /// Emit listed constructor(s) with zero internal spaces.
    Tight(Vec<FormatTarget>),
    /// Zero space immediately before the listed literal token(s).
    TightBefore(Vec<String>),
    /// Zero space immediately after the listed literal token(s).
    TightAfter(Vec<String>),
    /// Zero space both before and after the listed literal token(s).
    TightAround(Vec<String>),
    /// Force space immediately before the listed literal token(s) (overrides outer tight).
    SpaceBefore(Vec<String>),
    /// Force space immediately after the listed literal token(s) (overrides outer tight).
    SpaceAfter(Vec<String>),
    /// Paired delimiter with zero spaces inside (`tight_inside "<" ">"`, `tight_inside "|" "|"`).
    TightInside {
        /// Opening delimiter literal.
        open: String,
        /// Closing delimiter literal.
        close: String,
    },
    /// Paired delimiter with spaces inside (`space_inside "{" "}"`).
    SpaceInside {
        /// Opening delimiter literal.
        open: String,
        /// Closing delimiter literal.
        close: String,
    },
    /// Repeated binding/nonterminal separated by single newline (`\n`).
    Line(Vec<FormatTarget>),
    /// Author-steered trailing newline after prefix items/annotations (`soft_line KAttr;`).
    SoftLine(Vec<FormatTarget>),
    /// Repeated binding/nonterminal separated by blank line (`\n\n`).
    BlankLine(Vec<FormatTarget>),
    /// Author-steered flat-indented infix operator chain (`chain KExpr::Pipe, KExpr::And;`).
    Chain(Vec<FormatTarget>),
    /// Pack consecutive items of these constructor(s) with a single newline inside a `blank_line` list.
    Group(Vec<FormatTarget>),
    /// Delimited multi-line indented block (`block KTopItem::Struct, ...`).
    Block(Vec<FormatTarget>),
    /// Delimited single-line/steerable inline construct (`inline KTopItem::Import, KExpr::StructLit`).
    Inline(Vec<FormatTarget>),
    /// Indent specific child binding(s) (handles brace-free ML/Python/KORE/match arms).
    Indent(Vec<FormatTarget>),
    /// Steerable list nonterminal(s) (`steerable KFieldDeclList;` or `steerable(no_trailing_sep) ...;`).
    Steerable {
        /// If `true`, multi-line expansion does NOT insert a trailing separator (e.g. JSON/KORE).
        no_trailing_sep: bool,
        /// Target list nonterminals or constructor fields.
        targets: Vec<FormatTarget>,
    },
    /// Emit matching constructor/nonterminal subtree verbatim without touching interior whitespace.
    Verbatim(Vec<FormatTarget>),
    /// Constructor- or nonterminal-scoped override block (`in KExpr::Lambda { ... }`).
    Scoped {
        /// Scopes where `directives` apply.
        scopes: Vec<FormatTarget>,
        /// Directives active inside `scopes`.
        directives: Vec<Self>,
        /// Source span.
        span: Span,
    },
}

/// Item inside `grammar Name : Source <-> AstTy { ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum GrammarItemDecl {
    /// `[attrs] token Name : Ty = "regex";`
    InlineToken(TokenDecl),
    /// `precedence { ... }`
    Precedence {
        /// Precedence levels tightest -> loosest.
        levels: Vec<PrecLevel>,
        /// Source span.
        span: Span,
    },
    /// Co-located World-2 declarative formatting block `format { ... }` (`FMT-1`).
    Format {
        /// Declarative formatting directives (stripped from World-1 `canon_core_grammar`!).
        directives: Vec<FormatDirective>,
        /// Source span.
        span: Span,
    },
    /// `items <-> rhs [where { requires ...; }];`
    Rule {
        /// Concrete syntax items.
        items: Vec<GrammarItem>,
        /// Target AST constructor or bracket pass-through variable.
        rhs: GrammarRhs,
        /// Optional trailing data-dependent `where { requires ...; }` guard (Tier C).
        guard: Option<Box<Expr>>,
        /// Source span.
        span: Span,
    },
    /// Named nonterminal block inside a multi-nonterminal `grammar`:
    /// `NtName [(params)] [-> AstTy] { ... }`.
    NonTermBlock {
        /// Nonterminal name.
        name: String,
        /// Optional data-dependent nonterminal parameters (`RawBody(n: Int)`).
        params: Vec<Param>,
        /// Target AST type produced by this nonterminal.
        ast_ty: String,
        /// Rules and optional `precedence { ... }` blocks for this nonterminal.
        items: Vec<GrammarItemDecl>,
        /// Source span.
        span: Span,
    },
}

/// `grammar Name : Source <-> AstTy { ... }` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GrammarDeclBlock {
    /// Grammar name (generates `*_parse`, `*_parse_str`, `*_lex`, `*_highlight`, `*_unparse`).
    pub name: String,
    /// Source domain (`Str`, `Bytes`, a `tokens` group name, or a World-1 scanner `machine` name).
    pub source: String,
    /// Target AST enum type.
    pub ast_ty: String,
    /// Grammar body items.
    pub items: Vec<GrammarItemDecl>,
    /// Source span.
    pub span: Span,
}

/// Typestate pattern on the left of `From -> To` in a rule header.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum StatePat {
    /// Unit state `Running`.
    Unit(String),
    /// Tuple state `Waiting(x)`.
    Tuple(String, Vec<Pat>),
    /// Struct state `WaitingJoypad { dst_reg }`.
    Struct(String, Vec<FieldPat>),
}

/// Typestate expression on the right of `From -> To` in a rule header.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum StateExpr {
    /// Unit state `Halted`.
    Unit(String),
    /// Tuple state `Waiting(expr)`.
    Tuple(String, Vec<Expr>),
    /// Struct state `WaitingJoypad { dst_reg: r }`.
    Struct(String, Vec<(String, Expr)>),
    /// Conditional target state `if (cond) { StateA } else { StateB }`.
    If {
        /// Branch condition (may reference rule `where` bindings & tapes).
        cond: Box<Expr>,
        /// Target state when `cond` is true.
        then_st: Box<StateExpr>,
        /// Target state when `cond` is false.
        else_st: Box<StateExpr>,
    },
    /// Pattern-matching target state `match scrutinee { Pat => StateA, ... }`.
    Match {
        /// Scrutinee expression (may reference rule `where` bindings & tapes).
        scrutinee: Box<Expr>,
        /// Exhaustive pattern -> target-state arms.
        arms: Vec<(Pat, StateExpr)>,
    },
}

/// Explicit rule state transition `: From -> To`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StateTrans {
    /// Source state pattern.
    pub from: StatePat,
    /// Target state expression.
    pub to: StateExpr,
    /// Source span.
    pub span: Span,
}

/// Tape match / update inside a `rule`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TapeDiff {
    /// Tape name.
    pub tape: String,
    /// Pre-step pattern.
    pub pat: Pat,
    /// Optional post-step expression (`None` for read-only match).
    pub after: Option<Expr>,
    /// Source span.
    pub span: Span,
}

/// Clause inside a rule's `where { ... }` block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum WhereClause {
    /// `requires expr;`
    Requires(Expr, Span),
    /// `let pat = expr;`
    Let(Pat, Expr, Span),
    /// `emit expr;`
    Emit(Expr, Span),
    /// `requires expr else name? { ... };` — the arm lowers to a disjoint twin rule.
    RequiresElse(Expr, ElseArm, Span),
    /// `let pat = expr else name? { ... };` — the arm lowers to a disjoint twin rule.
    LetElse(Pat, Expr, ElseArm, Span),
}

impl WhereClause {
    /// Source span of the clause.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Requires(_, sp)
            | Self::Let(_, _, sp)
            | Self::Emit(_, sp)
            | Self::RequiresElse(_, _, sp)
            | Self::LetElse(_, _, _, sp) => *sp,
        }
    }

    /// Else arm of a `requires … else` / `let … else` clause.
    #[must_use]
    pub const fn else_arm(&self) -> Option<&ElseArm> {
        match self {
            Self::RequiresElse(_, arm, _) | Self::LetElse(_, _, arm, _) => Some(arm),
            Self::Requires(..) | Self::Let(..) | Self::Emit(..) => None,
        }
    }
}

/// Else arm `name? { item* }` of a rule-local `requires … else` / `let … else` clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ElseArm {
    /// Optional explicit twin-rule name (defaults to `{rule}__else{k}`).
    pub name: Option<String>,
    /// Arm items in source order.
    pub items: Vec<ElseItem>,
    /// Source span.
    pub span: Span,
}

/// Item inside an else arm.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum ElseItem {
    /// `let pat = expr;` (must be irrefutable and `?`-free).
    Let(Pat, Expr, Span),
    /// `emit expr;`
    Emit(Expr, Span),
    /// `tape => expr;` tape update (unmentioned tapes keep their value).
    Update(String, Expr, Span),
    /// `-> state_expr;` typestate target.
    Goto(StateExpr, Span),
}

/// Rule declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RuleDecl {
    /// Rule name.
    pub name: String,
    /// Whether declared with explicit `(...)` parameter list (even if 0-arg `rule poll() -> U8`).
    pub has_input_parens: bool,
    /// Primary host input parameter `(arg: Ty)` (for 1-arg compatibility).
    pub input: Option<(String, TypeExpr)>,
    /// Additional input parameters (2nd, 3rd, ... parameters on multi-arg callable rules).
    pub extra_inputs: Vec<(String, TypeExpr)>,
    /// Optional typestate transition `: From -> To`.
    pub state_trans: Option<StateTrans>,
    /// Optional return type `-> RetTy` (used when invoked as a callable rule from `compose`).
    pub ret_ty: Option<TypeExpr>,
    /// Simultaneous tape diffs.
    pub diffs: Vec<TapeDiff>,
    /// Atomic `where` clauses.
    pub where_clauses: Vec<WhereClause>,
    /// Optional trailing return expression in `where { ...; ret_expr }`.
    pub ret_expr: Option<Expr>,
    /// Optional point-free delegation target (`rule op = target_fn;`), resolved post-qualify.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub delegate: Option<(String, Span)>,
    /// Whether `rule op(x: T) = expr;` omitted `-> Ret` and should infer it post-qualify.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub infer_ret_ty: bool,
    /// Source span.
    pub span: Span,
}

/// Arm in a `compose` lexical handler `cpu.mcycle() handle { WaitingMem { addr } => { ... } }`.
/// One-shot `effect` interface alias (unifies internal `handle` and external Wasm hooks).
pub type EffectDecl = HookDecl;
/// Operation signature inside an `effect` declaration.
pub type EffectFnSig = HookFnSig;

/// Item inside a `machine` body.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum MachineItem {
    /// `tapes { ... }`
    Tapes(Vec<TapeDecl>, Span),
    /// Consolidated `states { ... }`
    States(Vec<VariantDecl>, Span),
    /// `rule`
    Rule(Box<RuleDecl>),
}

/// `machine` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MachineDecl {
    /// Machine name.
    pub name: String,
    /// Generic parameters `<S: StepAbi, const N: Nat>`.
    pub generic_params: Vec<GenericParam>,
    /// Implemented `abi` and/or `effect` interfaces (`: Iface1, Iface2`).
    pub ifaces: Vec<TypeExpr>,
    /// Allowed `extern hook` capabilities `[HookA, HookB]`.
    pub hooks: Vec<String>,
    /// Optional `emits EventType`.
    pub emits: Option<TypeExpr>,
    /// Machine items.
    pub items: Vec<MachineItem>,
    /// `#[stuck(E::c, reason = "…")]` opt-outs from the decoded-but-unhandled variant check.
    pub stuck: Vec<StuckOptOut>,
    /// Source span.
    pub span: Span,
}

/// `#[stuck(E::c, reason = "…")]` before a `machine`: variant `E::c` may be decoded without any
/// rule of the machine being able to step it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StuckOptOut {
    /// Enum name `E`.
    pub enum_name: String,
    /// Variant name `c`.
    pub variant: String,
    /// Mandatory human justification.
    pub reason: String,
    /// Source span of the attribute.
    pub span: Span,
}

/// Downstream World-2 `query` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct QueryDecl {
    /// Query name.
    pub name: String,
    /// Parameters (typically `trace: Trace<M>`).
    pub params: Vec<Param>,
    /// Return type.
    pub ret_ty: TypeExpr,
    /// Body expression.
    pub body: Expr,
    /// Source span.
    pub span: Span,
}

/// Mock hook binding `Hook::op(arg1, ...) => res` inside `with { ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HookBind {
    /// Hook namespace.
    pub hook: String,
    /// Hook operation name.
    pub op: String,
    /// Mock input argument expressions.
    pub args: Vec<Expr>,
    /// Mock result expression.
    pub result: Expr,
    /// Source span.
    pub span: Span,
}

/// Named World-2 `test` block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TestDecl {
    /// Test name.
    pub name: String,
    /// Optional `with { ... }` hook bindings.
    pub hook_binds: Vec<HookBind>,
    /// Body expression.
    pub body: Expr,
    /// Source span.
    pub span: Span,
}

/// Field pattern inside struct or struct-variant patterns.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum FieldPat {
    /// `field: pat`
    Named(String, Pat),
    /// Shorthand `field`
    Shorthand(String),
    /// Rest wildcard `..`
    Rest,
}

/// Pattern in `match`, `let`, `rule`, `mapping`, `is`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Pat {
    /// `_`
    Wild(Span),
    /// Integer literal (possibly negated).
    Int(i128, Span),
    /// Canonical decimal integer outside the inline `i128` range.
    BigInt(String, Span),
    /// Floating-point literal (`1.5`, `1.5f32`, `1.0e-3f64`).
    Float(String, Span),
    /// Boolean literal.
    Bool(bool, Span),
    /// String literal.
    Str(String, Span),
    /// Variable binding (non-linear if repeated).
    Var(String, Span),
    /// At-pattern `x @ pat`.
    At(String, Box<Pat>, Span),
    /// Or-pattern `p1 | p2`.
    Or(Box<Pat>, Box<Pat>, Span),
    /// `Option::Some(p)`
    Some(Box<Pat>, Span),
    /// `Option::None`
    None(Span),
    /// `Result::Ok(p)`
    Ok(Box<Pat>, Span),
    /// `Result::Err(p)`
    Err(Box<Pat>, Span),
    /// Negated integer literal pattern `-n` (desugared during lowering).
    Neg(Box<Pat>, Span),
    /// Flat N-ary tuple pattern `(p1, p2, ...)` (desugared during lowering).
    TupleList(Vec<Pat>, Span),
    /// Tuple `(p1, p2)`
    Tuple(Box<Pat>, Box<Pat>, bool, Span),
    /// Enum unit / tuple constructor `E::V` or `E::V(ps...)`
    Ctor {
        /// Enum name.
        enum_name: String,
        /// Variant name.
        variant: String,
        /// Tuple subpatterns (empty for unit).
        args: Vec<Pat>,
        /// Source span.
        span: Span,
    },
    /// Enum struct constructor `E::V { fields }`
    CtorStruct {
        /// Enum name.
        enum_name: String,
        /// Variant name.
        variant: String,
        /// Field patterns.
        fields: Vec<FieldPat>,
        /// Source span.
        span: Span,
    },
    /// Named or anonymous struct pattern `[S] { fields }`
    Struct {
        /// Optional struct name (`None` for anonymous `{ f, .. }`).
        name: Option<String>,
        /// Field patterns.
        fields: Vec<FieldPat>,
        /// Source span.
        span: Span,
    },
    /// Bit-field pattern `bits![...]`.
    Bits(Vec<BitField>, Span),
    /// Empty list `[]`.
    ListEmpty(Span),
    /// Singleton list `[p]`.
    ListSingle(Box<Pat>, Span),
    /// Head + tail list `[p, tl @ ..]`, `[p, ..]`, `[p1, p2, tl @ ..]`, or `[p1, p2]`.
    ListCons {
        /// Head pattern.
        head: Box<Pat>,
        /// Tail pattern (`Pat::Wild` for `..`, `Pat::Var(rest)` for `rest @ ..`, or nested `ListCons`/`ListSingle`).
        tail: Box<Pat>,
        /// Source span.
        span: Span,
    },
}

/// Clause inside a temporal trace `match (trace) { [.., s1, mid @ .., s2, ..] where { ... } => ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum QueryClause {
    /// `requires expr;`
    Requires(Expr, Span),
    /// `requires forall m in mid. pred;`
    RequiresForall {
        /// Element variable name.
        var: String,
        /// Mid-slice identifier.
        list_id: String,
        /// Predicate.
        pred: Expr,
        /// Source span.
        span: Span,
    },
    /// `let pat = expr;`
    Let(Pat, Expr, Span),
}

/// Arm in `handle { StatePat => input_rule(arg), ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HandleArm {
    /// Matched machine state pattern.
    pub state_pat: StatePat,
    /// Input rule name to invoke.
    pub rule_name: String,
    /// Argument expression passed to the input rule.
    pub arg: Expr,
    /// Source span.
    pub span: Span,
}

/// Unary operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum UnOp {
    /// `!`
    Not,
    /// `-`
    Neg,
}

/// Binary operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum BinOp {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`
    Div,
    /// `%`
    Rem,
    /// `&`
    BitAnd,
    /// `|`
    BitOr,
    /// `^`
    BitXor,
    /// `<<`
    Shl,
    /// `>>`
    Shr,
    /// `++`
    Concat,
    /// `==`
    Eq,
    /// `!=`
    Ne,
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
    /// `&&`
    And,
    /// `||`
    Or,
    /// `==>`
    Implies,
}

/// Expression AST node.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Expr {
    /// Explicit symbolic choice.
    Unconstrained(TypeExpr, Span),
    /// `()`
    Unit(Span),
    /// Integer literal.
    Int(i128, Span),
    /// Canonical decimal integer outside the inline `i128` range.
    BigInt(String, Span),
    /// Floating-point literal (`1.5`, `1.5f32`, `1.0e-3f64`).
    Float(String, Span),
    /// Boolean literal.
    Bool(bool, Span),
    /// String literal.
    Str(String, Span),
    /// Variable or constant reference.
    Var(String, Span),
    /// Pipe expression `lhs |> rhs` (desugared during lowering).
    Pipe {
        /// Left-hand piped value.
        lhs: Box<Expr>,
        /// Right-hand target expression.
        rhs: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// Flat N-ary tuple `(a, b, ...)` (desugared during lowering).
    TupleList(Vec<Expr>, Span),
    /// Tuple `(a, b)`.
    Tuple(Box<Expr>, Box<Expr>, bool, Span),
    /// `(forall x in list_id. pred)`
    Forall {
        /// Bound element name.
        var: String,
        /// List variable name.
        list_id: String,
        /// Predicate body.
        pred: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// `(exists x in list_id. pred)`
    Exists {
        /// Bound element name.
        var: String,
        /// List variable name.
        list_id: String,
        /// Predicate body.
        pred: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// `Option::Some(e)`
    Some(Box<Expr>, Span),
    /// `Option::None`
    None(Span),
    /// `Result::Ok(e)`
    Ok(Box<Expr>, Span),
    /// `Result::Err(e)`
    Err(Box<Expr>, Span),
    /// `Machine::init({ fields }) [with { hooks }]`
    MachineInit {
        /// Machine name.
        machine: String,
        /// Explicit `::<...>` generic arguments, in declaration order (empty when omitted).
        explicit_type_args: Vec<TypeExpr>,
        /// Initial tape values.
        fields: Vec<(String, Expr)>,
        /// Optional hook overrides.
        hook_binds: Vec<HookBind>,
        /// Source span.
        span: Span,
    },
    /// `Machine::run({ fields }) [handle { arms }] [with { hooks }]`
    MachineRun {
        /// Machine name.
        machine: String,
        /// Explicit `::<...>` generic arguments, in declaration order (empty when omitted).
        explicit_type_args: Vec<TypeExpr>,
        /// Initial tape values.
        fields: Vec<(String, Expr)>,
        /// Optional mid-run effect handler arms.
        handle_arms: Vec<HandleArm>,
        /// Optional hook overrides.
        hook_binds: Vec<HookBind>,
        /// Source span.
        span: Span,
    },
    /// `List::fold(list, init, |acc, elem| body)`
    ListFold {
        /// List or `Trace<M>` expression.
        list: Box<Expr>,
        /// Initial accumulator expression.
        init: Box<Expr>,
        /// Accumulator variable name.
        acc_var: String,
        /// Source span of the accumulator binder.
        acc_span: Span,
        /// Element variable name.
        elem_var: String,
        /// Source span of the element binder.
        elem_span: Span,
        /// Step expression.
        body: Box<Expr>,
        /// Element type written as `List::<T>::fold`, or empty.
        explicit_type_args: Vec<TypeExpr>,
        /// Source span.
        span: Span,
    },
    /// Qualified call `Ns::op(args...)` (builtins, hooks, enum tuple ctors) or unit ctor `Ns::Variant`
    QualCall {
        /// Namespace / enum / width type name.
        ns: String,
        /// Operation or variant name.
        op: String,
        /// Explicit `::<...>` generic arguments of `ns`, in declaration order (empty when omitted).
        explicit_type_args: Vec<TypeExpr>,
        /// Arguments (`None` for unit `E::V`, `Some(args)` for `Ns::op(...)`).
        args: Option<Vec<Expr>>,
        /// Source span.
        span: Span,
    },
    /// Enum struct constructor `E::V { f: e, ... }`
    CtorStruct {
        /// Enum name.
        enum_name: String,
        /// Variant name.
        variant: String,
        /// Explicit `::<...>` generic arguments of the enum, in declaration order (empty when omitted).
        explicit_type_args: Vec<TypeExpr>,
        /// Field initializers.
        fields: Vec<(String, Expr)>,
        /// Source span.
        span: Span,
    },
    /// Struct literal `new S { [..base,] f: e, ... }`
    StructLit {
        /// Struct name.
        name: String,
        /// Explicit `::<...>` generic arguments, in declaration order (empty when omitted).
        explicit_type_args: Vec<TypeExpr>,
        /// Optional update base `..base`.
        base: Option<Box<Expr>>,
        /// Field initializers.
        fields: Vec<(String, Expr)>,
        /// Source span.
        span: Span,
    },
    /// List literal `[e1, e2, ...]`
    List(Vec<Expr>, Span),
    /// List cons `[hd, tl @ ..]`
    ListCons {
        /// Head expression.
        head: Box<Expr>,
        /// Tail list expression.
        tail: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// Plain function / query / law call `f(args...)`
    Call {
        /// Callee name.
        callee: String,
        /// Explicit `::<...>` generic arguments, in declaration order (empty when omitted).
        explicit_type_args: Vec<TypeExpr>,
        /// Arguments.
        args: Vec<Expr>,
        /// Source span.
        span: Span,
    },
    /// Method call on trace `base.method(args...)` (`.resume()`, `.<input_rule>(arg)`)
    MethodCall {
        /// Receiver expression.
        base: Box<Expr>,
        /// Method / input rule name.
        method: String,
        /// Arguments.
        args: Vec<Expr>,
        /// Source span.
        span: Span,
    },
    /// Field or trace projection `base.field` (`.tapes`, `.state`, `.event`, `.last`, `.first`, struct field)
    Field {
        /// Receiver expression.
        base: Box<Expr>,
        /// Field name.
        field: String,
        /// Source span.
        span: Span,
    },
    /// `?` propagation.
    Try(Box<Expr>, Span),
    /// `assert(cond)` or `assert(cond); rest`
    Assert {
        /// Condition expression.
        cond: Box<Expr>,
        /// Optional continuation expression.
        rest: Option<Box<Expr>>,
        /// Source span.
        span: Span,
    },
    /// `let pat [: Type] = value; body`
    Let {
        /// Pattern.
        pat: Pat,
        /// Optional explicit type annotation.
        ty: Option<Box<TypeExpr>>,
        /// Bound expression.
        value: Box<Expr>,
        /// Body expression.
        body: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// `if (cond) { then_br } else { else_br }`
    If {
        /// Condition.
        cond: Box<Expr>,
        /// Then branch.
        then_br: Box<Expr>,
        /// Else branch.
        else_br: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// `match (scrutinee) { pat => body, ... }`
    Match {
        /// Scrutinee expression.
        scrutinee: Box<Expr>,
        /// Match arms.
        arms: Vec<(Pat, Expr)>,
        /// Source span.
        span: Span,
    },
    /// Temporal slice match `match (trace) { [.., s1, mid @ .., s2, ..] where { ... } => t, _ => f }`
    TemporalMatch {
        /// Trace expression.
        trace: Box<Expr>,
        /// First step variable.
        s1: String,
        /// Intermediate slice variable.
        mid: String,
        /// Second step variable.
        s2: String,
        /// Temporal `where` clauses.
        clauses: Vec<QueryClause>,
        /// Expression when pattern matches.
        then_br: Box<Expr>,
        /// Fallback expression (`_ => ...`).
        else_br: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// Unary operation.
    Unary {
        /// Operator.
        op: UnOp,
        /// Operand.
        expr: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// Binary operation.
    Binary {
        /// Operator.
        op: BinOp,
        /// Left operand.
        lhs: Box<Expr>,
        /// Right operand.
        rhs: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// Pattern test `expr is pat`.
    IsPat {
        /// Subject expression.
        expr: Box<Expr>,
        /// Pattern to test.
        pat: Pat,
        /// Source span.
        span: Span,
    },
    /// Explicit named discard `discard(expr)` (valid on `affine`/copyable; refused on `linear`).
    Discard(Box<Expr>, Span),
    /// Lambda expression `|p1, p2| body` (used in stdlib SOACs `List::*`, `Map::*`, `Pool::*`).
    Lambda {
        /// Parameter patterns.
        params: Vec<Pat>,
        /// Lambda body expression.
        body: Box<Expr>,
        /// Source span.
        span: Span,
    },
    /// One-shot effect handler expression: `handle expr with Eff => handler` or
    /// `handle expr with { Eff1 => h1, Eff2 => h2 }`.
    HandleEffect {
        /// Effectful sub-machine call expression (e.g. `c.step_instr()`).
        expr: Box<Expr>,
        /// One-shot `(effect_name, handler_submachine_expr)` bindings.
        handlers: Vec<(String, Expr)>,
        /// Source span.
        span: Span,
    },
}

impl Pat {
    /// Return the source [`Span`] of this pattern.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Wild(s)
            | Self::Int(_, s)
            | Self::BigInt(_, s)
            | Self::Float(_, s)
            | Self::Bool(_, s)
            | Self::Str(_, s)
            | Self::Var(_, s)
            | Self::At(_, _, s)
            | Self::Or(_, _, s)
            | Self::Some(_, s)
            | Self::None(s)
            | Self::Ok(_, s)
            | Self::Err(_, s)
            | Self::Neg(_, s)
            | Self::TupleList(_, s)
            | Self::Tuple(_, _, _, s)
            | Self::Ctor { span: s, .. }
            | Self::CtorStruct { span: s, .. }
            | Self::Struct { span: s, .. }
            | Self::Bits(_, s)
            | Self::ListEmpty(s)
            | Self::ListSingle(_, s)
            | Self::ListCons { span: s, .. } => *s,
        }
    }

    pub(crate) const fn span_mut(&mut self) -> &mut Span {
        match self {
            Self::Wild(s)
            | Self::Int(_, s)
            | Self::BigInt(_, s)
            | Self::Float(_, s)
            | Self::Bool(_, s)
            | Self::Str(_, s)
            | Self::Var(_, s)
            | Self::At(_, _, s)
            | Self::Or(_, _, s)
            | Self::Some(_, s)
            | Self::None(s)
            | Self::Ok(_, s)
            | Self::Err(_, s)
            | Self::Neg(_, s)
            | Self::TupleList(_, s)
            | Self::Tuple(_, _, _, s)
            | Self::Ctor { span: s, .. }
            | Self::CtorStruct { span: s, .. }
            | Self::Struct { span: s, .. }
            | Self::Bits(_, s)
            | Self::ListEmpty(s)
            | Self::ListSingle(_, s)
            | Self::ListCons { span: s, .. } => s,
        }
    }
}

impl Expr {
    /// Explicit `::<...>` generic arguments (empty for a node that takes none).
    #[must_use]
    pub fn explicit_type_args(&self) -> &[TypeExpr] {
        match self {
            Self::MachineInit {
                explicit_type_args, ..
            }
            | Self::MachineRun {
                explicit_type_args, ..
            }
            | Self::QualCall {
                explicit_type_args, ..
            }
            | Self::StructLit {
                explicit_type_args, ..
            }
            | Self::CtorStruct {
                explicit_type_args, ..
            }
            | Self::Call {
                explicit_type_args, ..
            }
            | Self::ListFold {
                explicit_type_args, ..
            } => explicit_type_args,
            _ => &[],
        }
    }

    /// Return the source [`Span`] of this expression.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Unit(s)
            | Self::Unconstrained(_, s)
            | Self::Int(_, s)
            | Self::BigInt(_, s)
            | Self::Float(_, s)
            | Self::Bool(_, s)
            | Self::Str(_, s)
            | Self::Var(_, s)
            | Self::Pipe { span: s, .. }
            | Self::TupleList(_, s)
            | Self::Tuple(_, _, _, s)
            | Self::Forall { span: s, .. }
            | Self::Exists { span: s, .. }
            | Self::Some(_, s)
            | Self::None(s)
            | Self::Ok(_, s)
            | Self::Err(_, s)
            | Self::MachineInit { span: s, .. }
            | Self::MachineRun { span: s, .. }
            | Self::ListFold { span: s, .. }
            | Self::QualCall { span: s, .. }
            | Self::CtorStruct { span: s, .. }
            | Self::StructLit { span: s, .. }
            | Self::List(_, s)
            | Self::ListCons { span: s, .. }
            | Self::Call { span: s, .. }
            | Self::MethodCall { span: s, .. }
            | Self::Field { span: s, .. }
            | Self::Try(_, s)
            | Self::Assert { span: s, .. }
            | Self::Let { span: s, .. }
            | Self::If { span: s, .. }
            | Self::Match { span: s, .. }
            | Self::TemporalMatch { span: s, .. }
            | Self::Unary { span: s, .. }
            | Self::Binary { span: s, .. }
            | Self::IsPat { span: s, .. }
            | Self::Discard(_, s)
            | Self::Lambda { span: s, .. }
            | Self::HandleEffect { span: s, .. } => *s,
        }
    }

    pub(crate) const fn span_mut(&mut self) -> &mut Span {
        match self {
            Self::Unit(s)
            | Self::Unconstrained(_, s)
            | Self::Int(_, s)
            | Self::BigInt(_, s)
            | Self::Float(_, s)
            | Self::Bool(_, s)
            | Self::Str(_, s)
            | Self::Var(_, s)
            | Self::Pipe { span: s, .. }
            | Self::TupleList(_, s)
            | Self::Tuple(_, _, _, s)
            | Self::Forall { span: s, .. }
            | Self::Exists { span: s, .. }
            | Self::Some(_, s)
            | Self::None(s)
            | Self::Ok(_, s)
            | Self::Err(_, s)
            | Self::MachineInit { span: s, .. }
            | Self::MachineRun { span: s, .. }
            | Self::ListFold { span: s, .. }
            | Self::QualCall { span: s, .. }
            | Self::CtorStruct { span: s, .. }
            | Self::StructLit { span: s, .. }
            | Self::List(_, s)
            | Self::ListCons { span: s, .. }
            | Self::Call { span: s, .. }
            | Self::MethodCall { span: s, .. }
            | Self::Field { span: s, .. }
            | Self::Try(_, s)
            | Self::Assert { span: s, .. }
            | Self::Let { span: s, .. }
            | Self::If { span: s, .. }
            | Self::Match { span: s, .. }
            | Self::TemporalMatch { span: s, .. }
            | Self::Unary { span: s, .. }
            | Self::Binary { span: s, .. }
            | Self::IsPat { span: s, .. }
            | Self::Discard(_, s)
            | Self::Lambda { span: s, .. }
            | Self::HandleEffect { span: s, .. } => s,
        }
    }
}

struct NodeIdStamper {
    next: u32,
    only_missing: bool,
}

impl NodeIdStamper {
    const fn alloc(&mut self) -> u32 {
        let id = self.next;
        self.next = self.next.wrapping_add(1);
        id
    }

    const fn stamp(&mut self, span: &mut Span) {
        if !self.only_missing || span.node_id() == 0 {
            let id = self.alloc();
            span.set_node_id(id);
        }
    }

    fn pat(&mut self, pat: &mut Pat) {
        self.stamp(pat.span_mut());
        match pat {
            Pat::Wild(_)
            | Pat::Int(..)
            | Pat::BigInt(..)
            | Pat::Float(..)
            | Pat::Bool(..)
            | Pat::Str(..)
            | Pat::Var(..)
            | Pat::None(_)
            | Pat::Bits(..)
            | Pat::ListEmpty(_) => {}
            Pat::At(_, inner, _)
            | Pat::Some(inner, _)
            | Pat::Ok(inner, _)
            | Pat::Err(inner, _)
            | Pat::Neg(inner, _)
            | Pat::ListSingle(inner, _) => self.pat(inner),
            Pat::Or(a, b, _) | Pat::Tuple(a, b, _, _) | Pat::ListCons { head: a, tail: b, .. } => {
                self.pat(a);
                self.pat(b);
            }
            Pat::TupleList(ps, _) | Pat::Ctor { args: ps, .. } => {
                for p in ps {
                    self.pat(p);
                }
            }
            Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
                for f in fields {
                    if let FieldPat::Named(_, p) = f {
                        self.pat(p);
                    }
                }
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive AST expression traversal for stamping stable NodeIds"
    )]
    fn expr(&mut self, expr: &mut Expr) {
        self.stamp(expr.span_mut());
        match expr {
            Expr::Unit(_)
            | Expr::Unconstrained(..)
            | Expr::Int(..)
            | Expr::BigInt(..)
            | Expr::Float(..)
            | Expr::Bool(..)
            | Expr::Str(..)
            | Expr::Var(..)
            | Expr::None(_) => {}
            Expr::Some(e, _)
            | Expr::Ok(e, _)
            | Expr::Err(e, _)
            | Expr::Try(e, _)
            | Expr::Discard(e, _)
            | Expr::Field { base: e, .. }
            | Expr::Unary { expr: e, .. }
            | Expr::Forall { pred: e, .. }
            | Expr::Exists { pred: e, .. } => self.expr(e),
            Expr::Pipe { lhs: a, rhs: b, .. }
            | Expr::Tuple(a, b, _, _)
            | Expr::ListCons { head: a, tail: b, .. }
            | Expr::Binary { lhs: a, rhs: b, .. } => {
                self.expr(a);
                self.expr(b);
            }
            Expr::TupleList(es, _) | Expr::List(es, _) | Expr::Call { args: es, .. } => {
                for e in es {
                    self.expr(e);
                }
            }
            Expr::QualCall { args, .. } => {
                if let Some(es) = args {
                    for e in es {
                        self.expr(e);
                    }
                }
            }
            Expr::MethodCall { base, args, .. } => {
                self.expr(base);
                for a in args {
                    self.expr(a);
                }
            }
            Expr::CtorStruct { fields, .. } => {
                for (_, e) in fields {
                    self.expr(e);
                }
            }
            Expr::StructLit { base, fields, .. } => {
                if let Some(b) = base {
                    self.expr(b);
                }
                for (_, e) in fields {
                    self.expr(e);
                }
            }
            Expr::MachineInit {
                fields, hook_binds, ..
            } => {
                for (_, e) in fields {
                    self.expr(e);
                }
                for hb in hook_binds {
                    self.hook_bind(hb);
                }
            }
            Expr::MachineRun {
                fields,
                handle_arms,
                hook_binds,
                ..
            } => {
                for (_, e) in fields {
                    self.expr(e);
                }
                for arm in handle_arms {
                    self.state_pat(&mut arm.state_pat);
                    self.expr(&mut arm.arg);
                }
                for hb in hook_binds {
                    self.hook_bind(hb);
                }
            }
            Expr::ListFold {
                list, init, body, ..
            } => {
                self.expr(list);
                self.expr(init);
                self.expr(body);
            }
            Expr::Assert { cond, rest, .. } => {
                self.expr(cond);
                if let Some(r) = rest {
                    self.expr(r);
                }
            }
            Expr::Let {
                pat, value, body, ..
            } => {
                self.pat(pat);
                self.expr(value);
                self.expr(body);
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                self.expr(cond);
                self.expr(then_br);
                self.expr(else_br);
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for (p, e) in arms {
                    self.pat(p);
                    self.expr(e);
                }
            }
            Expr::TemporalMatch {
                trace,
                clauses,
                then_br,
                else_br,
                ..
            } => {
                self.expr(trace);
                for c in clauses {
                    match c {
                        QueryClause::Requires(e, _) | QueryClause::RequiresForall { pred: e, .. } => {
                            self.expr(e);
                        }
                        QueryClause::Let(p, e, _) => {
                            self.pat(p);
                            self.expr(e);
                        }
                    }
                }
                self.expr(then_br);
                self.expr(else_br);
            }
            Expr::IsPat { expr, pat, .. } => {
                self.expr(expr);
                self.pat(pat);
            }
            Expr::Lambda { params, body, .. } => {
                for p in params {
                    self.pat(p);
                }
                self.expr(body);
            }
            Expr::HandleEffect { expr, handlers, .. } => {
                self.expr(expr);
                for (_, h) in handlers {
                    self.expr(h);
                }
            }
        }
    }

    fn hook_bind(&mut self, hb: &mut HookBind) {
        for a in &mut hb.args {
            self.expr(a);
        }
        self.expr(&mut hb.result);
    }

    fn state_pat(&mut self, sp: &mut StatePat) {
        match sp {
            StatePat::Unit(_) => {}
            StatePat::Tuple(_, ps) => {
                for p in ps {
                    self.pat(p);
                }
            }
            StatePat::Struct(_, fs) => {
                for f in fs {
                    if let FieldPat::Named(_, p) = f {
                        self.pat(p);
                    }
                }
            }
        }
    }

    fn state_expr(&mut self, se: &mut StateExpr) {
        match se {
            StateExpr::Unit(_) => {}
            StateExpr::Tuple(_, es) => {
                for e in es {
                    self.expr(e);
                }
            }
            StateExpr::Struct(_, fs) => {
                for (_, e) in fs {
                    self.expr(e);
                }
            }
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                self.expr(cond);
                self.state_expr(then_st);
                self.state_expr(else_st);
            }
            StateExpr::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for (p, st) in arms {
                    self.pat(p);
                    self.state_expr(st);
                }
            }
        }
    }

    fn law(&mut self, law: &mut LawDecl) {
        match &mut law.body {
            LawBody::Expr(e)
            | LawBody::ForallVal { body: e, .. }
            | LawBody::Steps { body: e, .. }
            | LawBody::Runs { body: e, .. } => self.expr(e),
        }
    }

    fn grammar_item(&mut self, item: &mut GrammarItem) {
        match item {
            GrammarItem::ByteRead {
                len_expr: Some(e), ..
            } => self.expr(e),
            GrammarItem::TypedNonTerm { args, .. } => {
                for a in args {
                    self.expr(a);
                }
            }
            _ => {}
        }
    }

    fn grammar_item_decl(&mut self, item: &mut GrammarItemDecl) {
        match item {
            GrammarItemDecl::Rule { items, guard, .. } => {
                for gi in items {
                    self.grammar_item(gi);
                }
                if let Some(g) = guard {
                    self.expr(g);
                }
            }
            GrammarItemDecl::NonTermBlock { items, .. } => {
                for sub in items {
                    self.grammar_item_decl(sub);
                }
            }
            GrammarItemDecl::InlineToken(_)
            | GrammarItemDecl::Precedence { .. }
            | GrammarItemDecl::Format { .. } => {}
        }
    }
}

/// Stamps unique monotonic [`Span::node_id`] values onto every [`Expr`] and [`Pat`] in `program`.
pub(crate) fn assign_node_ids(program: &mut Program) {
    stamp_program_node_ids(program, 1, false);
}

/// Stamps unique monotonic [`Span::node_id`] values starting at `start_id` onto every [`Expr`] and
/// [`Pat`] in `program`, ensuring cloned or synthesized subtrees never alias another node's ID.
pub(crate) fn assign_node_ids_from(program: &mut Program, start_id: u32) {
    stamp_program_node_ids(program, start_id, false);
}

fn stamp_else_arm(s: &mut NodeIdStamper, arm: &mut ElseArm) {
    for item in &mut arm.items {
        match item {
            ElseItem::Let(p, e, _) => {
                s.pat(p);
                s.expr(e);
            }
            ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => s.expr(e),
            ElseItem::Goto(st, _) => s.state_expr(st),
        }
    }
}

fn stamp_program_node_ids(program: &mut Program, start_id: u32, only_missing: bool) {
    let mut s = NodeIdStamper {
        next: start_id,
        only_missing,
    };
    for item in &mut program.items {
        match item {
            TopItem::Const { value, .. } => s.expr(value),
            TopItem::Fn(f) => {
                if let Some(req) = &mut f.requires {
                    s.expr(req);
                }
                if let Some(dec) = &mut f.decreases {
                    s.expr(dec);
                }
                s.expr(&mut f.body);
            }
            TopItem::Effect(h) | TopItem::Abi(h) => {
                for l in &mut h.laws {
                    s.law(l);
                }
            }
            TopItem::Law(l) => s.law(l),
            TopItem::LawGroup(g) => {
                for l in &mut g.laws {
                    s.law(l);
                }
            }
            TopItem::Refinement(r) => {
                if let Some(e) = &mut r.map_expr {
                    s.expr(e);
                }
            }
            TopItem::Mapping(m) => {
                for arm in &mut m.arms {
                    s.pat(&mut arm.lhs);
                    s.pat(&mut arm.rhs);
                }
            }
            TopItem::Grammar(g) => {
                for gi in &mut g.items {
                    s.grammar_item_decl(gi);
                }
            }
            TopItem::Machine(m) => {
                for mi in &mut m.items {
                    if let MachineItem::Rule(r) = mi {
                        if let Some(st) = &mut r.state_trans {
                            s.state_pat(&mut st.from);
                            s.state_expr(&mut st.to);
                        }
                        for d in &mut r.diffs {
                            s.pat(&mut d.pat);
                            if let Some(after) = &mut d.after {
                                s.expr(after);
                            }
                        }
                        for wc in &mut r.where_clauses {
                            match wc {
                                WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => s.expr(e),
                                WhereClause::Let(p, e, _) => {
                                    s.pat(p);
                                    s.expr(e);
                                }
                                WhereClause::RequiresElse(e, arm, _) => {
                                    s.expr(e);
                                    stamp_else_arm(&mut s, arm);
                                }
                                WhereClause::LetElse(p, e, arm, _) => {
                                    s.pat(p);
                                    s.expr(e);
                                    stamp_else_arm(&mut s, arm);
                                }
                            }
                        }
                        if let Some(re) = &mut r.ret_expr {
                            s.expr(re);
                        }
                    }
                }
            }
            TopItem::Query(q) => s.expr(&mut q.body),
            TopItem::Import { .. }
            | TopItem::Struct(_)
            | TopItem::Enum(_)
            | TopItem::TapesGroup { .. }
            | TopItem::TokensGroup { .. }
            | TopItem::UseLawGroup(_)
            | TopItem::Relation(_) => {}
        }
    }
    for t in &mut program.tests {
        for hb in &mut t.hook_binds {
            s.hook_bind(hb);
        }
        s.expr(&mut t.body);
    }
}

/// Applies `f` to every direct subexpression of `e`.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive traversal over every surface ast::Expr variant without a wildcard arm"
)]
pub(crate) fn for_each_expr_child_mut(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    fn binds(binds: &mut [HookBind], f: &mut dyn FnMut(&mut Expr)) {
        for b in binds {
            b.args.iter_mut().for_each(&mut *f);
            f(&mut b.result);
        }
    }
    match e {
        Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_)
        | Expr::Var(..)
        | Expr::Unconstrained(..) => {}
        Expr::Some(e, _)
        | Expr::Ok(e, _)
        | Expr::Err(e, _)
        | Expr::Try(e, _)
        | Expr::Discard(e, _)
        | Expr::Unary { expr: e, .. }
        | Expr::Field { base: e, .. }
        | Expr::IsPat { expr: e, .. }
        | Expr::Lambda { body: e, .. }
        | Expr::Forall { pred: e, .. }
        | Expr::Exists { pred: e, .. } => f(e),
        Expr::Tuple(a, b, _, _)
        | Expr::Pipe { lhs: a, rhs: b, .. }
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::ListCons { head: a, tail: b, .. } => {
            f(a);
            f(b);
        }
        Expr::TupleList(es, _) | Expr::List(es, _) | Expr::Call { args: es, .. } => {
            es.iter_mut().for_each(f);
        }
        Expr::QualCall { args, .. } => args.iter_mut().flatten().for_each(f),
        Expr::MethodCall { base, args, .. } => {
            f(base);
            args.iter_mut().for_each(f);
        }
        Expr::CtorStruct { fields, .. } => fields.iter_mut().for_each(|(_, e)| f(e)),
        Expr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                f(b);
            }
            for (_, e) in fields {
                f(e);
            }
        }
        Expr::MachineInit { fields, hook_binds, .. } => {
            for (_, e) in fields {
                f(e);
            }
            binds(hook_binds, f);
        }
        Expr::MachineRun { fields, handle_arms, hook_binds, .. } => {
            for (_, e) in fields {
                f(e);
            }
            for a in handle_arms {
                f(&mut a.arg);
            }
            binds(hook_binds, f);
        }
        Expr::ListFold { list, init, body, .. } => {
            f(list);
            f(init);
            f(body);
        }
        Expr::Assert { cond, rest, .. } => {
            f(cond);
            if let Some(r) = rest {
                f(r);
            }
        }
        Expr::Let { value, body, .. } => {
            f(value);
            f(body);
        }
        Expr::If { cond, then_br, else_br, .. } => {
            f(cond);
            f(then_br);
            f(else_br);
        }
        Expr::Match { scrutinee, arms, .. } => {
            f(scrutinee);
            for (_, e) in arms {
                f(e);
            }
        }
        Expr::TemporalMatch { trace, clauses, then_br, else_br, .. } => {
            f(trace);
            for c in clauses {
                match c {
                    QueryClause::Requires(e, _)
                    | QueryClause::RequiresForall { pred: e, .. }
                    | QueryClause::Let(_, e, _) => f(e),
                }
            }
            f(then_br);
            f(else_br);
        }
        Expr::HandleEffect { expr, handlers, .. } => {
            f(expr);
            for (_, h) in handlers {
                f(h);
            }
        }
    }
}

/// Visits every direct subexpression of a surface AST [`Expr`].
///
/// Exhaustive (zero wildcard arm): adding a new `ast::Expr` variant forces a compile error here
/// instead of silently skipping child expressions in walkers.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive traversal over every surface ast::Expr variant without a wildcard arm"
)]
pub fn for_each_expr_child(expr: &Expr, f: &mut dyn FnMut(&Expr)) {
    match expr {
        Expr::Unconstrained(..)
        | Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::BigInt(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::None(_) => {}
        Expr::QualCall { args, .. } => {
            if let Some(xs) = args {
                for x in xs {
                    f(x);
                }
            }
        }
        Expr::MachineInit {
            fields, hook_binds, ..
        } => {
            for (_, v) in fields {
                f(v);
            }
            for hb in hook_binds {
                for a in &hb.args {
                    f(a);
                }
                f(&hb.result);
            }
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            for (_, v) in fields {
                f(v);
            }
            for a in handle_arms {
                f(&a.arg);
            }
            for hb in hook_binds {
                for a in &hb.args {
                    f(a);
                }
                f(&hb.result);
            }
        }
        Expr::Pipe { lhs: a, rhs: b, .. }
        | Expr::Tuple(a, b, _, _)
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::ListCons {
            head: a, tail: b, ..
        }
        | Expr::Let {
            value: a, body: b, ..
        } => {
            f(a);
            f(b);
        }
        Expr::TupleList(es, _) | Expr::List(es, _) | Expr::Call { args: es, .. } => {
            for e in es {
                f(e);
            }
        }
        Expr::Forall { pred: x, .. }
        | Expr::Exists { pred: x, .. }
        | Expr::Some(x, _)
        | Expr::Ok(x, _)
        | Expr::Err(x, _)
        | Expr::Field { base: x, .. }
        | Expr::Try(x, _)
        | Expr::Unary { expr: x, .. }
        | Expr::IsPat { expr: x, .. }
        | Expr::Discard(x, _)
        | Expr::Lambda { body: x, .. } => f(x),
        Expr::MethodCall { base, args, .. } => {
            f(base);
            for a in args {
                f(a);
            }
        }
        Expr::ListFold {
            list: a,
            init: b,
            body: c,
            ..
        }
        | Expr::If {
            cond: a,
            then_br: b,
            else_br: c,
            ..
        } => {
            f(a);
            f(b);
            f(c);
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            f(trace);
            for c in clauses {
                match c {
                    QueryClause::Let(_, v, _) | QueryClause::Requires(v, _) => f(v),
                    QueryClause::RequiresForall { pred, .. } => f(pred),
                }
            }
            f(then_br);
            f(else_br);
        }
        Expr::CtorStruct { fields, .. } => {
            for (_, v) in fields {
                f(v);
            }
        }
        Expr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                f(b);
            }
            for (_, v) in fields {
                f(v);
            }
        }
        Expr::Assert { cond, rest, .. } => {
            f(cond);
            if let Some(r) = rest {
                f(r);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            f(scrutinee);
            for (_, b) in arms {
                f(b);
            }
        }
        Expr::HandleEffect {
            expr: inner,
            handlers,
            ..
        } => {
            f(inner);
            for (_, h) in handlers {
                f(h);
            }
        }
    }
}

/// Returns `true` when `hit` holds at `expr` or any of its descendant subexpressions.
pub fn expr_any(expr: &Expr, hit: &dyn Fn(&Expr) -> bool) -> bool {
    if hit(expr) {
        return true;
    }
    let mut found = false;
    for_each_expr_child(expr, &mut |child| {
        if !found && expr_any(child, hit) {
            found = true;
        }
    });
    found
}

/// Canonical static refusal code (catalogued in `diagnostics::DIAGNOSTIC_CATALOG`) for a program
/// whose surface AST nests deeper than the host `kayo_budget::HostBudgetLimits::ast_depth` budget.
/// [`check_ast_depth`] spells it as a literal so the catalog completeness scanners see it.
pub const AST_DEPTH_REFUSAL: &str = "ast-depth-limit";

/// Refuses a [`Program`] whose surface AST nests deeper than `max_depth`
/// (normally `kayo_budget::HostBudgetLimits::default().ast_depth`).
///
/// The walk keeps an explicit worklist and never recurses on the host stack,
/// so an arbitrarily deep AST is refused rather than overflowing.
/// Every expression, pattern, type, and typestate node sits one level below its parent,
/// including iteratively built chains (`else if`, `p1 | p2 | ..`, list-tail patterns,
/// binary operators, and the nested tuples produced by desugaring).
/// The continuation of a statement sequence (`Expr::Let::body`, `Expr::Assert::rest`)
/// stays at the depth of its statement:
/// the parser bounds sequential statements by `MAX_STATEMENT_SPINE`, not by nesting depth.
///
/// # Errors
///
/// Returns an [`AST_DEPTH_REFUSAL`] refusal at the first node found deeper than `max_depth`.
pub fn check_ast_depth(program: &Program, max_depth: usize) -> Result<(), LangError> {
    let mut walk = DepthWalk { stack: Vec::new() };
    for item in &program.items {
        walk.top_item(item);
    }
    for t in &program.tests {
        walk.hook_binds(&t.hook_binds, 1);
        walk.expr(&t.body, 1);
    }
    walk.drain(max_depth)
}

enum DepthNode<'a> {
    Expr(&'a Expr),
    Pat(&'a Pat),
    Ty(&'a TypeExpr),
    StatePat(&'a StatePat),
    StateExpr(&'a StateExpr),
}

/// Pending nodes with their depth and the nearest source span (types and typestates carry none).
struct DepthWalk<'a> {
    stack: Vec<(DepthNode<'a>, usize, Span)>,
}

impl<'a> DepthWalk<'a> {
    fn drain(&mut self, max_depth: usize) -> Result<(), LangError> {
        while let Some((node, depth, span)) = self.stack.pop() {
            if depth > max_depth {
                return Err(LangError::refusal(
                    "ast-depth-limit",
                    span,
                    format!("AST nesting depth exceeds the host budget ({max_depth})"),
                ));
            }
            match node {
                DepthNode::Expr(e) => self.expr_children(e, depth),
                DepthNode::Pat(p) => self.pat_children(p, depth),
                DepthNode::Ty(t) => self.ty_children(t, depth, span),
                DepthNode::StatePat(sp) => self.state_pat_children(sp, depth),
                DepthNode::StateExpr(se) => self.state_expr_children(se, depth, span),
            }
        }
        Ok(())
    }

    fn expr(&mut self, e: &'a Expr, depth: usize) {
        self.stack.push((DepthNode::Expr(e), depth, e.span()));
    }

    fn exprs(&mut self, xs: impl IntoIterator<Item = &'a Expr>, depth: usize) {
        for x in xs {
            self.expr(x, depth);
        }
    }

    fn pat(&mut self, p: &'a Pat, depth: usize) {
        self.stack.push((DepthNode::Pat(p), depth, p.span()));
    }

    fn field_pats(&mut self, fields: &'a [FieldPat], depth: usize) {
        for f in fields {
            if let FieldPat::Named(_, p) = f {
                self.pat(p, depth);
            }
        }
    }

    fn ty(&mut self, t: &'a TypeExpr, depth: usize, anchor: Span) {
        self.stack.push((DepthNode::Ty(t), depth, anchor));
    }

    fn state_pat(&mut self, sp: &'a StatePat, depth: usize, anchor: Span) {
        self.stack.push((DepthNode::StatePat(sp), depth, anchor));
    }

    fn state_expr(&mut self, se: &'a StateExpr, depth: usize, anchor: Span) {
        self.stack.push((DepthNode::StateExpr(se), depth, anchor));
    }

    fn hook_binds(&mut self, binds: &'a [HookBind], depth: usize) {
        for hb in binds {
            self.exprs(&hb.args, depth);
            self.expr(&hb.result, depth);
        }
    }

    fn params(&mut self, params: &'a [Param]) {
        for p in params {
            self.ty(&p.ty, 1, p.span);
        }
    }

    fn field_decls(&mut self, fields: &'a [FieldDecl]) {
        for f in fields {
            self.ty(&f.ty, 1, f.span);
        }
    }

    fn variants(&mut self, variants: &'a [VariantDecl]) {
        for v in variants {
            match &v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(tys) => {
                    for t in tys {
                        self.ty(t, 1, v.span);
                    }
                }
                VariantKind::Struct(fields) => self.field_decls(fields),
            }
        }
    }

    fn tape_decls(&mut self, decls: &'a [TapeDecl]) {
        for d in decls {
            match d {
                TapeDecl::Field { ty, span, .. } => self.ty(ty, 1, *span),
                TapeDecl::Spread { .. } => {}
            }
        }
    }

    fn law(&mut self, law: &'a LawDecl) {
        match &law.body {
            LawBody::Expr(e) => self.expr(e, 1),
            LawBody::Steps {
                explicit_type_args,
                body,
                ..
            }
            | LawBody::Runs {
                explicit_type_args,
                body,
                ..
            } => {
                for t in explicit_type_args {
                    self.ty(t, 1, law.span);
                }
                self.expr(body, 1);
            }
            LawBody::ForallVal { params, body } => {
                self.params(params);
                self.expr(body, 1);
            }
        }
    }

    fn top_item(&mut self, item: &'a TopItem) {
        match item {
            TopItem::Import { .. } | TopItem::UseLawGroup(_) => {}
            TopItem::Const {
                ty, value, span, ..
            } => {
                self.ty(ty, 1, *span);
                self.expr(value, 1);
            }
            TopItem::Struct(s) => {
                self.generic_params(&s.generic_params);
                self.field_decls(&s.fields);
            }
            TopItem::Enum(e) => {
                self.generic_params(&e.generic_params);
                self.variants(&e.variants);
            }
            TopItem::Fn(f) => {
                self.generic_params(&f.generic_params);
                self.params(&f.params);
                self.ty(&f.ret_ty, 1, f.span);
                self.exprs(f.decreases.iter().chain(&f.requires), 1);
                self.expr(&f.body, 1);
            }
            TopItem::TapesGroup { decls, .. } => self.tape_decls(decls),
            TopItem::Effect(h) | TopItem::Abi(h) => {
                self.generic_params(&h.generic_params);
                for op in &h.fns {
                    self.params(&op.params);
                    self.ty(&op.ret_ty, 1, op.span);
                }
                for r in &h.rules {
                    self.params(&r.params);
                    if let Some(ret) = &r.ret_ty {
                        self.ty(ret, 1, r.span);
                    }
                }
                for l in &h.laws {
                    self.law(l);
                }
            }
            TopItem::Law(l) => self.law(l),
            TopItem::LawGroup(g) => {
                for l in &g.laws {
                    self.law(l);
                }
            }
            TopItem::Relation(r) => self.params(&r.params),
            TopItem::Refinement(r) => {
                self.generic_params(&r.generic_params);
                self.ty(&r.impl_ty, 1, r.span);
                self.ty(&r.spec_ty, 1, r.span);
                self.exprs(r.map_expr.as_ref(), 1);
            }
            TopItem::Mapping(m) => {
                self.ty(&m.src_ty, 1, m.span);
                self.ty(&m.dst_ty, 1, m.span);
                for arm in &m.arms {
                    self.pat(&arm.lhs, 1);
                    self.pat(&arm.rhs, 1);
                }
            }
            TopItem::TokensGroup { entries, .. } => {
                for entry in entries {
                    match entry {
                        TokenGroupEntry::Token(t) => self.token(t),
                        TokenGroupEntry::Spread { .. } => {}
                    }
                }
            }
            TopItem::Grammar(g) => self.grammar(&g.items),
            TopItem::Machine(m) => self.machine(m),
            TopItem::Query(q) => {
                self.params(&q.params);
                self.ty(&q.ret_ty, 1, q.span);
                self.expr(&q.body, 1);
            }
        }
    }

    fn generic_params(&mut self, params: &'a [GenericParam]) {
        for p in params {
            match p {
                GenericParam::Type {
                    abi_bound: Some(bound),
                    span,
                    ..
                } => self.ty(bound, 1, *span),
                GenericParam::Type {
                    abi_bound: None, ..
                }
                | GenericParam::ConstNat { .. } => {}
                GenericParam::RefBound {
                    impl_ty,
                    spec_ty,
                    span,
                    ..
                } => {
                    self.ty(impl_ty, 1, *span);
                    self.ty(spec_ty, 1, *span);
                }
            }
        }
    }

    fn token(&mut self, t: &'a TokenDecl) {
        if let Some(ty) = &t.ty {
            self.ty(ty, 1, t.span);
        }
    }

    fn grammar(&mut self, items: &'a [GrammarItemDecl]) {
        let mut pending: Vec<&'a GrammarItemDecl> = items.iter().collect();
        while let Some(item) = pending.pop() {
            match item {
                GrammarItemDecl::Rule { items, guard, .. } => {
                    for gi in items {
                        match gi {
                            GrammarItem::ByteRead { len_expr, .. } => {
                                self.exprs(len_expr.as_deref(), 1);
                            }
                            GrammarItem::TypedNonTerm { args, .. } => self.exprs(args, 1),
                            GrammarItem::Lit(_)
                            | GrammarItem::TokCap { .. }
                            | GrammarItem::TokVariant { .. }
                            | GrammarItem::NonTerm(_) => {}
                        }
                    }
                    self.exprs(guard.as_deref(), 1);
                }
                GrammarItemDecl::NonTermBlock { params, items, .. } => {
                    self.params(params);
                    pending.extend(items);
                }
                GrammarItemDecl::InlineToken(t) => self.token(t),
                GrammarItemDecl::Precedence { .. } | GrammarItemDecl::Format { .. } => {}
            }
        }
    }

    fn machine(&mut self, m: &'a MachineDecl) {
        self.generic_params(&m.generic_params);
        for iface in &m.ifaces {
            self.ty(iface, 1, m.span);
        }
        if let Some(ev) = &m.emits {
            self.ty(ev, 1, m.span);
        }
        for mi in &m.items {
            match mi {
                MachineItem::Tapes(decls, _) => self.tape_decls(decls),
                MachineItem::States(states, _) => self.variants(states),
                MachineItem::Rule(r) => self.rule(r),
            }
        }
    }

    fn rule(&mut self, r: &'a RuleDecl) {
        for (_, ty) in r.input.iter().chain(&r.extra_inputs) {
            self.ty(ty, 1, r.span);
        }
        if let Some(ret) = &r.ret_ty {
            self.ty(ret, 1, r.span);
        }
        if let Some(st) = &r.state_trans {
            self.state_pat(&st.from, 1, st.span);
            self.state_expr(&st.to, 1, st.span);
        }
        for d in &r.diffs {
            self.pat(&d.pat, 1);
            self.exprs(&d.after, 1);
        }
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => self.expr(e, 1),
                WhereClause::Let(p, e, _) => {
                    self.pat(p, 1);
                    self.expr(e, 1);
                }
                WhereClause::RequiresElse(e, arm, _) => {
                    self.expr(e, 1);
                    self.else_arm(arm);
                }
                WhereClause::LetElse(p, e, arm, _) => {
                    self.pat(p, 1);
                    self.expr(e, 1);
                    self.else_arm(arm);
                }
            }
        }
        self.exprs(&r.ret_expr, 1);
    }

    fn else_arm(&mut self, arm: &'a ElseArm) {
        for item in &arm.items {
            match item {
                ElseItem::Let(p, e, _) => {
                    self.pat(p, 1);
                    self.expr(e, 1);
                }
                ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => self.expr(e, 1),
                ElseItem::Goto(st, sp) => self.state_expr(st, 1, *sp),
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive traversal over every surface ast::Expr variant without a wildcard arm"
    )]
    fn expr_children(&mut self, e: &'a Expr, depth: usize) {
        let next = depth.saturating_add(1);
        for t in e.explicit_type_args() {
            self.ty(t, next, e.span());
        }
        match e {
            Expr::Unit(_)
            | Expr::Int(..)
            | Expr::BigInt(..)
            | Expr::Float(..)
            | Expr::Bool(..)
            | Expr::Str(..)
            | Expr::Var(..)
            | Expr::None(_) => {}
            Expr::Unconstrained(ty, span) => self.ty(ty, next, *span),
            Expr::Some(x, _)
            | Expr::Ok(x, _)
            | Expr::Err(x, _)
            | Expr::Try(x, _)
            | Expr::Discard(x, _)
            | Expr::Field { base: x, .. }
            | Expr::Unary { expr: x, .. }
            | Expr::Forall { pred: x, .. }
            | Expr::Exists { pred: x, .. } => self.expr(x, next),
            Expr::Pipe { lhs: a, rhs: b, .. }
            | Expr::Tuple(a, b, _, _)
            | Expr::ListCons {
                head: a, tail: b, ..
            }
            | Expr::Binary { lhs: a, rhs: b, .. } => self.exprs([&**a, &**b], next),
            Expr::TupleList(xs, _) | Expr::List(xs, _) | Expr::Call { args: xs, .. } => {
                self.exprs(xs, next);
            }
            Expr::QualCall { args, .. } => self.exprs(args.iter().flatten(), next),
            Expr::MethodCall { base, args, .. } => {
                self.expr(base, next);
                self.exprs(args, next);
            }
            Expr::CtorStruct { fields, .. } => self.exprs(fields.iter().map(|(_, v)| v), next),
            Expr::StructLit { base, fields, .. } => {
                self.exprs(base.as_deref(), next);
                self.exprs(fields.iter().map(|(_, v)| v), next);
            }
            Expr::MachineInit {
                fields, hook_binds, ..
            } => {
                self.exprs(fields.iter().map(|(_, v)| v), next);
                self.hook_binds(hook_binds, next);
            }
            Expr::MachineRun {
                fields,
                handle_arms,
                hook_binds,
                ..
            } => {
                self.exprs(fields.iter().map(|(_, v)| v), next);
                for arm in handle_arms {
                    self.state_pat(&arm.state_pat, next, arm.span);
                    self.expr(&arm.arg, next);
                }
                self.hook_binds(hook_binds, next);
            }
            Expr::ListFold {
                list: a,
                init: b,
                body: c,
                ..
            }
            | Expr::If {
                cond: a,
                then_br: b,
                else_br: c,
                ..
            } => self.exprs([&**a, &**b, &**c], next),
            Expr::Assert { cond, rest, .. } => {
                self.expr(cond, next);
                self.exprs(rest.as_deref(), depth);
            }
            Expr::Let {
                pat,
                ty,
                value,
                body,
                span,
            } => {
                self.pat(pat, next);
                if let Some(ty) = ty {
                    self.ty(ty, next, *span);
                }
                self.expr(value, next);
                self.expr(body, depth);
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee, next);
                for (p, body) in arms {
                    self.pat(p, next);
                    self.expr(body, next);
                }
            }
            Expr::TemporalMatch {
                trace,
                clauses,
                then_br,
                else_br,
                ..
            } => {
                self.exprs([&**trace, &**then_br, &**else_br], next);
                for c in clauses {
                    match c {
                        QueryClause::Requires(x, _)
                        | QueryClause::RequiresForall { pred: x, .. } => self.expr(x, next),
                        QueryClause::Let(p, x, _) => {
                            self.pat(p, next);
                            self.expr(x, next);
                        }
                    }
                }
            }
            Expr::IsPat { expr, pat, .. } => {
                self.expr(expr, next);
                self.pat(pat, next);
            }
            Expr::Lambda { params, body, .. } => {
                for p in params {
                    self.pat(p, next);
                }
                self.expr(body, next);
            }
            Expr::HandleEffect { expr, handlers, .. } => {
                self.expr(expr, next);
                self.exprs(handlers.iter().map(|(_, h)| h), next);
            }
        }
    }

    fn pat_children(&mut self, p: &'a Pat, depth: usize) {
        let next = depth.saturating_add(1);
        match p {
            Pat::Wild(_)
            | Pat::Int(..)
            | Pat::BigInt(..)
            | Pat::Float(..)
            | Pat::Bool(..)
            | Pat::Str(..)
            | Pat::Var(..)
            | Pat::None(_)
            | Pat::Bits(..)
            | Pat::ListEmpty(_) => {}
            Pat::At(_, x, _)
            | Pat::Some(x, _)
            | Pat::Ok(x, _)
            | Pat::Err(x, _)
            | Pat::Neg(x, _)
            | Pat::ListSingle(x, _) => self.pat(x, next),
            Pat::Or(a, b, _) | Pat::Tuple(a, b, _, _) | Pat::ListCons { head: a, tail: b, .. } => {
                self.pat(a, next);
                self.pat(b, next);
            }
            Pat::TupleList(xs, _) | Pat::Ctor { args: xs, .. } => {
                for x in xs {
                    self.pat(x, next);
                }
            }
            Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
                self.field_pats(fields, next);
            }
        }
    }

    fn ty_children(&mut self, t: &'a TypeExpr, depth: usize, anchor: Span) {
        let next = depth.saturating_add(1);
        match t {
            TypeExpr::Unit
            | TypeExpr::Bool
            | TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::I64
            | TypeExpr::U256
            | TypeExpr::F32
            | TypeExpr::F64
            | TypeExpr::Int
            | TypeExpr::Str
            | TypeExpr::Bytes
            | TypeExpr::ConstNat(_) => {}
            TypeExpr::Option(x)
            | TypeExpr::List(x)
            | TypeExpr::Trace(x)
            | TypeExpr::Set(x)
            | TypeExpr::Pool(x)
            | TypeExpr::MachineStates(x, _) => self.ty(x, next, anchor),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.ty(a, next, anchor);
                self.ty(b, next, anchor);
            }
            TypeExpr::Named(_, args) => {
                for a in args {
                    self.ty(a, next, anchor);
                }
            }
        }
    }

    fn state_pat_children(&mut self, sp: &'a StatePat, depth: usize) {
        let next = depth.saturating_add(1);
        match sp {
            StatePat::Unit(_) => {}
            StatePat::Tuple(_, pats) => {
                for p in pats {
                    self.pat(p, next);
                }
            }
            StatePat::Struct(_, fields) => self.field_pats(fields, next),
        }
    }

    fn state_expr_children(&mut self, se: &'a StateExpr, depth: usize, anchor: Span) {
        let next = depth.saturating_add(1);
        match se {
            StateExpr::Unit(_) => {}
            StateExpr::Tuple(_, xs) => self.exprs(xs, next),
            StateExpr::Struct(_, fields) => self.exprs(fields.iter().map(|(_, v)| v), next),
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                self.expr(cond, next);
                self.state_expr(then_st, next, anchor);
                self.state_expr(else_st, next, anchor);
            }
            StateExpr::Match { scrutinee, arms } => {
                self.expr(scrutinee, next);
                for (p, st) in arms {
                    self.pat(p, next);
                    self.state_expr(st, next, anchor);
                }
            }
        }
    }
}

#[cfg(test)]
mod depth_tests {
    use super::*;
    use crate::lang::parser::parse_program;
    use kayo_budget::HostBudgetLimits;

    fn sp() -> Span {
        Span::new(0, 1, 1, 1)
    }

    fn budget() -> usize {
        HostBudgetLimits::default().ast_depth
    }

    fn fn_program(body: Expr) -> Program {
        Program {
            items: vec![TopItem::Fn(Box::new(FnDecl {
                name: "f".into(),
                generic_params: Vec::new(),
                is_transparent: false,
                is_partial: false,
                decreases: None,
                requires: None,
                params: Vec::new(),
                ret_ty: TypeExpr::Int,
                body,
                span: sp(),
            }))],
            tests: Vec::new(),
            modules: Vec::new(),
            decl_modules: DeclModules::default(),
            pub_decls: BTreeSet::new(),
        }
    }

    /// Tears a long right spine down level by level so the test never drops it recursively.
    fn dismantle(program: Program) {
        for item in program.items {
            let TopItem::Fn(f) = item else { continue };
            let mut cur = f.body;
            loop {
                cur = match cur {
                    Expr::If { else_br: next, .. } | Expr::Let { body: next, .. } => *next,
                    _ => break,
                };
            }
        }
    }

    fn else_if_chain(levels: usize) -> Expr {
        let mut e = Expr::Int(0, sp());
        for _ in 0..levels {
            e = Expr::If {
                cond: Box::new(Expr::Bool(true, sp())),
                then_br: Box::new(Expr::Int(1, sp())),
                else_br: Box::new(e),
                span: sp(),
            };
        }
        e
    }

    fn refusal(program: &Program) -> Option<&'static str> {
        check_ast_depth(program, budget())
            .err()
            .and_then(|e| e.refusal_code())
    }

    #[test]
    fn deep_else_if_chain_is_refused_without_recursion() {
        let program = fn_program(else_if_chain(4000));
        assert_eq!(refusal(&program), Some(AST_DEPTH_REFUSAL));
        dismantle(program);
    }

    #[test]
    fn depth_budget_is_exact() {
        let at_budget = fn_program(else_if_chain(budget() - 1));
        assert_eq!(check_ast_depth(&at_budget, budget()), Ok(()));
        dismantle(at_budget);
        let over_budget = fn_program(else_if_chain(budget()));
        assert_eq!(refusal(&over_budget), Some(AST_DEPTH_REFUSAL));
        dismantle(over_budget);
    }

    #[test]
    fn nested_or_patterns_are_refused() {
        let mut pat = Pat::Wild(sp());
        for i in 0..300 {
            pat = Pat::Or(Box::new(Pat::Int(i, sp())), Box::new(pat), sp());
        }
        let program = fn_program(Expr::Match {
            scrutinee: Box::new(Expr::Int(0, sp())),
            arms: vec![(pat, Expr::Int(0, sp()))],
            span: sp(),
        });
        assert_eq!(refusal(&program), Some(AST_DEPTH_REFUSAL));
    }

    #[test]
    fn list_tail_chains_are_refused() {
        let mut pat = Pat::Wild(sp());
        let mut list = Expr::List(Vec::new(), sp());
        for i in 0..300 {
            pat = Pat::ListCons {
                head: Box::new(Pat::Var(format!("x{i}"), sp())),
                tail: Box::new(pat),
                span: sp(),
            };
            list = Expr::ListCons {
                head: Box::new(Expr::Int(0, sp())),
                tail: Box::new(list),
                span: sp(),
            };
        }
        let in_pattern = fn_program(Expr::Let {
            pat,
            ty: None,
            value: Box::new(Expr::List(Vec::new(), sp())),
            body: Box::new(Expr::Unit(sp())),
            span: sp(),
        });
        assert_eq!(refusal(&in_pattern), Some(AST_DEPTH_REFUSAL));
        assert_eq!(refusal(&fn_program(list)), Some(AST_DEPTH_REFUSAL));
    }

    #[test]
    fn nested_types_and_desugared_tuples_are_refused() {
        let mut ty = TypeExpr::Int;
        let mut tuple = Expr::Int(0, sp());
        for _ in 0..300 {
            ty = TypeExpr::Option(Box::new(ty));
            tuple = Expr::Tuple(Box::new(Expr::Int(0, sp())), Box::new(tuple), true, sp());
        }
        let mut program = fn_program(Expr::Unit(sp()));
        program.items.push(TopItem::Const {
            name: "C".into(),
            ty,
            value: Expr::Int(0, sp()),
            span: sp(),
        });
        assert_eq!(refusal(&program), Some(AST_DEPTH_REFUSAL));
        assert_eq!(refusal(&fn_program(tuple)), Some(AST_DEPTH_REFUSAL));
    }

    #[test]
    fn statement_spines_do_not_consume_depth() {
        let mut body = Expr::Var("x".into(), sp());
        for _ in 0..1000 {
            body = Expr::Let {
                pat: Pat::Var("x".into(), sp()),
                ty: None,
                value: Box::new(Expr::Int(1, sp())),
                body: Box::new(body),
                span: sp(),
            };
        }
        let program = fn_program(body);
        assert_eq!(check_ast_depth(&program, budget()), Ok(()));
        dismantle(program);
    }

    #[test]
    fn parser_accepted_programs_stay_within_budget() {
        let src = format!(
            "fn f(x: U8) -> U8 {{ {}{}1 }}\nfn g(x: U8) -> U8 {{ {}x{} }}",
            "let y = 1; ".repeat(300),
            "1 + ".repeat(199),
            "(".repeat(200),
            ")".repeat(200),
        );
        let program = parse_program(&src).expect("program parses");
        assert_eq!(check_ast_depth(&program, budget()), Ok(()));
    }
}

#[cfg(test)]
mod state_set_tests {
    use super::{AdmittedStates, TypeExpr};
    use std::collections::{BTreeMap, BTreeSet};

    #[test]
    fn erased_states_has_no_state_set_at_any_depth() {
        let named = |n: &str, args| TypeExpr::Named(n.to_owned(), args);
        let set = |t: TypeExpr, s: &str| {
            TypeExpr::MachineStates(Box::new(t), std::iter::once(s.to_owned()).collect())
        };
        let ty = |inner: TypeExpr| {
            let sw = named("Sw", vec![inner.clone()]);
            let pair = TypeExpr::Tuple(Box::new(inner.clone()), Box::new(sw), false);
            TypeExpr::Map(Box::new(TypeExpr::U8), Box::new(TypeExpr::Option(Box::new(pair))))
        };
        let conn = named("Conn", Vec::new());
        let restricted = ty(set(conn.clone(), "Open"));
        assert!(restricted.has_state_sets());
        assert_eq!(restricted.erased_states(), ty(conn.clone()));
        assert_eq!(restricted.unrestricted(), &restricted);
        assert_eq!(set(set(conn.clone(), "Open"), "Closed").erased_states(), conn);
        assert_eq!(set(ty(conn.clone()), "A").unrestricted(), &ty(conn.clone()));
        assert!(!ty(conn).has_state_sets());
    }

    #[test]
    fn restrict_args_puts_each_state_set_at_its_path() {
        let named = |n: &str, args| TypeExpr::Named(n.to_owned(), args);
        let one = |s: &str| std::iter::once(s.to_owned()).collect::<BTreeSet<_>>();
        let (conn, sw) = (named("Conn", Vec::new()), |t| named("Sw", vec![t]));
        let in_args = BTreeMap::from([(vec![1], one("On")), (vec![1, 0], one("Open"))]);
        let states = AdmittedStates::with_args(BTreeSet::new(), in_args);
        let open = TypeExpr::MachineStates(Box::new(conn.clone()), one("Open").into());
        assert_eq!(
            states.restrict_args(&[TypeExpr::U8, sw(conn)]),
            [TypeExpr::U8, TypeExpr::MachineStates(Box::new(sw(open)), one("On").into())]
        );
    }
}

#[cfg(test)]
mod const_nat_tests {
    use super::ConstNatExpr;
    use std::collections::BTreeMap;

    fn lit(n: u64) -> ConstNatExpr {
        ConstNatExpr::lit(n).expect("literal fits")
    }

    fn var(name: &str) -> ConstNatExpr {
        ConstNatExpr::var(name.to_owned())
    }

    #[test]
    fn zero_coefficients_normalize_away() {
        let n = var("N");
        assert_eq!(n.add(&lit(0)).expect("no overflow"), n);
        let n1 = n.add(&lit(1)).expect("no overflow");
        assert_eq!(n1.sub(&lit(1)).expect("no overflow"), n);
        assert_eq!(n.sub(&n).expect("no overflow"), lit(0));
        assert!(n.sub(&n).expect("no overflow").terms().is_empty());
        assert_eq!(n.scale(0).expect("no overflow"), lit(0));
        assert_eq!(
            ConstNatExpr::from_parts(3, BTreeMap::from([("N".to_owned(), 0)])),
            lit(3)
        );
    }

    #[test]
    fn linear_forms_are_canonical() {
        let n = var("N");
        let m = var("M");
        let lhs = n
            .add(&lit(2))
            .and_then(|a| a.add(&m.sub(&lit(2))?))
            .expect("no overflow");
        assert_eq!(lhs, m.add(&n).expect("no overflow"));
        assert_eq!(lhs, n.add(&m).expect("no overflow"));
        let two_n_minus_n = n.scale(2).and_then(|a| a.sub(&n)).expect("no overflow");
        assert_eq!(two_n_minus_n, n);
        assert_eq!(n.scale(3).expect("no overflow").terms().get("N"), Some(&3));
    }

    #[test]
    fn eval_and_is_lit() {
        let expr = var("N")
            .scale(2)
            .and_then(|a| a.add(&lit(1)))
            .and_then(|a| a.sub(&var("M")))
            .expect("no overflow");
        let env = BTreeMap::from([("N".to_owned(), 5), ("M".to_owned(), 3)]);
        assert_eq!(expr.eval(&env), Some(8));
        let env_neg = BTreeMap::from([("N".to_owned(), 0), ("M".to_owned(), 3)]);
        assert_eq!(expr.eval(&env_neg), None);
        assert_eq!(expr.eval(&BTreeMap::new()), None);
        assert_eq!(expr.is_lit(), None);
        assert_eq!(lit(32).is_lit(), Some(32));
        assert_eq!(lit(32).eval(&BTreeMap::new()), Some(32));
        assert_eq!(lit(0).sub(&lit(1)).expect("no overflow").is_lit(), None);
        assert_eq!(ConstNatExpr::lit(u64::MAX), None);
    }

    #[test]
    fn overflow_is_checked() {
        let big = lit(u64::try_from(i64::MAX).expect("fits"));
        assert_eq!(big.add(&lit(1)), None);
        assert_eq!(var("N").scale(i64::MAX).and_then(|a| a.scale(2)), None);
    }

    #[test]
    fn display_formatting() {
        let n = var("N");
        assert_eq!(lit(32).to_string(), "32");
        assert_eq!(n.add(&lit(1)).expect("ok").to_string(), "N + 1");
        assert_eq!(n.sub(&lit(1)).expect("ok").to_string(), "N - 1");
        assert_eq!(n.to_string(), "N");
        assert_eq!(lit(0).sub(&n).expect("ok").to_string(), "-N");
        let expr = n
            .scale(2)
            .and_then(|a| a.sub(&var("A").scale(3)?))
            .expect("ok");
        assert_eq!(expr.to_string(), "-3 * A + 2 * N");
        assert_eq!(var("M").sub(&n).expect("ok").to_string(), "M - N");
        assert_eq!(lit(0).sub(&lit(4)).expect("ok").to_string(), "-4");
    }

    #[test]
    fn subst_is_linear() {
        // (2 * N + M + 1)[N := K + 3] == 2 * K + M + 7
        let expr = var("N")
            .scale(2)
            .and_then(|a| a.add(&var("M")))
            .and_then(|a| a.add(&lit(1)))
            .expect("ok");
        let k3 = var("K").add(&lit(3)).expect("ok");
        let out = expr.subst(|n| (n == "N").then(|| k3.clone())).expect("ok");
        let want = var("K")
            .scale(2)
            .and_then(|a| a.add(&var("M")))
            .and_then(|a| a.add(&lit(7)))
            .expect("ok");
        assert_eq!(out, want);
        // (N + 1)[N := M - 1] == M
        let n1 = var("N").add(&lit(1)).expect("ok");
        let m_1 = var("M").sub(&lit(1)).expect("ok");
        assert_eq!(n1.subst(|_| Some(m_1.clone())).expect("ok"), var("M"));
        // Only the result has to fit: `MAX * A - MAX * B + 2` at `A = B = 3` is `2`.
        let max = var("A")
            .sub(&var("B"))
            .and_then(|d| d.scale(i64::MAX))
            .and_then(|d| d.add(&lit(2)))
            .expect("ok");
        assert_eq!(max.subst(|_| Some(lit(3))), Some(lit(2)));
        assert_eq!(max.subst(|v| (v == "A").then(|| lit(3))), None);
        // Three products of about `2^126` exceed `i128` before the two negative ones cancel them.
        let sum = ConstNatExpr::from_parts(
            7,
            [("A", 1), ("B", 1), ("C", 1), ("D", -1), ("E", -1), ("F", -1)]
                .map(|(v, sign)| (v.to_owned(), sign * i64::MAX))
                .into(),
        );
        assert_eq!(sum.subst(|_| Some(lit(i64::MAX.unsigned_abs()))), Some(lit(7)));
        assert_eq!(sum.subst(|_| Some(var("X").scale(i64::MAX).expect("ok"))), Some(lit(7)));
    }

    #[test]
    fn differences_record_every_possibly_negative_subtraction() {
        let (n, one) = (var("N"), lit(1));
        let back = n.sub(&one).and_then(|e| e.add(&one)).expect("ok");
        assert_eq!(back, n);
        assert_eq!(back.cmp(&n), std::cmp::Ordering::Equal);
        assert_eq!(std::collections::HashSet::from([back.clone(), n.clone()]).len(), 1);
        assert_eq!(back.differences(), [n.sub(&one).expect("ok")]);
        assert_eq!(back.possibly_negative().expect("N - 1").to_string(), "N - 1");
        for ok in [
            n.add(&one).and_then(|e| e.sub(&one)),
            n.scale(3).and_then(|e| e.sub(&n.scale(2)?)),
            lit(5).sub(&lit(5)),
        ] {
            assert_eq!(ok.expect("ok").possibly_negative(), None);
        }
        for bad in [lit(5).sub(&var("W")), lit(0).sub(&one), var("A").sub(&var("B"))] {
            let bad = bad.expect("ok");
            assert_eq!(bad.possibly_negative(), Some(&bad));
        }
        for kept in [
            back.scale(0),
            lit(7).sub(&back.scale(0).expect("ok")),
            back.rename_vars(|v| format!("{v}2")),
            n.subst(|_| Some(back.clone())),
            back.subst(|_| Some(lit(0))),
        ] {
            assert!(kept.expect("ok").possibly_negative().is_some());
        }
        assert_eq!(back.subst(|_| Some(lit(1))).expect("ok").differences(), []);
    }

    #[test]
    fn rename_vars_merges_and_normalizes() {
        let expr = var("A").sub(&var("B")).expect("ok");
        assert_eq!(expr.rename_vars(|_| "X".to_owned()).expect("ok"), lit(0));
        let renamed = expr.rename_vars(|s| format!("${s}")).expect("ok");
        assert_eq!(renamed.vars().collect::<Vec<_>>(), vec!["$A", "$B"]);
    }

    #[test]
    fn serde_roundtrip_normalizes() {
        let expr = var("N").add(&lit(1)).expect("ok");
        let json = serde_json::to_string(&expr).expect("serialize");
        let back: ConstNatExpr = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(back, expr);
        let raw: ConstNatExpr =
            serde_json::from_str(r#"{"constant":2,"terms":{"N":0,"M":1}}"#).expect("deserialize");
        assert_eq!(raw, var("M").add(&lit(2)).expect("ok"));
    }
}
