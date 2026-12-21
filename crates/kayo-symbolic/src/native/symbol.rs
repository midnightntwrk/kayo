//! Epoch-tagged interned sorts, symbols, bitflags, and dense symbol tables.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};

use kayo_hooks::{HookId, SmallInt, descriptor};
use kayo_kore::{Identifier, Sort as KoreSort};
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};
use serde::{Deserialize, Serialize};

use crate::native::term::Term;

const SMALL_INT_MIN: i64 = -128;
const SMALL_INT_MAX: i64 = 255;
const SMALL_INT_COUNT: usize = 384;

static NEXT_EPOCH: AtomicU32 = AtomicU32::new(1);

/// Monotonic definition generation tag isolating symbols and sorts across coexisting definitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DefinitionEpoch(u32);

impl DefinitionEpoch {
    /// Creates an epoch from an explicit raw identifier.
    #[must_use]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Allocates a fresh process-unique definition epoch.
    #[must_use]
    pub fn next() -> Self {
        Self(NEXT_EPOCH.fetch_add(1, Ordering::Relaxed))
    }

    /// Returns the raw `u32` epoch identifier.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// Dense interned sort index scoped to a [`DefinitionEpoch`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SortId(u32);

impl SortId {
    /// Creates a sort identifier from a dense index.
    #[must_use]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Returns the raw `u32` sort identifier.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Returns this identifier as a slice index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Dense interned symbol index scoped to a [`DefinitionEpoch`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SymbolId(u32);

impl SymbolId {
    /// Creates a symbol identifier from a dense index.
    #[must_use]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Returns the raw `u32` symbol identifier.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Returns this identifier as a slice index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Compact `u32` bitfield describing KORE symbol attributes.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct SymbolFlags(u32);

impl SymbolFlags {
    /// Empty attribute mask.
    pub const NONE: Self = Self(0);
    /// Symbol declared with `constructor{}()`.
    pub const CONSTRUCTOR: Self = Self(1 << 0);
    /// Symbol declared with `function{}()`.
    pub const FUNCTION: Self = Self(1 << 1);
    /// Symbol declared with `functional{}()`.
    pub const FUNCTIONAL: Self = Self(1 << 2);
    /// Symbol declared with `total{}()`.
    pub const TOTAL: Self = Self(1 << 3);
    /// Symbol declared with `injective{}()`.
    pub const INJECTIVE: Self = Self(1 << 4);
    /// Symbol declared with `comm{}()`.
    pub const COMMUTATIVE: Self = Self(1 << 5);
    /// Symbol declared with `assoc{}()`.
    pub const ASSOCIATIVE: Self = Self(1 << 6);
    /// Symbol declared with `idem{}()`.
    pub const IDEMPOTENT: Self = Self(1 << 7);
    /// Symbol participates in a KORE overload relation.
    pub const OVERLOADED: Self = Self(1 << 8);
    /// Symbol applications are provably defined whenever arguments are defined.
    pub const CEIL_FREE: Self = Self(1 << 9);
    /// Symbol declared as a macro or alias expansion head.
    pub const MACRO: Self = Self(1 << 10);
    /// Symbol backed by a builtin or guest hook.
    pub const HOOKED: Self = Self(1 << 11);

    /// Returns an empty flag mask.
    #[must_use]
    pub const fn empty() -> Self {
        Self::NONE
    }

    /// Creates a flag mask from raw bits.
    #[must_use]
    pub const fn from_bits(bits: u32) -> Self {
        Self(bits)
    }

    /// Returns the underlying `u32` bit representation.
    #[must_use]
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Returns `true` when no bits are set.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` when every bit in `other` is set in `self`.
    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    /// Returns `true` when any bit in `other` is set in `self`.
    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// Returns the bitwise union of `self` and `other`.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns `self` with all bits from `other` cleared.
    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
}

impl BitOr for SymbolFlags {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl BitOrAssign for SymbolFlags {
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl BitAnd for SymbolFlags {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self::Output {
        Self(self.0 & rhs.0)
    }
}

impl BitAndAssign for SymbolFlags {
    fn bitand_assign(&mut self, rhs: Self) {
        self.0 &= rhs.0;
    }
}

/// Immutable payload backing an interned [`SortRef`].
#[derive(Debug)]
pub struct SortData {
    hash: u64,
    epoch: DefinitionEpoch,
    id: SortId,
    is_variable: bool,
    name: Arc<str>,
    params: Box<[SortRef]>,
}

/// Interned, epoch-tagged sort handle with `Arc::ptr_eq` fast equality and cached hash.
#[derive(Clone, Debug)]
pub struct SortRef(Arc<SortData>);

impl SortRef {
    fn build(
        epoch: DefinitionEpoch,
        id: SortId,
        name: Arc<str>,
        params: Box<[Self]>,
        is_variable: bool,
    ) -> Self {
        let mut hasher = FxHasher::default();
        epoch.hash(&mut hasher);
        id.hash(&mut hasher);
        is_variable.hash(&mut hasher);
        name.hash(&mut hasher);
        params.len().hash(&mut hasher);
        for param in params.as_ref() {
            param.cached_hash().hash(&mut hasher);
        }
        let hash = hasher.finish();
        Self(Arc::new(SortData {
            hash,
            epoch,
            id,
            is_variable,
            name,
            params,
        }))
    }

    /// Returns the cached `u64` hash of this sort.
    #[must_use]
    pub fn cached_hash(&self) -> u64 {
        self.0.hash
    }

    /// Returns the owning definition epoch.
    #[must_use]
    pub fn epoch(&self) -> DefinitionEpoch {
        self.0.epoch
    }

    /// Returns the dense [`SortId`].
    #[must_use]
    pub fn id(&self) -> SortId {
        self.0.id
    }

    /// Returns the canonical sort name.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// Returns the interned sort parameter arguments.
    #[must_use]
    pub fn params(&self) -> &[Self] {
        &self.0.params
    }

    /// Returns `true` when this sort represents a KORE sort variable.
    #[must_use]
    pub fn is_variable(&self) -> bool {
        self.0.is_variable
    }

    /// Converts this sort reference into a [`kayo_kore::Sort`] AST node.
    #[must_use]
    pub fn to_kore_sort(&self) -> KoreSort {
        struct Frame<'a> {
            sort: &'a SortRef,
            built: Vec<KoreSort>,
        }

        if self.is_variable() {
            return KoreSort::Variable(Identifier::new(self.name()));
        }
        if self.params().is_empty() {
            return KoreSort::concrete(self.name());
        }

        let mut stack = vec![Frame {
            sort: self,
            built: Vec::with_capacity(self.params().len()),
        }];
        while let Some(last_idx) = stack.len().checked_sub(1) {
            let next_param = {
                let frame = &stack[last_idx];
                frame.sort.params().get(frame.built.len())
            };
            if let Some(param) = next_param {
                if param.is_variable() {
                    stack[last_idx]
                        .built
                        .push(KoreSort::Variable(Identifier::new(param.name())));
                } else if param.params().is_empty() {
                    stack[last_idx].built.push(KoreSort::concrete(param.name()));
                } else {
                    stack.push(Frame {
                        sort: param,
                        built: Vec::with_capacity(param.params().len()),
                    });
                }
                continue;
            }
            if let Some(done) = stack.pop() {
                let node = KoreSort::actual(done.sort.name(), done.built.into_boxed_slice());
                if let Some(parent) = stack.last_mut() {
                    parent.built.push(node);
                } else {
                    return node;
                }
            }
        }
        KoreSort::concrete(self.name())
    }

    /// Streams canonical KORE sort text directly into `out` without allocating an AST.
    ///
    /// # Errors
    /// Returns [`fmt::Error`] if writing to `out` fails.
    pub fn write_kore_sort(&self, out: &mut (impl fmt::Write + ?Sized)) -> fmt::Result {
        enum Op<'a> {
            Sort(&'a SortRef),
            Text(&'static str),
        }

        let mut stack = vec![Op::Sort(self)];
        while let Some(op) = stack.pop() {
            match op {
                Op::Text(text) => out.write_str(text)?,
                Op::Sort(sort) => {
                    out.write_str(sort.name())?;
                    if sort.is_variable() {
                        continue;
                    }
                    let params = sort.params();
                    if params.is_empty() {
                        out.write_str("{}")?;
                    } else {
                        stack.push(Op::Text("}"));
                        for (idx, param) in params.iter().enumerate().rev() {
                            stack.push(Op::Sort(param));
                            if idx > 0 {
                                stack.push(Op::Text(", "));
                            }
                        }
                        stack.push(Op::Text("{"));
                    }
                }
            }
        }
        Ok(())
    }
}

impl PartialEq for SortRef {
    fn eq(&self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        self.0.hash == other.0.hash
            && self.0.epoch == other.0.epoch
            && self.0.id == other.0.id
            && self.0.is_variable == other.0.is_variable
            && self.0.name == other.0.name
            && self.0.params == other.0.params
    }
}

impl Eq for SortRef {}

impl Hash for SortRef {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

impl fmt::Display for SortRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_kore_sort(f)
    }
}

/// Immutable payload backing an interned [`Symbol`].
#[derive(Debug)]
pub struct SymbolData {
    hash: u64,
    epoch: DefinitionEpoch,
    id: SymbolId,
    result_sort: SortId,
    flags: SymbolFlags,
    hook: Option<HookId>,
    external_hook: Option<Arc<str>>,
    name: Arc<str>,
    sort_args: Box<[SortId]>,
    arg_sorts: Box<[SortId]>,
}

/// Interned, epoch-tagged symbol handle with `Arc::ptr_eq` fast path and cached `u64` hash.
#[derive(Clone, Debug)]
pub struct Symbol(Arc<SymbolData>);

struct SymbolSpec {
    epoch: DefinitionEpoch,
    id: SymbolId,
    name: Arc<str>,
    sort_args: Box<[SortId]>,
    arg_sorts: Box<[SortId]>,
    result_sort: SortId,
    flags: SymbolFlags,
    hook: Option<HookId>,
    external_hook: Option<Arc<str>>,
}

impl Symbol {
    fn build(spec: SymbolSpec) -> Self {
        let mut hasher = FxHasher::default();
        spec.epoch.hash(&mut hasher);
        spec.id.hash(&mut hasher);
        spec.result_sort.hash(&mut hasher);
        spec.flags.hash(&mut hasher);
        spec.hook.hash(&mut hasher);
        spec.external_hook.hash(&mut hasher);
        spec.name.hash(&mut hasher);
        spec.sort_args.hash(&mut hasher);
        spec.arg_sorts.hash(&mut hasher);
        let hash = hasher.finish();
        Self(Arc::new(SymbolData {
            hash,
            epoch: spec.epoch,
            id: spec.id,
            result_sort: spec.result_sort,
            flags: spec.flags,
            hook: spec.hook,
            external_hook: spec.external_hook,
            name: spec.name,
            sort_args: spec.sort_args,
            arg_sorts: spec.arg_sorts,
        }))
    }

    /// Returns the cached `u64` hash of this symbol.
    #[must_use]
    pub fn cached_hash(&self) -> u64 {
        self.0.hash
    }

    /// Returns the owning definition epoch.
    #[must_use]
    pub fn epoch(&self) -> DefinitionEpoch {
        self.0.epoch
    }

    /// Returns the dense [`SymbolId`].
    #[must_use]
    pub fn id(&self) -> SymbolId {
        self.0.id
    }

    /// Returns the canonical symbol name.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// Returns a cloned shared reference to the canonical symbol name.
    #[must_use]
    pub fn name_arc(&self) -> Arc<str> {
        Arc::clone(&self.0.name)
    }

    /// Returns the instantiated sort arguments of this symbol.
    #[must_use]
    pub fn sort_args(&self) -> &[SortId] {
        &self.0.sort_args
    }

    /// Returns the declared argument sorts.
    #[must_use]
    pub fn arg_sorts(&self) -> &[SortId] {
        &self.0.arg_sorts
    }

    /// Returns the argument arity.
    #[must_use]
    pub fn arity(&self) -> usize {
        self.0.arg_sorts.len()
    }

    /// Returns the declared result sort.
    #[must_use]
    pub fn result_sort(&self) -> SortId {
        self.0.result_sort
    }

    /// Returns the symbol attribute bitflags.
    #[must_use]
    pub fn flags(&self) -> SymbolFlags {
        self.0.flags
    }

    /// Returns the bound builtin [`HookId`], if any.
    #[must_use]
    pub fn hook(&self) -> Option<HookId> {
        self.0.hook
    }

    /// Returns the raw custom external `[hook("...")]` name when the symbol declares a
    /// non-builtin hook, or `None` otherwise.
    #[must_use]
    pub fn external_hook(&self) -> Option<&str> {
        self.0.external_hook.as_deref()
    }

    /// Returns the canonical `[hook("...")]` name for this symbol, whether backed by a custom
    /// external hook or a builtin [`HookId`].
    #[must_use]
    pub fn hook_name(&self) -> Option<&str> {
        if let Some(ext) = self.0.external_hook.as_deref() {
            return Some(ext);
        }
        self.0
            .hook
            .and_then(descriptor)
            .map(|desc| desc.canonical_name)
    }

    /// Returns `true` when `SymbolFlags::CONSTRUCTOR` is set.
    #[must_use]
    pub fn is_constructor(&self) -> bool {
        self.0.flags.contains(SymbolFlags::CONSTRUCTOR)
    }

    /// Returns `true` when `SymbolFlags::CONSTRUCTOR` is set and neither `SymbolFlags::FUNCTION`
    /// nor `SymbolFlags::MACRO` is set.
    #[must_use]
    pub fn is_pure_constructor(&self) -> bool {
        self.is_constructor() && !self.is_function() && !self.is_macro()
    }

    /// Returns `true` when an application of this symbol is defined whenever its arguments are:
    /// a pure constructor, or a non-macro symbol flagged `CEIL_FREE`, `TOTAL`, or `FUNCTIONAL`.
    ///
    /// This is the per-symbol predicate behind the term-level `IS_CEIL_FREE` flag.
    #[must_use]
    pub fn is_locally_ceil_free(&self) -> bool {
        self.is_pure_constructor()
            || (!self.is_macro()
                && self.0.flags.intersects(
                    SymbolFlags::CEIL_FREE
                        .union(SymbolFlags::TOTAL)
                        .union(SymbolFlags::FUNCTIONAL),
                ))
    }

    /// Returns `true` when `SymbolFlags::FUNCTION` is set.
    #[must_use]
    pub fn is_function(&self) -> bool {
        self.0.flags.contains(SymbolFlags::FUNCTION)
    }

    /// Returns `true` when `SymbolFlags::FUNCTIONAL` is set.
    #[must_use]
    pub fn is_functional(&self) -> bool {
        self.0.flags.contains(SymbolFlags::FUNCTIONAL)
    }

    /// Returns `true` when `SymbolFlags::TOTAL` is set.
    #[must_use]
    pub fn is_total(&self) -> bool {
        self.0.flags.contains(SymbolFlags::TOTAL)
    }

    /// Returns `true` when `SymbolFlags::INJECTIVE` is set.
    #[must_use]
    pub fn is_injective(&self) -> bool {
        self.0.flags.contains(SymbolFlags::INJECTIVE)
    }

    /// Returns `true` when `SymbolFlags::OVERLOADED` is set.
    #[must_use]
    pub fn is_overloaded(&self) -> bool {
        self.0.flags.contains(SymbolFlags::OVERLOADED)
    }

    /// Returns `true` when `SymbolFlags::CEIL_FREE` is set.
    #[must_use]
    pub fn is_ceil_free(&self) -> bool {
        self.0.flags.contains(SymbolFlags::CEIL_FREE)
    }

    /// Returns `true` when `SymbolFlags::MACRO` is set.
    #[must_use]
    pub fn is_macro(&self) -> bool {
        self.0.flags.contains(SymbolFlags::MACRO)
    }

    /// Returns `true` when `SymbolFlags::HOOKED` is set.
    #[must_use]
    pub fn is_hooked(&self) -> bool {
        self.0.flags.contains(SymbolFlags::HOOKED)
    }
}

impl PartialEq for Symbol {
    fn eq(&self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        self.0.hash == other.0.hash
            && self.0.epoch == other.0.epoch
            && self.0.id == other.0.id
            && self.0.result_sort == other.0.result_sort
            && self.0.flags == other.0.flags
            && self.0.hook == other.0.hook
            && self.0.external_hook == other.0.external_hook
            && self.0.sort_args == other.0.sort_args
            && self.0.arg_sorts == other.0.arg_sorts
            && self.0.name == other.0.name
    }
}

impl Eq for Symbol {}

impl Hash for Symbol {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

/// KORE constructor symbol names used when externalizing a builtin collection sort.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CollectionSymbols {
    /// Empty collection symbol (for example `Lbl'Stop'List`).
    pub unit: Arc<str>,
    /// Single-item constructor symbol (for example `LblListItem`).
    pub element: Arc<str>,
    /// Binary concatenation symbol (for example `Lbl'Unds'List'Unds'`).
    pub concat: Arc<str>,
}

impl CollectionSymbols {
    /// Creates collection externalization symbols.
    #[must_use]
    pub fn new(
        unit: impl Into<Arc<str>>,
        element: impl Into<Arc<str>>,
        concat: impl Into<Arc<str>>,
    ) -> Self {
        Self {
            unit: unit.into(),
            element: element.into(),
            concat: concat.into(),
        }
    }

    /// Standard KORE symbols for `SortList`.
    #[must_use]
    pub fn default_list() -> Self {
        Self::new("Lbl'Stop'List", "LblListItem", "Lbl'Unds'List'Unds'")
    }

    /// Standard KORE symbols for `SortSet`.
    #[must_use]
    pub fn default_set() -> Self {
        Self::new("Lbl'Stop'Set", "LblSetItem", "Lbl'Unds'Set'Unds'")
    }

    /// Standard KORE symbols for `SortMap`.
    #[must_use]
    pub fn default_map() -> Self {
        Self::new(
            "Lbl'Stop'Map",
            "Lbl'UndsPipe'-'-GT-Unds'",
            "Lbl'Unds'Map'Unds'",
        )
    }
}

/// Role played by a hooked collection constructor symbol (`unit`, `element`, or `concat`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CollectionRole {
    /// Empty list constructor (e.g. `Lbl'Stop'List`).
    ListUnit(SortId),
    /// Singleton list constructor (e.g. `LblListItem`).
    ListElement(SortId),
    /// Binary list concatenation (e.g. `Lbl'Unds'List'Unds'`).
    ListConcat(SortId),
    /// Empty set constructor (e.g. `Lbl'Stop'Set`).
    SetUnit(SortId),
    /// Singleton set constructor (e.g. `LblSetItem`).
    SetElement(SortId),
    /// Binary set concatenation (e.g. `Lbl'Unds'Set'Unds'`).
    SetConcat(SortId),
    /// Empty map constructor (e.g. `Lbl'Stop'Map`).
    MapUnit(SortId),
    /// Singleton map entry constructor (e.g. `Lbl'UndsPipe'-'-GT-Unds'`).
    MapElement(SortId),
    /// Binary map concatenation (e.g. `Lbl'Unds'Map'Unds'`).
    MapConcat(SortId),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct SortKey {
    is_variable: bool,
    name: Arc<str>,
    params: Box<[SortId]>,
}

/// Epoch-scoped interning table for sorts, symbols, collection metadata, subsorts, and variable names.
#[derive(Clone, Debug)]
pub struct SymbolTable {
    epoch: DefinitionEpoch,
    sorts: Vec<SortRef>,
    sorts_by_key: FxHashMap<SortKey, SortId>,
    concrete_sorts_by_name: FxHashMap<Arc<str>, SortId>,
    symbols: Vec<Symbol>,
    symbols_by_name: FxHashMap<Arc<str>, Symbol>,
    instantiated_symbols: FxHashMap<(Arc<str>, Box<[SortId]>), Symbol>,
    functional_instances: FxHashSet<(Arc<str>, Box<[SortId]>)>,
    collections: FxHashMap<SortId, CollectionSymbols>,
    collection_explicit_attrs: FxHashMap<SortId, u8>,
    collection_roles: FxHashMap<SymbolId, CollectionRole>,
    sort_hooks: FxHashMap<SortId, HookId>,
    sort_ctor_hooks: FxHashMap<Arc<str>, HookId>,
    nat_sorts: FxHashMap<SortId, u32>,
    direct_subsorts: FxHashMap<SortId, Vec<SortId>>,
    subsorts: FxHashSet<(SortId, SortId)>,
    subsort_members: FxHashMap<SortId, FxHashSet<SortId>>,
    apart_symbol_pairs: FxHashSet<(SymbolId, SymbolId)>,
    variable_names: FxHashMap<u32, Arc<str>>,
    variable_ids_by_name: FxHashMap<Arc<str>, u32>,
    symbol_keywords: FxHashMap<SymbolId, Arc<str>>,
    keyword_symbols: FxHashMap<Arc<str>, Symbol>,
    preinterned_bools: FxHashMap<SortId, [Term; 2]>,
    preinterned_ints: FxHashMap<SortId, Box<[Term]>>,
    inj_collapse_enabled: bool,
}

impl SymbolTable {
    /// Creates an empty symbol table tagged with `epoch`.
    #[must_use]
    pub fn new(epoch: DefinitionEpoch) -> Self {
        Self {
            epoch,
            sorts: Vec::new(),
            sorts_by_key: FxHashMap::default(),
            concrete_sorts_by_name: FxHashMap::default(),
            symbols: Vec::new(),
            symbols_by_name: FxHashMap::default(),
            instantiated_symbols: FxHashMap::default(),
            functional_instances: FxHashSet::default(),
            collections: FxHashMap::default(),
            collection_explicit_attrs: FxHashMap::default(),
            collection_roles: FxHashMap::default(),
            sort_hooks: FxHashMap::default(),
            sort_ctor_hooks: FxHashMap::default(),
            nat_sorts: FxHashMap::default(),
            direct_subsorts: FxHashMap::default(),
            subsorts: FxHashSet::default(),
            subsort_members: FxHashMap::default(),
            apart_symbol_pairs: FxHashSet::default(),
            variable_names: FxHashMap::default(),
            variable_ids_by_name: FxHashMap::default(),
            symbol_keywords: FxHashMap::default(),
            keyword_symbols: FxHashMap::default(),
            preinterned_bools: FxHashMap::default(),
            preinterned_ints: FxHashMap::default(),
            inj_collapse_enabled: true,
        }
    }

    /// Creates an empty symbol table tagged with a fresh [`DefinitionEpoch`].
    #[must_use]
    pub fn with_fresh_epoch() -> Self {
        Self::new(DefinitionEpoch::next())
    }

    /// Returns the epoch assigned to every sort and symbol interned in this table.
    #[must_use]
    pub const fn epoch(&self) -> DefinitionEpoch {
        self.epoch
    }

    /// Interns a concrete zero-argument sort such as `SortInt`.
    ///
    /// # Panics
    /// Panics if more than `u32::MAX` sorts are interned into a single table.
    pub fn intern_sort(&mut self, name: &str) -> SortRef {
        self.intern_sort_inner(name, &[], false)
            .expect("zero-argument sort has no parameter lookups to fail")
    }

    /// Interns a KORE sort variable such as `S`.
    ///
    /// # Panics
    /// Panics if more than `u32::MAX` sorts are interned into a single table.
    pub fn intern_sort_variable(&mut self, name: &str) -> SortRef {
        self.intern_sort_inner(name, &[], true)
            .expect("sort variable has no parameter lookups to fail")
    }

    /// Interns a parameterized sort such as `SortList{SortInt{}}`, returning `None` if any
    /// parameter [`SortId`] is unknown in this table.
    ///
    /// # Panics
    /// Panics if more than `u32::MAX` sorts are interned into a single table.
    pub fn intern_parameterized_sort(&mut self, name: &str, params: &[SortId]) -> Option<SortRef> {
        self.intern_sort_inner(name, params, false)
    }

    fn intern_sort_inner(
        &mut self,
        name: &str,
        params: &[SortId],
        is_variable: bool,
    ) -> Option<SortRef> {
        let key = SortKey {
            is_variable,
            name: Arc::from(name),
            params: params.into(),
        };
        if let Some(&id) = self.sorts_by_key.get(&key) {
            return self.sorts.get(id.index()).cloned();
        }
        let mut resolved_params = Vec::with_capacity(params.len());
        for &param_id in params {
            resolved_params.push(self.sorts.get(param_id.index())?.clone());
        }
        let id = SortId::new(u32::try_from(self.sorts.len()).expect("sort table fits in u32"));
        let sort_ref = SortRef::build(
            self.epoch,
            id,
            Arc::clone(&key.name),
            resolved_params.into_boxed_slice(),
            is_variable,
        );
        self.sorts.push(sort_ref.clone());
        if !is_variable && params.is_empty() {
            self.concrete_sorts_by_name
                .insert(Arc::clone(&key.name), id);
        }
        self.sorts_by_key.insert(key, id);
        Some(sort_ref)
    }

    /// Resolves a dense [`SortId`] to its interned [`SortRef`].
    #[must_use]
    pub fn sort(&self, id: SortId) -> Option<&SortRef> {
        self.sorts.get(id.index())
    }

    /// Looks up a concrete zero-argument sort by canonical name in O(1) without allocation.
    #[must_use]
    pub fn sort_by_name(&self, name: &str) -> Option<&SortRef> {
        let &id = self.concrete_sorts_by_name.get(name)?;
        self.sorts.get(id.index())
    }

    /// Looks up an interned [`SortId`] matching a `kayo_kore::Sort` in O(depth) via `sorts_by_key`.
    #[must_use]
    pub fn lookup_kore_sort(&self, sort: &KoreSort) -> Option<SortId> {
        struct Frame<'a> {
            name: &'a str,
            args: &'a [KoreSort],
            built: Vec<SortId>,
        }

        match sort {
            KoreSort::Actual { name, args } if args.is_empty() => {
                return self.concrete_sorts_by_name.get(name.as_str()).copied();
            }
            KoreSort::Variable(name) => {
                let key = SortKey {
                    is_variable: true,
                    name: Arc::from(name.as_str()),
                    params: Box::new([]),
                };
                return self.sorts_by_key.get(&key).copied();
            }
            KoreSort::Actual { .. } => {}
        }

        let KoreSort::Actual { name, args } = sort else {
            return None;
        };
        let mut stack = vec![Frame {
            name: name.as_str(),
            args,
            built: Vec::with_capacity(args.len()),
        }];

        while let Some(last_idx) = stack.len().checked_sub(1) {
            let next_arg = {
                let frame = &stack[last_idx];
                frame.args.get(frame.built.len())
            };
            if let Some(arg) = next_arg {
                match arg {
                    KoreSort::Variable(var_name) => {
                        let key = SortKey {
                            is_variable: true,
                            name: Arc::from(var_name.as_str()),
                            params: Box::new([]),
                        };
                        let id = *self.sorts_by_key.get(&key)?;
                        stack[last_idx].built.push(id);
                    }
                    KoreSort::Actual {
                        name: child_name,
                        args: child_args,
                    } if child_args.is_empty() => {
                        let id = *self.concrete_sorts_by_name.get(child_name.as_str())?;
                        stack[last_idx].built.push(id);
                    }
                    KoreSort::Actual {
                        name: child_name,
                        args: child_args,
                    } => {
                        stack.push(Frame {
                            name: child_name.as_str(),
                            args: child_args,
                            built: Vec::with_capacity(child_args.len()),
                        });
                    }
                }
                continue;
            }
            if let Some(done) = stack.pop() {
                let key = SortKey {
                    is_variable: false,
                    name: Arc::from(done.name),
                    params: done.built.into_boxed_slice(),
                };
                let id = *self.sorts_by_key.get(&key)?;
                if let Some(parent) = stack.last_mut() {
                    parent.built.push(id);
                } else {
                    return Some(id);
                }
            }
        }
        None
    }

    /// Returns the number of interned sorts.
    #[must_use]
    pub fn sort_count(&self) -> usize {
        self.sorts.len()
    }

    /// Interns a monomorphic symbol by canonical name.
    ///
    /// # Panics
    /// Panics if more than `u32::MAX` symbols are interned into a single table.
    pub fn intern_symbol(
        &mut self,
        name: &str,
        arg_sorts: &[SortId],
        result_sort: SortId,
        flags: SymbolFlags,
        hook: Option<HookId>,
    ) -> Symbol {
        self.intern_polymorphic_symbol_with_external_hook(
            name,
            &[],
            arg_sorts,
            result_sort,
            flags,
            hook,
            None,
        )
    }

    /// Interns a monomorphic symbol with an optional raw external `[hook("...")]` name.
    ///
    /// # Panics
    /// Panics if more than `u32::MAX` symbols are interned into a single table.
    pub fn intern_symbol_with_external_hook(
        &mut self,
        name: &str,
        arg_sorts: &[SortId],
        result_sort: SortId,
        flags: SymbolFlags,
        hook: Option<HookId>,
        external_hook: Option<&str>,
    ) -> Symbol {
        self.intern_polymorphic_symbol_with_external_hook(
            name,
            &[],
            arg_sorts,
            result_sort,
            flags,
            hook,
            external_hook,
        )
    }

    /// Interns a symbol with explicit sort arguments by canonical name.
    ///
    /// # Panics
    /// Panics if more than `u32::MAX` symbols are interned into a single table.
    pub fn intern_polymorphic_symbol(
        &mut self,
        name: &str,
        sort_args: &[SortId],
        arg_sorts: &[SortId],
        result_sort: SortId,
        flags: SymbolFlags,
        hook: Option<HookId>,
    ) -> Symbol {
        self.intern_polymorphic_symbol_with_external_hook(
            name,
            sort_args,
            arg_sorts,
            result_sort,
            flags,
            hook,
            None,
        )
    }

    /// Interns a polymorphic symbol with an optional raw external `[hook("...")]` name.
    ///
    /// # Panics
    /// Panics if more than `u32::MAX` symbols are interned into a single table.
    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors KORE symbol declaration signature plus optional builtin and external hooks"
    )]
    pub fn intern_polymorphic_symbol_with_external_hook(
        &mut self,
        name: &str,
        sort_args: &[SortId],
        arg_sorts: &[SortId],
        result_sort: SortId,
        mut flags: SymbolFlags,
        hook: Option<HookId>,
        external_hook: Option<&str>,
    ) -> Symbol {
        if let Some(existing) = self.symbols_by_name.get(name) {
            return existing.clone();
        }
        if hook.is_some() || external_hook.is_some() {
            flags |= SymbolFlags::HOOKED;
        }
        let id =
            SymbolId::new(u32::try_from(self.symbols.len()).expect("symbol table fits in u32"));
        let name_arc: Arc<str> = Arc::from(name);
        let symbol = Symbol::build(SymbolSpec {
            epoch: self.epoch,
            id,
            name: Arc::clone(&name_arc),
            sort_args: sort_args.into(),
            arg_sorts: arg_sorts.into(),
            result_sort,
            flags,
            hook,
            external_hook: external_hook.map(Arc::from),
        });
        self.symbols.push(symbol.clone());
        self.symbols_by_name.insert(name_arc, symbol.clone());
        symbol
    }

    /// Resolves a dense [`SymbolId`] to its interned [`Symbol`].
    #[must_use]
    pub fn symbol(&self, id: SymbolId) -> Option<&Symbol> {
        self.symbols.get(id.index())
    }

    /// Looks up an interned [`Symbol`] by canonical name.
    #[must_use]
    pub fn symbol_by_name(&self, name: &str) -> Option<&Symbol> {
        self.symbols_by_name.get(name)
    }

    /// Looks up a previously instantiated polymorphic [`Symbol`] by name and concrete `sort_args`.
    #[must_use]
    pub fn lookup_instantiated_symbol(&self, name: &str, sort_args: &[SortId]) -> Option<&Symbol> {
        if sort_args.is_empty() {
            return self.symbols_by_name.get(name);
        }
        let template = self.symbols_by_name.get(name)?;
        if template.sort_args() == sort_args {
            return Some(template);
        }
        let key = (template.name_arc(), sort_args.into());
        self.instantiated_symbols.get(&key)
    }

    /// Records that a specific concrete sort instantiation `name{sort_args...}` has an explicit
    /// functional axiom (`\exists V. V = f{S...}(X...)`).
    pub fn register_functional_instance(&mut self, name: &str, sort_args: &[SortId]) {
        if sort_args.is_empty() {
            return;
        }
        let name_arc: Arc<str> = self
            .symbols_by_name
            .get(name)
            .map_or_else(|| Arc::from(name), Symbol::name_arc);
        self.functional_instances
            .insert((name_arc, Box::<[SortId]>::from(sort_args)));
    }

    /// Instantiates a declared polymorphic [`Symbol`] with concrete `sort_args`, substituting its
    /// declared sort parameters into `arg_sorts` and `result_sort` and caching the result.
    ///
    /// # Panics
    /// Panics if more than `u32::MAX` symbols are interned into a single table.
    pub fn instantiate_symbol(&mut self, name: &str, sort_args: &[SortId]) -> Option<Symbol> {
        let template = self.symbols_by_name.get(name)?.clone();
        if sort_args.is_empty() || template.sort_args() == sort_args {
            return Some(template);
        }
        let key = (template.name_arc(), Box::<[SortId]>::from(sort_args));
        if let Some(cached) = self.instantiated_symbols.get(&key) {
            return Some(cached.clone());
        }
        let param_sorts = template.sort_args();
        let subst: Vec<(SortId, SortId)> = param_sorts
            .iter()
            .copied()
            .zip(sort_args.iter().copied())
            .collect();
        let mut new_args = Vec::with_capacity(template.arg_sorts().len());
        for &arg_sort in template.arg_sorts() {
            new_args.push(self.substitute_sort(arg_sort, &subst)?);
        }
        let new_result = self.substitute_sort(template.result_sort(), &subst)?;
        let id =
            SymbolId::new(u32::try_from(self.symbols.len()).expect("symbol table fits in u32"));
        let mut flags = template.flags();
        if self.functional_instances.contains(&key) {
            flags |= SymbolFlags::FUNCTIONAL | SymbolFlags::TOTAL | SymbolFlags::CEIL_FREE;
        }
        let symbol = Symbol::build(SymbolSpec {
            epoch: self.epoch,
            id,
            name: template.name_arc(),
            sort_args: sort_args.into(),
            arg_sorts: new_args.into_boxed_slice(),
            result_sort: new_result,
            flags,
            hook: template.hook(),
            external_hook: template.0.external_hook.clone(),
        });
        self.symbols.push(symbol.clone());
        self.instantiated_symbols.insert(key, symbol.clone());
        if let Some(&role) = self.collection_roles.get(&template.id()) {
            let mapped_role = match role {
                CollectionRole::ListUnit(_) => CollectionRole::ListUnit(new_result),
                CollectionRole::ListElement(_) => CollectionRole::ListElement(new_result),
                CollectionRole::ListConcat(_) => CollectionRole::ListConcat(new_result),
                CollectionRole::SetUnit(_) => CollectionRole::SetUnit(new_result),
                CollectionRole::SetElement(_) => CollectionRole::SetElement(new_result),
                CollectionRole::SetConcat(_) => CollectionRole::SetConcat(new_result),
                CollectionRole::MapUnit(_) => CollectionRole::MapUnit(new_result),
                CollectionRole::MapElement(_) => CollectionRole::MapElement(new_result),
                CollectionRole::MapConcat(_) => CollectionRole::MapConcat(new_result),
            };
            self.collection_roles.insert(id, mapped_role);
        }
        if let Some(kw) = self.symbol_keywords.get(&template.id()).cloned() {
            self.symbol_keywords.insert(id, kw);
        }
        let template_id = template.id();
        let extra_apart: Vec<(SymbolId, SymbolId)> = self
            .apart_symbol_pairs
            .iter()
            .filter_map(|&(a, b)| {
                if a == template_id {
                    Some(if id < b { (id, b) } else { (b, id) })
                } else if b == template_id {
                    Some(if id < a { (id, a) } else { (a, id) })
                } else {
                    None
                }
            })
            .collect();
        self.apart_symbol_pairs.extend(extra_apart);
        Some(symbol)
    }

    fn substitute_sort(&mut self, sort_id: SortId, subst: &[(SortId, SortId)]) -> Option<SortId> {
        for &(from, to) in subst {
            if sort_id == from {
                return Some(to);
            }
        }
        let sort_ref = self.sorts.get(sort_id.index())?.clone();
        if sort_ref.params().is_empty() {
            return Some(sort_id);
        }
        let mut new_params = Vec::with_capacity(sort_ref.params().len());
        let mut changed = false;
        for param in sort_ref.params() {
            let mapped = self.substitute_sort(param.id(), subst)?;
            changed |= mapped != param.id();
            new_params.push(mapped);
        }
        if !changed {
            return Some(sort_id);
        }
        Some(
            self.intern_parameterized_sort(sort_ref.name(), &new_params)?
                .id(),
        )
    }

    /// Returns all interned sorts in dense [`SortId`] order.
    #[must_use]
    pub fn sorts(&self) -> &[SortRef] {
        &self.sorts
    }

    /// Returns all interned symbols in dense [`SymbolId`] order.
    #[must_use]
    pub fn symbols(&self) -> &[Symbol] {
        &self.symbols
    }

    /// Registers a builtin hook for a concrete sort (e.g. `SortN -> INT.Int`) and pre-interns
    /// common `Bool` and `Int(-128..=255)` literals for that sort.
    pub fn register_sort_hook(&mut self, sort: SortId, hook: HookId) {
        self.sort_hooks.insert(sort, hook);
        match descriptor(hook).map(|d| d.canonical_name) {
            Some("BOOL.Bool") => self.preintern_bool_sort(sort),
            Some("INT.Int") => self.preintern_int_sort(sort),
            _ => {}
        }
    }

    fn preintern_bool_sort(&mut self, sort: SortId) {
        self.preinterned_bools.entry(sort).or_insert_with(|| {
            [
                Term::bool_literal(sort, false),
                Term::bool_literal(sort, true),
            ]
        });
    }

    fn preintern_int_sort(&mut self, sort: SortId) {
        self.preinterned_ints.entry(sort).or_insert_with(|| {
            (SMALL_INT_MIN..=SMALL_INT_MAX)
                .map(|v| Term::int_literal(sort, v))
                .collect::<Vec<_>>()
                .into_boxed_slice()
        });
    }

    /// Returns a pre-interned `SortBool` literal when available, otherwise allocates one.
    #[must_use]
    pub fn bool_term(&self, sort: SortId, value: bool) -> Term {
        if let Some(pair) = self.preinterned_bools.get(&sort) {
            return pair[usize::from(value)].clone();
        }
        Term::bool_literal(sort, value)
    }

    /// Returns a pre-interned `SortInt` literal for values in `-128..=255`, otherwise allocates one.
    #[must_use]
    pub fn int_term(&self, sort: SortId, value: SmallInt) -> Term {
        if let Some(v) = value.to_i64()
            && (SMALL_INT_MIN..=SMALL_INT_MAX).contains(&v)
            && let Some(cache) = self.preinterned_ints.get(&sort)
            && let Ok(idx) = usize::try_from(v - SMALL_INT_MIN)
            && let Some(term) = cache.get(idx)
        {
            debug_assert!(idx < SMALL_INT_COUNT);
            return term.clone();
        }
        Term::int_literal(sort, value)
    }

    /// Registers a builtin hook for a parameterized sort constructor (e.g. `SortM -> MINT.MInt`).
    pub fn register_sort_ctor_hook(&mut self, ctor_name: &str, hook: HookId) {
        self.sort_ctor_hooks.insert(Arc::from(ctor_name), hook);
    }

    /// Returns the builtin [`HookId`] registered for `sort` (or its parameterized sort constructor).
    #[must_use]
    pub fn sort_hook(&self, sort: SortId) -> Option<HookId> {
        if let Some(&hook) = self.sort_hooks.get(&sort) {
            return Some(hook);
        }
        let sort_ref = self.sorts.get(sort.index())?;
        self.sort_ctor_hooks.get(sort_ref.name()).copied()
    }

    /// Returns the canonical builtin hook name registered for `sort`, if any.
    #[must_use]
    pub fn sort_hook_name(&self, sort: SortId) -> Option<&'static str> {
        let hook_id = self.sort_hook(sort)?;
        descriptor(hook_id).map(|d| d.canonical_name)
    }

    /// Registers a natural-number bitwidth sort from `[nat{}("N")]` (e.g. `Sort16 -> 16`).
    pub fn register_nat_sort(&mut self, sort: SortId, width: u32) {
        self.nat_sorts.insert(sort, width);
    }

    /// Returns the numeric width associated with a `[nat{}("N")]` sort, if registered.
    #[must_use]
    pub fn nat_sort_width(&self, sort: SortId) -> Option<u32> {
        self.nat_sorts.get(&sort).copied()
    }

    /// Extracts the bitwidth `N` from a concrete `MINT.MInt`-hooked sort such as `SortMInt{SortN{}}`.
    ///
    /// Returns `None` for a width above [`kayo_hooks::MAX_MINT_WIDTH`]: such a sort has no
    /// executable width.
    #[must_use]
    pub fn mint_bitwidth(&self, sort: SortId) -> Option<u32> {
        let sort_ref = self.sorts.get(sort.index())?;
        if sort_ref.params().len() != 1 {
            return None;
        }
        let is_mint = sort_ref.name() == "SortMInt"
            || self.sort_hook_name(sort) == Some("MINT.MInt");
        if !is_mint {
            return None;
        }
        let param = &sort_ref.params()[0];
        let width = match self.nat_sorts.get(&param.id()) {
            Some(w) => *w,
            None => param.name().strip_prefix("Sort")?.parse::<u32>().ok()?,
        };
        (width <= kayo_hooks::MAX_MINT_WIDTH).then_some(width)
    }

    /// Returns the number of interned symbols.
    #[must_use]
    pub fn symbol_count(&self) -> usize {
        self.symbols.len()
    }

    /// Enables or disables automatic sort-injection collapse (`inj{S,S}(x) => x`,
    /// `inj{T,U}(inj{S,T}(x)) => inj{S,U}(x)`).
    pub const fn set_inj_collapse_enabled(&mut self, enabled: bool) {
        self.inj_collapse_enabled = enabled;
    }

    /// Returns `true` when automatic sort-injection collapse is enabled for this definition.
    #[must_use]
    pub const fn inj_collapse_enabled(&self) -> bool {
        self.inj_collapse_enabled
    }

    /// Registers a `symbol'Kywd'{}("...")` keyword attribute for `symbol`.
    pub fn register_symbol_keyword(&mut self, symbol: Symbol, keyword: &str) {
        let kw: Arc<str> = Arc::from(keyword);
        self.symbol_keywords.insert(symbol.id(), Arc::clone(&kw));
        self.keyword_symbols.entry(kw).or_insert(symbol);
    }

    /// Returns the `symbol'Kywd'` keyword registered for `symbol_id`, if any.
    #[must_use]
    pub fn symbol_keyword(&self, symbol_id: SymbolId) -> Option<&str> {
        self.symbol_keywords.get(&symbol_id).map(Arc::as_ref)
    }

    /// Looks up a symbol by its `symbol'Kywd'` attribute value.
    #[must_use]
    pub fn symbol_by_keyword(&self, keyword: &str) -> Option<&Symbol> {
        self.keyword_symbols.get(keyword)
    }

    /// Returns the next variable id strictly greater than all registered variable ids, or `None`
    /// when `u32::MAX` is registered and no strictly greater id exists.
    #[must_use]
    pub fn next_variable_id(&self) -> Option<u32> {
        self.variable_names
            .keys()
            .copied()
            .max()
            .map_or(Some(0), |id| id.checked_add(1))
    }

    /// Registers custom KORE externalization symbols for a builtin collection sort.
    pub fn register_collection_symbols(&mut self, sort: SortId, symbols: CollectionSymbols) {
        self.collections.insert(sort, symbols);
        self.collection_explicit_attrs.insert(sort, 0b111);
    }

    /// Registers externalization symbols for a builtin collection sort with an explicit-attribute
    /// bitmask (`0b001` = unit, `0b010` = element, `0b100` = concat).
    pub fn register_collection_symbols_with_mask(
        &mut self,
        sort: SortId,
        symbols: CollectionSymbols,
        explicit_mask: u8,
    ) {
        self.collections.insert(sort, symbols);
        self.collection_explicit_attrs.insert(sort, explicit_mask);
    }

    /// Updates a collection sort's externalization symbol from a hooked symbol declaration
    /// (`LIST.unit`/`element`/`concat`, `SET.*`, `MAP.*`) unless that slot was explicitly set by
    /// a sort attribute (`unit{}`, `element{}`, `concat{}`).
    pub fn update_collection_symbol_from_hook(&mut self, role: CollectionRole, name: Arc<str>) {
        let (sort, bit) = match role {
            CollectionRole::ListUnit(s)
            | CollectionRole::SetUnit(s)
            | CollectionRole::MapUnit(s) => (s, 0b001u8),
            CollectionRole::ListElement(s)
            | CollectionRole::SetElement(s)
            | CollectionRole::MapElement(s) => (s, 0b010u8),
            CollectionRole::ListConcat(s)
            | CollectionRole::SetConcat(s)
            | CollectionRole::MapConcat(s) => (s, 0b100u8),
        };
        let mask = self.collection_explicit_attrs.entry(sort).or_insert(0);
        if (*mask & bit) != 0 {
            return;
        }
        if let Some(syms) = self.collections.get_mut(&sort) {
            match bit {
                0b001 => syms.unit = name,
                0b010 => syms.element = name,
                0b100 => syms.concat = name,
                _ => {}
            }
            *mask |= bit;
        }
    }

    /// Returns registered externalization symbols for a builtin collection sort, if any.
    #[must_use]
    pub fn collection_symbols(&self, sort: SortId) -> Option<&CollectionSymbols> {
        self.collections.get(&sort)
    }

    /// Associates a hooked collection constructor symbol with its [`CollectionRole`].
    pub fn register_collection_role(&mut self, symbol: SymbolId, role: CollectionRole) {
        self.collection_roles.insert(symbol, role);
    }

    /// Returns the [`CollectionRole`] of `symbol`, if it is a collection unit/element/concat symbol.
    #[must_use]
    pub fn collection_role(&self, symbol: SymbolId) -> Option<CollectionRole> {
        self.collection_roles.get(&symbol).copied()
    }

    /// Registers a direct subsort edge `sub < sup` from a KORE `[subsort{sub, sup}()]` axiom.
    pub fn register_subsort(&mut self, sub: SortId, sup: SortId) {
        if sub == sup {
            return;
        }
        self.direct_subsorts.entry(sub).or_default().push(sup);
        self.subsorts.insert((sub, sup));
    }

    /// Records that two head symbols are provably disjoint (`\not(\and(a(...), b(...)))`).
    pub fn register_apart_symbols(&mut self, a: SymbolId, b: SymbolId) {
        if a != b {
            let pair = if a < b { (a, b) } else { (b, a) };
            self.apart_symbol_pairs.insert(pair);
        }
    }

    /// Returns `true` when symbols `a` and `b` are explicitly recorded as disjoint by a
    /// no-confusion axiom.
    #[must_use]
    pub fn are_symbols_apart(&self, a: SymbolId, b: SymbolId) -> bool {
        if a == b {
            return false;
        }
        let pair = if a < b { (a, b) } else { (b, a) };
        self.apart_symbol_pairs.contains(&pair)
    }

    /// Computes the transitive closure of all registered direct subsort edges and downward subsort
    /// membership sets for lattice common-lower-bound queries.
    pub fn finalize_subsorts(&mut self) {
        self.subsort_members.clear();
        let keys: Vec<SortId> = self.direct_subsorts.keys().copied().collect();
        let mut stack = Vec::new();
        let mut seen = FxHashSet::default();
        for start in keys {
            stack.clear();
            seen.clear();
            if let Some(supers) = self.direct_subsorts.get(&start) {
                stack.extend(supers.iter().copied());
            }
            while let Some(sup) = stack.pop() {
                if !seen.insert(sup) {
                    continue;
                }
                if start != sup {
                    self.subsorts.insert((start, sup));
                    self.subsort_members.entry(sup).or_default().insert(start);
                }
                if let Some(next_supers) = self.direct_subsorts.get(&sup) {
                    stack.extend(next_supers.iter().copied());
                }
            }
        }
    }

    /// Returns `true` when `sub` is equal to `sup` or is a registered (transitive) subsort of `sup`.
    #[must_use]
    pub fn is_subsort(&self, sub: SortId, sup: SortId) -> bool {
        sub == sup || self.subsorts.contains(&(sub, sup))
    }

    /// Returns `true` when `sub` is a strict (transitive) subsort of `sup`.
    #[must_use]
    pub fn is_strict_subsort(&self, sub: SortId, sup: SortId) -> bool {
        sub != sup && self.subsorts.contains(&(sub, sup))
    }

    /// Returns `true` when `a` and `b` share any common lower bound in the subsort lattice
    /// (including `a == b`, `a < b`, `b < a`, or some `c` with `c < a` and `c < b`).
    #[must_use]
    pub fn have_common_subsort(&self, a: SortId, b: SortId) -> bool {
        if a == b || self.is_subsort(a, b) || self.is_subsort(b, a) {
            return true;
        }
        let (Some(sa), Some(sb)) = (self.subsort_members.get(&a), self.subsort_members.get(&b))
        else {
            return false;
        };
        if sa.len() <= sb.len() {
            sa.iter().any(|c| sb.contains(c))
        } else {
            sb.iter().any(|c| sa.contains(c))
        }
    }

    /// Associates a human-readable KORE variable name with a numeric variable identifier.
    pub fn register_variable_name(&mut self, var_id: u32, name: impl Into<Arc<str>>) {
        let arc: Arc<str> = name.into();
        self.variable_ids_by_name
            .entry(Arc::clone(&arc))
            .or_insert(var_id);
        self.variable_names.insert(var_id, arc);
    }

    /// Returns the registered KORE variable name for `var_id`, if any.
    #[must_use]
    pub fn variable_name(&self, var_id: u32) -> Option<&str> {
        self.variable_names.get(&var_id).map(Arc::as_ref)
    }

    /// Returns the registered numeric variable identifier for `name`, if any.
    #[must_use]
    pub fn variable_id(&self, name: &str) -> Option<u32> {
        self.variable_ids_by_name.get(name).copied()
    }
}
