//! Compact immutable symbolic terms with single-pass bitfield attribute synthesis,
//! `Arc::ptr_eq` DAG equality, visited-set traversal, and iterative stack-safe destruction.

use std::cell::Cell;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, ControlFlow};
use std::sync::Arc;

use kayo_hooks::{FloatLiteral, MAX_EXACT_PRECISION, MIntValue, SmallInt};
use rustc_hash::{FxHashSet, FxHasher};
use serde::{Deserialize, Serialize};

use crate::native::collections::{
    PersistentMap, PersistentSet, cmp_persistent_map, cmp_persistent_set,
};
use crate::native::symbol::{SortId, SortRef, Symbol, SymbolFlags, SymbolTable};

const INHERITED_ALL_MASK: u32 = TermFlags::IS_GROUND.bits()
    | TermFlags::IS_CONSTRUCTOR_LIKE.bits()
    | TermFlags::IS_EVALUATED.bits()
    | TermFlags::IS_CEIL_FREE.bits();

const INHERITED_ANY_MASK: u32 = TermFlags::CONTAINS_OVERLOADED.bits()
    | TermFlags::HAS_BUILTIN_COLLECTION.bits()
    | TermFlags::MAY_CONTAIN_HELD_INVALID_DV.bits();

const VISITED_PAIR_THRESHOLD: usize = 16;

/// Scoped node address used strictly within a single borrowed traversal or equality check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct NodeAddr(usize);

/// Single-pass synthesized `u32` attribute bitfield stored inline on every [`TermData`].
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct TermFlags(u32);

impl TermFlags {
    /// Empty flag mask.
    pub const NONE: Self = Self(0);
    /// Term contains no free symbolic variables.
    pub const IS_GROUND: Self = Self(1 << 0);
    /// Term is composed solely of constructors, domain values, literals, injections, and collections.
    pub const IS_CONSTRUCTOR_LIKE: Self = Self(1 << 1);
    /// Term is known to be a normal form under the current theory.
    pub const IS_EVALUATED: Self = Self(1 << 2);
    /// Term is provably defined (cannot evaluate to bottom).
    pub const IS_CEIL_FREE: Self = Self(1 << 3);
    /// Term or some subterm applies an overloaded symbol.
    pub const CONTAINS_OVERLOADED: Self = Self(1 << 4);
    /// Root node is itself a symbolic variable.
    pub const IS_SYMBOLIC_VARIABLE: Self = Self(1 << 5);
    /// Term or some subterm contains a builtin `List`, `Set`, or `Map`.
    pub const HAS_BUILTIN_COLLECTION: Self = Self(1 << 6);
    /// Root node is a `BuiltinSet` or `BuiltinMap` whose keys/elements are sorted by [`cmp_term`].
    pub const IS_SORTED_COLLECTION: Self = Self(1 << 7);
    /// Term or some descendant may contain a held invalid domain value.
    pub const MAY_CONTAIN_HELD_INVALID_DV: Self = Self(1 << 8);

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

impl BitOr for TermFlags {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl BitOrAssign for TermFlags {
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl BitAnd for TermFlags {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self::Output {
        Self(self.0 & rhs.0)
    }
}

impl BitAndAssign for TermFlags {
    fn bitand_assign(&mut self, rhs: Self) {
        self.0 &= rhs.0;
    }
}

/// Structural payload of a compact symbolic [`Term`].
#[derive(Clone, Debug)]
pub enum TermKind {
    /// Element or set variable identified by a dense `u32` id and sort.
    Variable {
        /// Dense variable identifier.
        id: u32,
        /// Declared variable sort.
        sort: SortId,
        /// `true` for a KORE set variable (`@X`), `false` for an element variable (`X`).
        is_set: bool,
    },
    /// Builtin `SortBool` literal.
    Bool(bool),
    /// Builtin `SortInt` literal stored inline for `i64` via [`SmallInt`].
    Int(SmallInt),
    /// Builtin `SortString` literal.
    String(Arc<str>),
    /// Builtin `SortBytes` literal.
    Bytes(Arc<[u8]>),
    /// General KORE domain value `\dv{S}("...")`.
    DomainValue {
        /// Domain sort.
        sort: SortId,
        /// Unquoted domain value payload.
        value: Arc<str>,
    },
    /// Interned symbol application with compact boxed argument slice.
    Application {
        /// Interned head symbol.
        symbol: Symbol,
        /// Argument subterms.
        args: Box<[Term]>,
    },
    /// Builtin `List` collection value.
    BuiltinList {
        /// Concrete list sort.
        sort: SortId,
        /// Ordered list elements.
        items: Box<[Term]>,
    },
    /// Builtin `Set` collection value.
    BuiltinSet {
        /// Concrete set sort.
        sort: SortId,
        /// Set elements (raw slice or O(log N) persistent B-tree).
        elements: PersistentSet,
    },
    /// Builtin `Map` collection value.
    BuiltinMap {
        /// Concrete map sort.
        sort: SortId,
        /// Key-value map entries (raw slice or O(log N) persistent B-tree).
        entries: PersistentMap,
    },
    /// Subsort injection `inj{from, to}(child)`.
    Injection {
        /// Source subsort.
        from: SortId,
        /// Target supersort.
        to: SortId,
        /// Injected child term.
        child: Term,
    },
    /// Pattern alias `\and{sort}(pattern, var:sort)` used in rule left-hand sides.
    As {
        /// Bound alias variable identifier.
        var_id: u32,
        /// Declared alias variable sort.
        sort: SortId,
        /// Inner pattern matched concurrently with binding `var_id`.
        pattern: Term,
    },
    /// Empty / undefined term `\bottom{sort}()`.
    Bottom {
        /// Sort of the bottom pattern.
        sort: SortId,
    },
}

impl TermKind {
    fn has_children(&self) -> bool {
        match self {
            Self::Variable { .. }
            | Self::Bool(_)
            | Self::Int(_)
            | Self::String(_)
            | Self::Bytes(_)
            | Self::DomainValue { .. }
            | Self::Bottom { .. } => false,
            Self::Application { args, .. } => !args.is_empty(),
            Self::BuiltinList { items, .. } => !items.is_empty(),
            Self::BuiltinSet { elements, .. } => !elements.is_empty(),
            Self::BuiltinMap { entries, .. } => !entries.is_empty(),
            Self::Injection { .. } | Self::As { .. } => true,
        }
    }

    fn detach_children(&mut self, fallback_sort: SortId, work: &mut Vec<Term>) {
        if !self.has_children() {
            return;
        }
        let taken = std::mem::replace(self, Self::Bottom { sort: fallback_sort });
        match taken {
            Self::Application { args, .. } => work.extend(Vec::from(args)),
            Self::BuiltinList { items, .. } => work.extend(Vec::from(items)),
            Self::BuiltinSet { elements, .. } => drop(elements),
            Self::BuiltinMap { entries, .. } => drop(entries),
            Self::Injection { child, .. } => work.push(child),
            Self::As { pattern, .. } => work.push(pattern),
            Self::Variable { .. }
            | Self::Bool(_)
            | Self::Int(_)
            | Self::String(_)
            | Self::Bytes(_)
            | Self::DomainValue { .. }
            | Self::Bottom { .. } => {}
        }
    }
}

/// Compact heap payload stored behind [`Term`] (fits within a single cache line with `Arc` header).
#[derive(Debug)]
pub struct TermData {
    hash: u64,
    flags: TermFlags,
    sort: SortId,
    kind: TermKind,
}

const _: () = assert!(std::mem::size_of::<TermData>() <= 96);

/// Immutable, reference-counted symbolic term with O(1) `Arc::ptr_eq` equality and cached hash.
#[derive(Clone)]
pub struct Term(Arc<TermData>);

impl Term {
    fn allocate(sort: SortId, kind: TermKind) -> Self {
        let (hash, flags) = compute_hash_and_flags(sort, &kind);
        Self(Arc::new(TermData {
            hash,
            flags,
            sort,
            kind,
        }))
    }

    /// Constructs a symbolic element or set variable.
    #[must_use]
    pub fn variable(id: u32, sort: SortId, is_set: bool) -> Self {
        Self::allocate(sort, TermKind::Variable { id, sort, is_set })
    }

    /// Constructs a symbolic element variable.
    #[must_use]
    pub fn element_variable(id: u32, sort: SortId) -> Self {
        Self::variable(id, sort, false)
    }

    /// Constructs a symbolic set variable.
    #[must_use]
    pub fn set_variable(id: u32, sort: SortId) -> Self {
        Self::variable(id, sort, true)
    }

    /// Constructs a builtin boolean term of `sort`.
    #[must_use]
    pub fn bool_literal(sort: SortId, value: bool) -> Self {
        Self::allocate(sort, TermKind::Bool(value))
    }

    /// Constructs a builtin integer term of `sort`.
    #[must_use]
    pub fn int_literal(sort: SortId, value: impl Into<SmallInt>) -> Self {
        Self::allocate(sort, TermKind::Int(value.into()))
    }

    /// Constructs a builtin string term of `sort`.
    #[must_use]
    pub fn string_literal(sort: SortId, value: impl Into<Arc<str>>) -> Self {
        Self::allocate(sort, TermKind::String(value.into()))
    }

    /// Constructs a builtin bytes term of `sort`.
    #[must_use]
    pub fn bytes_literal(sort: SortId, value: impl Into<Arc<[u8]>>) -> Self {
        Self::allocate(sort, TermKind::Bytes(value.into()))
    }

    /// Constructs a general domain value `\dv{sort}("value")` whose payload is already in the
    /// canonical spelling produced by its hook (for example a hook result rendered by
    /// `format_canonical` or `to_kore_string`).
    ///
    /// Conservatively sets [`TermFlags::MAY_CONTAIN_HELD_INVALID_DV`] because the sort's hook is
    /// not checked here. Code outside this crate must use [`Term::canonical_domain_value`].
    #[cfg(test)]
    #[must_use]
    pub(crate) fn domain_value(sort: SortId, value: impl Into<Arc<str>>) -> Self {
        Self::allocate(
            sort,
            TermKind::DomainValue {
                sort,
                value: value.into(),
            },
        )
    }

    /// Constructs a known-valid canonical domain value `\dv{sort}("value")` without
    /// [`TermFlags::MAY_CONTAIN_HELD_INVALID_DV`].
    #[must_use]
    pub(crate) fn valid_domain_value(sort: SortId, value: impl Into<Arc<str>>) -> Self {
        let kind = TermKind::DomainValue {
            sort,
            value: value.into(),
        };
        let (hash, flags) = compute_hash_and_flags(sort, &kind);
        Self(Arc::new(TermData {
            hash,
            flags: flags.difference(TermFlags::MAY_CONTAIN_HELD_INVALID_DV),
            sort,
            kind,
        }))
    }

    /// Constructs a held invalid domain value on a hooked sort (not ceil-free, marked with
    /// [`TermFlags::MAY_CONTAIN_HELD_INVALID_DV`]).
    #[must_use]
    pub(crate) fn held_invalid_domain_value(sort: SortId, value: impl Into<Arc<str>>) -> Self {
        let kind = TermKind::DomainValue {
            sort,
            value: value.into(),
        };
        let (hash, flags) = compute_hash_and_flags(sort, &kind);
        Self(Arc::new(TermData {
            hash,
            flags: flags.difference(TermFlags::IS_CEIL_FREE) | TermFlags::MAY_CONTAIN_HELD_INVALID_DV,
            sort,
            kind,
        }))
    }

    /// Single canonicalizer for constructing domain values `\dv{sort}("value")` against `table`.
    ///
    /// Normalizes hooked domains (`BOOL.Bool`, `INT.Int`, `STRING.String`, `BYTES.Bytes`,
    /// `FLOAT.Float` including `1.50` vs `1.5p53x11`, `MINT.MInt`) into their canonical runtime
    /// representation and marks invalid payloads on hooked sorts as held invalid domain values.
    #[must_use]
    pub fn canonical_domain_value(sort_id: SortId, value: &str, table: &SymbolTable) -> Self {
        let domain_tag = table.sort_hook_name(sort_id).or_else(|| {
            match table.sort(sort_id).map_or("", SortRef::name) {
                "SortBool" => Some("BOOL.Bool"),
                "SortInt" => Some("INT.Int"),
                "SortString" => Some("STRING.String"),
                "SortBytes" => Some("BYTES.Bytes"),
                _ => None,
            }
        });
        match domain_tag {
            Some("BOOL.Bool") => match value {
                "true" => table.bool_term(sort_id, true),
                "false" => table.bool_term(sort_id, false),
                _ => Self::held_invalid_domain_value(sort_id, value),
            },
            Some("INT.Int") => match SmallInt::parse_radix(value, 10) {
                Ok(parsed) => table.int_term(sort_id, parsed),
                Err(_) => Self::held_invalid_domain_value(sort_id, value),
            },
            Some("STRING.String") => Self::string_literal(sort_id, value),
            Some("BYTES.Bytes") => {
                let mut raw = Vec::with_capacity(value.len());
                for ch in value.chars() {
                    let Ok(byte) = u8::try_from(u32::from(ch)) else {
                        return Self::held_invalid_domain_value(sort_id, value);
                    };
                    raw.push(byte);
                }
                Self::bytes_literal(sort_id, raw)
            }
            Some("FLOAT.Float") => match FloatLiteral::parse(value) {
                Ok(lit) => Self::canonical_float_domain_value(sort_id, &lit, value),
                Err(_) => Self::held_invalid_domain_value(sort_id, value),
            },
            Some("MINT.MInt") => match MIntValue::parse_literal(value) {
                Ok(mv) => Self::valid_domain_value(sort_id, mv.format_canonical()),
                Err(_) => Self::held_invalid_domain_value(sort_id, value),
            },
            _ => Self::valid_domain_value(sort_id, value),
        }
    }

    /// Constructs the `FLOAT.Float` domain value of `lit` in its `KDFLOATCANON` spelling:
    /// canonical exact decimal for every computed finite/special literal, rational decimal spelling
    /// for out-of-range literals, and preserved spelling for uncomputed formats / unruled `p=1` ties.
    ///
    /// Precisions above [`MAX_EXACT_PRECISION`] are uncomputed formats: their spelling is
    /// preserved so that a literal's precision suffix cannot drive exact rounding into unbounded
    /// big-integer work (exponent widths are already bounded by the `fSpellBox` check).
    #[must_use]
    pub(crate) fn canonical_float_domain_value(
        sort_id: SortId,
        lit: &FloatLiteral,
        raw: &str,
    ) -> Self {
        if lit.format.precision() > MAX_EXACT_PRECISION {
            return Self::valid_domain_value(sort_id, raw);
        }
        Self::valid_domain_value(sort_id, lit.format_exact_decimal_preserving(raw))
    }

    /// Constructs a symbol application `symbol(args...)`.
    #[must_use]
    pub fn application(symbol: Symbol, args: impl Into<Box<[Self]>>) -> Self {
        let sort = symbol.result_sort();
        Self::allocate(
            sort,
            TermKind::Application {
                symbol,
                args: args.into(),
            },
        )
    }

    /// Constructs a builtin list value of `sort`.
    #[must_use]
    pub fn builtin_list(sort: SortId, items: impl Into<Box<[Self]>>) -> Self {
        Self::allocate(
            sort,
            TermKind::BuiltinList {
                sort,
                items: items.into(),
            },
        )
    }

    /// Constructs a builtin set value of `sort` (raw/unvalidated).
    #[must_use]
    pub fn builtin_set(sort: SortId, elements: impl Into<Box<[Self]>>) -> Self {
        let vec: Vec<Self> = Vec::from(elements.into());
        Self::allocate(
            sort,
            TermKind::BuiltinSet {
                sort,
                elements: PersistentSet::from_raw(vec),
            },
        )
    }

    /// Constructs a builtin set value of `sort` directly from a [`PersistentSet`] in O(1) for trees.
    #[must_use]
    pub fn builtin_set_persistent(sort: SortId, elements: PersistentSet) -> Self {
        Self::allocate(sort, TermKind::BuiltinSet { sort, elements })
    }

    /// Constructs a builtin map value of `sort` (raw/unvalidated).
    #[must_use]
    pub fn builtin_map(sort: SortId, entries: impl Into<Box<[(Self, Self)]>>) -> Self {
        let vec: Vec<(Self, Self)> = Vec::from(entries.into());
        Self::allocate(
            sort,
            TermKind::BuiltinMap {
                sort,
                entries: PersistentMap::from_raw(vec),
            },
        )
    }

    /// Constructs a builtin map value of `sort` directly from a [`PersistentMap`] in O(1) for trees.
    #[must_use]
    pub fn builtin_map_persistent(sort: SortId, entries: PersistentMap) -> Self {
        Self::allocate(sort, TermKind::BuiltinMap { sort, entries })
    }

    /// Constructs a subsort injection `inj{from, to}(child)`.
    #[must_use]
    pub fn injection(from: SortId, to: SortId, child: Self) -> Self {
        Self::allocate(to, TermKind::Injection { from, to, child })
    }

    /// Constructs a pattern alias `\and{sort}(pattern, var:sort)` for rule LHS matching.
    #[must_use]
    pub fn as_pattern(var_id: u32, sort: SortId, pattern: Self) -> Self {
        Self::allocate(
            sort,
            TermKind::As {
                var_id,
                sort,
                pattern,
            },
        )
    }

    /// Constructs a `\bottom{sort}()` term.
    #[must_use]
    pub fn bottom(sort: SortId) -> Self {
        Self::allocate(sort, TermKind::Bottom { sort })
    }

    /// Returns a term identical to `self` with [`TermFlags::IS_EVALUATED`] marked.
    #[must_use]
    pub fn with_evaluated(&self) -> Self {
        if self.is_evaluated() {
            return self.clone();
        }
        Self(Arc::new(TermData {
            hash: self.0.hash,
            flags: self.0.flags | TermFlags::IS_EVALUATED,
            sort: self.0.sort,
            kind: self.0.kind.clone(),
        }))
    }

    /// Consuming variant of [`Self::with_evaluated`] that flips [`TermFlags::IS_EVALUATED`] in
    /// place when `self` is the unique owner of its allocation, and copies otherwise.
    ///
    /// Uniqueness excludes every container, cache, and `ptr_addr`-keyed table, since each of
    /// those holds a strong reference; `Hash`/`Eq` ignore provenance flags.
    #[must_use]
    pub fn into_evaluated(mut self) -> Self {
        if self.is_evaluated() {
            return self;
        }
        if let Some(data) = Arc::get_mut(&mut self.0) {
            data.flags |= TermFlags::IS_EVALUATED;
            return self;
        }
        self.with_evaluated()
    }

    /// Returns a term identical to `self` with [`TermFlags::IS_CEIL_FREE`] cleared.
    ///
    /// Used for unconstrained/malformed domain values on hooked sorts whose definedness is not
    /// guaranteed by the domain theory.
    #[must_use]
    pub fn without_ceil_free(&self) -> Self {
        if !self.is_ceil_free() {
            return self.clone();
        }
        Self(Arc::new(TermData {
            hash: self.0.hash,
            flags: self.0.flags.difference(TermFlags::IS_CEIL_FREE),
            sort: self.0.sort,
            kind: self.0.kind.clone(),
        }))
    }

    /// Returns a term identical to `self` with [`TermFlags::IS_CEIL_FREE`] marked.
    ///
    /// Callers MUST only invoke this after proving that the term (including all collection
    /// elements/values and pairwise key apartness) is defined.
    #[must_use]
    pub fn with_ceil_free(&self) -> Self {
        self.with_extra_flags(TermFlags::IS_CEIL_FREE)
    }

    /// Returns a term identical to `self` with `extra` provenance flags set.
    ///
    /// Only provenance bits (`IS_EVALUATED`, `IS_CEIL_FREE`, `IS_SORTED_COLLECTION`) may be
    /// added via this method; structural synthesized bits are always derived from `TermKind`.
    #[must_use]
    pub(crate) fn with_extra_flags(&self, extra: TermFlags) -> Self {
        const ALLOWED_PROVENANCE_MASK: u32 = TermFlags::IS_EVALUATED.bits()
            | TermFlags::IS_CEIL_FREE.bits()
            | TermFlags::IS_SORTED_COLLECTION.bits();
        debug_assert_eq!(
            extra.bits() & !ALLOWED_PROVENANCE_MASK,
            0,
            "with_extra_flags may only set provenance flags"
        );
        if self.0.flags.contains(extra) {
            return self.clone();
        }
        Self(Arc::new(TermData {
            hash: self.0.hash,
            flags: self.0.flags | extra,
            sort: self.0.sort,
            kind: self.0.kind.clone(),
        }))
    }

    /// Returns `true` when `self` and `other` point to the exact same `TermData` allocation.
    #[must_use]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// Returns the raw address of the underlying `Arc<TermData>` allocation (valid only while
    /// a strong reference to `self` is kept alive).
    #[must_use]
    pub fn ptr_addr(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    /// Returns the strong reference count of the underlying `Arc<TermData>`.
    #[must_use]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    /// Returns the cached `u64` structural hash.
    #[must_use]
    pub fn cached_hash(&self) -> u64 {
        self.0.hash
    }

    /// Returns the synthesized attribute bitfield.
    #[must_use]
    pub fn flags(&self) -> TermFlags {
        self.0.flags
    }

    /// Returns the sort of this term.
    #[must_use]
    pub fn sort(&self) -> SortId {
        self.0.sort
    }

    /// Returns the structural [`TermKind`] payload.
    #[must_use]
    pub fn kind(&self) -> &TermKind {
        &self.0.kind
    }

    /// Returns `true` when the term contains no free symbolic variables.
    #[must_use]
    pub fn is_ground(&self) -> bool {
        self.0.flags.contains(TermFlags::IS_GROUND)
    }

    /// Returns `true` when the term is built purely from constructor-like nodes.
    #[must_use]
    pub fn is_constructor_like(&self) -> bool {
        self.0.flags.contains(TermFlags::IS_CONSTRUCTOR_LIKE)
    }

    /// Returns `true` when the term may key a validated `Set`/`Map`: ground, constructor-like,
    /// ceil-free, and free of overloaded symbols, so structural equality is semantic equality.
    #[must_use]
    pub(crate) fn is_canonical_key(&self) -> bool {
        self.is_ground()
            && self.is_constructor_like()
            && self.is_ceil_free()
            && !self.contains_overloaded()
    }

    /// Returns `true` when the term is marked as evaluated.
    #[must_use]
    pub fn is_evaluated(&self) -> bool {
        self.0.flags.contains(TermFlags::IS_EVALUATED)
    }

    /// Returns `true` when the term is provably defined (bottom-free).
    #[must_use]
    pub fn is_ceil_free(&self) -> bool {
        self.0.flags.contains(TermFlags::IS_CEIL_FREE)
    }

    /// Returns `true` when the term or any descendant applies an overloaded symbol.
    #[must_use]
    pub fn contains_overloaded(&self) -> bool {
        self.0.flags.contains(TermFlags::CONTAINS_OVERLOADED)
    }

    /// Returns `true` when this node itself is a symbolic variable.
    #[must_use]
    pub fn is_symbolic_variable(&self) -> bool {
        self.0.flags.contains(TermFlags::IS_SYMBOLIC_VARIABLE)
    }

    /// Returns `true` when the term or any descendant contains a builtin collection.
    #[must_use]
    pub fn has_builtin_collection(&self) -> bool {
        self.0.flags.contains(TermFlags::HAS_BUILTIN_COLLECTION)
    }

    /// Returns `true` when this node is a `BuiltinSet` or `BuiltinMap` whose elements/keys are
    /// known to be sorted by [`cmp_term`].
    #[must_use]
    pub fn is_sorted_collection(&self) -> bool {
        self.0.flags.contains(TermFlags::IS_SORTED_COLLECTION)
    }

    /// Returns `true` when this term or any descendant may contain a held invalid domain value.
    #[must_use]
    pub fn may_contain_held_invalid_dv(&self) -> bool {
        self.0.flags.contains(TermFlags::MAY_CONTAIN_HELD_INVALID_DV)
    }

    fn node_addr(&self) -> NodeAddr {
        NodeAddr(Arc::as_ptr(&self.0).addr())
    }

    /// Visits every unique reachable term node once in preorder (`O(|V| + |E|)` on DAGs).
    pub fn visit_terms(&self, visitor: &mut dyn FnMut(&Self) -> ControlFlow<()>) -> ControlFlow<()> {
        let mut visited = FxHashSet::default();
        self.visit_terms_with_seen(&mut visited, visitor)
    }

    pub(crate) fn visit_terms_with_seen(
        &self,
        visited: &mut FxHashSet<usize>,
        visitor: &mut dyn FnMut(&Self) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            if !visited.insert(node.node_addr().0) {
                continue;
            }
            if visitor(node).is_break() {
                return ControlFlow::Break(());
            }
            push_direct_children_rev(node, &mut stack);
        }
        ControlFlow::Continue(())
    }

    /// Returns `true` when `needle` occurs in `self` as a pointer-equal or structurally equal
    /// subterm.
    ///
    /// When `needle` is not ceil-free, ceil-free subtrees are skipped: a provably defined
    /// subtree cannot contain a possibly-undefined subterm.
    pub(crate) fn contains_subterm(&self, needle: &Self) -> bool {
        let skip_ceil_free = !needle.is_ceil_free();
        let mut visited = FxHashSet::default();
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            if (skip_ceil_free && node.is_ceil_free()) || !visited.insert(node.node_addr().0) {
                continue;
            }
            if node.ptr_eq(needle) || (node.cached_hash() == needle.cached_hash() && node == needle)
            {
                return true;
            }
            push_direct_children_rev(node, &mut stack);
        }
        false
    }

    /// Visits the head [`Symbol`] of every unique application node in preorder (`O(|V| + |E|)` on DAGs).
    pub fn visit_symbols(
        &self,
        visitor: &mut dyn FnMut(&Symbol) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        self.visit_terms(&mut |term| {
            if let TermKind::Application { symbol, .. } = term.kind() {
                visitor(symbol)
            } else {
                ControlFlow::Continue(())
            }
        })
    }
}

const DROP_STACK_RETAIN: usize = 4096;

thread_local! {
    static DROP_STACK: Cell<Vec<Term>> = const { Cell::new(Vec::new()) };
}

impl Drop for Term {
    fn drop(&mut self) {
        if !self.0.kind.has_children() || Arc::strong_count(&self.0) != 1 {
            return;
        }
        let Some(data) = Arc::get_mut(&mut self.0) else {
            return;
        };
        let mut work = DROP_STACK.try_with(Cell::take).unwrap_or_default();
        let fallback_sort = data.sort;
        data.kind.detach_children(fallback_sort, &mut work);
        while let Some(mut child) = work.pop() {
            if !child.0.kind.has_children() || Arc::strong_count(&child.0) != 1 {
                continue;
            }
            if let Some(child_data) = Arc::get_mut(&mut child.0) {
                let child_sort = child_data.sort;
                child_data.kind.detach_children(child_sort, &mut work);
            }
        }
        debug_assert!(work.is_empty());
        if work.capacity() <= DROP_STACK_RETAIN {
            let _ = DROP_STACK.try_with(|slot| {
                let previous = slot.take();
                slot.set(if previous.capacity() >= work.capacity() {
                    previous
                } else {
                    work
                });
            });
        }
    }
}

impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.0.hash != other.0.hash || self.0.sort != other.0.sort {
            return false;
        }
        terms_structurally_equal(self, other)
    }
}

impl Eq for Term {}

impl Hash for Term {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

impl fmt::Debug for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Term")
            .field("sort", &self.0.sort)
            .field("flags", &self.0.flags)
            .field("kind", &self.0.kind)
            .finish()
    }
}

fn push_direct_children_rev<'a>(term: &'a Term, stack: &mut Vec<&'a Term>) {
    match term.kind() {
        TermKind::Variable { .. }
        | TermKind::Bool(_)
        | TermKind::Int(_)
        | TermKind::String(_)
        | TermKind::Bytes(_)
        | TermKind::DomainValue { .. }
        | TermKind::Bottom { .. } => {}
        TermKind::Application { args, .. } => {
            for arg in args.iter().rev() {
                stack.push(arg);
            }
        }
        TermKind::BuiltinList { items, .. } => {
            for item in items.iter().rev() {
                stack.push(item);
            }
        }
        TermKind::BuiltinSet { elements, .. } => {
            let start = stack.len();
            stack.extend(elements.iter());
            stack[start..].reverse();
        }
        TermKind::BuiltinMap { entries, .. } => {
            let start = stack.len();
            for (key, value) in entries {
                stack.push(key);
                stack.push(value);
            }
            stack[start..].reverse();
        }
        TermKind::Injection { child, .. } => stack.push(child),
        TermKind::As { pattern, .. } => stack.push(pattern),
    }
}

fn terms_structurally_equal(left: &Term, right: &Term) -> bool {
    let mut work = vec![(left, right)];
    let mut visited: Option<FxHashSet<(NodeAddr, NodeAddr)>> = None;
    let mut steps = 0_usize;

    while let Some((lhs, rhs)) = work.pop() {
        if Arc::ptr_eq(&lhs.0, &rhs.0) {
            continue;
        }
        if lhs.0.hash != rhs.0.hash || lhs.0.sort != rhs.0.sort {
            return false;
        }
        steps += 1;
        if steps > VISITED_PAIR_THRESHOLD {
            let seen = visited.get_or_insert_with(FxHashSet::default);
            if !seen.insert((lhs.node_addr(), rhs.node_addr())) {
                continue;
            }
        }
        if !match_and_enqueue_pair(lhs.kind(), rhs.kind(), &mut work) {
            return false;
        }
    }
    true
}

fn enqueue_slice_pair<'a>(
    lhs: &'a [Term],
    rhs: &'a [Term],
    work: &mut Vec<(&'a Term, &'a Term)>,
) -> bool {
    if lhs.len() != rhs.len() {
        return false;
    }
    for (a, b) in lhs.iter().zip(rhs.iter()).rev() {
        work.push((a, b));
    }
    true
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive pairwise equality dispatch over all TermKind variants"
)]
fn match_and_enqueue_pair<'a>(
    lhs: &'a TermKind,
    rhs: &'a TermKind,
    work: &mut Vec<(&'a Term, &'a Term)>,
) -> bool {
    match (lhs, rhs) {
        (
            TermKind::Variable {
                id: la,
                sort: sa,
                is_set: seta,
            },
            TermKind::Variable {
                id: lb,
                sort: sb,
                is_set: setb,
            },
        ) => la == lb && sa == sb && seta == setb,
        (TermKind::Bool(a), TermKind::Bool(b)) => a == b,
        (TermKind::Int(a), TermKind::Int(b)) => a == b,
        (TermKind::String(a), TermKind::String(b)) => Arc::ptr_eq(a, b) || a == b,
        (TermKind::Bytes(a), TermKind::Bytes(b)) => Arc::ptr_eq(a, b) || a == b,
        (
            TermKind::DomainValue {
                sort: sa,
                value: va,
            },
            TermKind::DomainValue {
                sort: sb,
                value: vb,
            },
        ) => sa == sb && (Arc::ptr_eq(va, vb) || va == vb),
        (
            TermKind::Application {
                symbol: sa,
                args: aa,
            },
            TermKind::Application {
                symbol: sb,
                args: ab,
            },
        ) => sa == sb && enqueue_slice_pair(aa, ab, work),
        (
            TermKind::BuiltinList {
                sort: sa,
                items: ia,
            },
            TermKind::BuiltinList {
                sort: sb,
                items: ib,
            },
        ) => sa == sb && enqueue_slice_pair(ia, ib, work),
        (
            TermKind::BuiltinSet {
                sort: sa,
                elements: ea,
            },
            TermKind::BuiltinSet {
                sort: sb,
                elements: eb,
            },
        ) => {
            if sa != sb || ea.len() != eb.len() {
                return false;
            }
            let start = work.len();
            for (a, b) in ea.iter().zip(eb.iter()) {
                work.push((a, b));
            }
            work[start..].reverse();
            true
        }
        (
            TermKind::BuiltinMap {
                sort: sa,
                entries: ea,
            },
            TermKind::BuiltinMap {
                sort: sb,
                entries: eb,
            },
        ) => {
            if sa != sb || ea.len() != eb.len() {
                return false;
            }
            let start = work.len();
            for ((ka, va), (kb, vb)) in ea.iter().zip(eb.iter()) {
                work.push((ka, kb));
                work.push((va, vb));
            }
            work[start..].reverse();
            true
        }
        (
            TermKind::Injection {
                from: fa,
                to: ta,
                child: ca,
            },
            TermKind::Injection {
                from: fb,
                to: tb,
                child: cb,
            },
        ) => {
            if fa != fb || ta != tb {
                return false;
            }
            work.push((ca, cb));
            true
        }
        (
            TermKind::As {
                var_id: va,
                sort: sa,
                pattern: pa,
            },
            TermKind::As {
                var_id: vb,
                sort: sb,
                pattern: pb,
            },
        ) => {
            if va != vb || sa != sb {
                return false;
            }
            work.push((pa, pb));
            true
        }
        (TermKind::Bottom { sort: sa }, TermKind::Bottom { sort: sb }) => sa == sb,
        _ => false,
    }
}

fn fold_slice_flags_and_hash(terms: &[Term], hasher: &mut FxHasher) -> (u32, u32) {
    terms.len().hash(hasher);
    let mut and_bits = INHERITED_ALL_MASK;
    let mut or_bits = 0_u32;
    for term in terms {
        term.cached_hash().hash(hasher);
        let bits = term.flags().bits();
        and_bits &= bits;
        or_bits |= bits;
    }
    (and_bits, or_bits)
}

fn synthesize_collection_flags(
    and_bits: u32,
    or_bits: u32,
    clear_ceil_free: bool,
) -> TermFlags {
    let mut bits =
        and_bits | (or_bits & INHERITED_ANY_MASK) | TermFlags::HAS_BUILTIN_COLLECTION.bits();
    if clear_ceil_free {
        bits &= !TermFlags::IS_CEIL_FREE.bits();
    }
    TermFlags::from_bits(bits)
}

#[expect(
    clippy::too_many_lines,
    reason = "single-pass structural hash and TermFlags synthesis over all TermKind variants"
)]
fn compute_hash_and_flags(sort: SortId, kind: &TermKind) -> (u64, TermFlags) {
    let mut hasher = FxHasher::default();
    sort.hash(&mut hasher);

    let flags = match kind {
        TermKind::Variable {
            id,
            sort: var_sort,
            is_set,
        } => {
            (0_u8, id, var_sort, is_set).hash(&mut hasher);
            let mut flags = TermFlags::IS_EVALUATED | TermFlags::IS_SYMBOLIC_VARIABLE;
            if !*is_set {
                flags |= TermFlags::IS_CEIL_FREE;
            }
            flags
        }
        TermKind::Bool(value) => {
            (1_u8, value).hash(&mut hasher);
            TermFlags::from_bits(INHERITED_ALL_MASK)
        }
        TermKind::Int(value) => {
            (2_u8, value).hash(&mut hasher);
            TermFlags::from_bits(INHERITED_ALL_MASK)
        }
        TermKind::String(value) => {
            (3_u8, value).hash(&mut hasher);
            TermFlags::from_bits(INHERITED_ALL_MASK)
        }
        TermKind::Bytes(value) => {
            (4_u8, value).hash(&mut hasher);
            TermFlags::from_bits(INHERITED_ALL_MASK)
        }
        TermKind::DomainValue {
            sort: dv_sort,
            value,
        } => {
            (5_u8, dv_sort, value).hash(&mut hasher);
            TermFlags::from_bits(INHERITED_ALL_MASK | TermFlags::MAY_CONTAIN_HELD_INVALID_DV.bits())
        }
        TermKind::Application { symbol, args } => {
            (6_u8, symbol.cached_hash()).hash(&mut hasher);
            let (and_bits, or_bits) = fold_slice_flags_and_hash(args, &mut hasher);
            let mut f = synthesize_application_flags(symbol.flags(), and_bits, or_bits);
            if args
                .iter()
                .any(|a| matches!(a.kind(), TermKind::Bottom { .. }))
            {
                f = f.difference(TermFlags::IS_EVALUATED);
            }
            f
        }
        TermKind::BuiltinList {
            sort: list_sort,
            items,
        } => {
            (7_u8, list_sort).hash(&mut hasher);
            let (and_bits, or_bits) = fold_slice_flags_and_hash(items, &mut hasher);
            let mut f = synthesize_collection_flags(and_bits, or_bits, false);
            if items
                .iter()
                .any(|a| matches!(a.kind(), TermKind::Bottom { .. }))
            {
                f = f.difference(TermFlags::IS_EVALUATED);
            }
            f
        }
        TermKind::BuiltinSet {
            sort: set_sort,
            elements,
        } => {
            let (monoid_hash, and_bits, or_bits, has_bottom) = elements.summary();
            (8_u8, set_sort, elements.len(), monoid_hash).hash(&mut hasher);
            let validated = elements.is_validated_distinct();
            let mut f = synthesize_collection_flags(
                and_bits,
                or_bits,
                !validated && elements.len() > 1,
            );
            if validated || elements.len() <= 1 {
                f |= TermFlags::IS_SORTED_COLLECTION;
            }
            if has_bottom {
                f = f.difference(TermFlags::IS_EVALUATED);
            }
            f
        }
        TermKind::BuiltinMap {
            sort: map_sort,
            entries,
        } => {
            let (monoid_hash, and_bits, or_bits, has_bottom) = entries.summary();
            (9_u8, map_sort, entries.len(), monoid_hash).hash(&mut hasher);
            let validated = entries.is_validated_distinct();
            let mut f = synthesize_collection_flags(
                and_bits,
                or_bits,
                !validated && entries.len() > 1,
            );
            if validated || entries.len() <= 1 {
                f |= TermFlags::IS_SORTED_COLLECTION;
            }
            if has_bottom {
                f = f.difference(TermFlags::IS_EVALUATED);
            }
            f
        }
        TermKind::Injection { from, to, child } => {
            (10_u8, from, to, child.cached_hash()).hash(&mut hasher);
            let child_bits = child.flags().bits();
            let mut bits = (child_bits & INHERITED_ALL_MASK) | (child_bits & INHERITED_ANY_MASK);
            if matches!(
                child.kind(),
                TermKind::Injection { .. } | TermKind::Bottom { .. }
            ) {
                bits &= !TermFlags::IS_EVALUATED.bits();
            }
            TermFlags::from_bits(bits)
        }
        TermKind::As {
            var_id,
            sort: as_sort,
            pattern,
        } => {
            (12_u8, var_id, as_sort, pattern.cached_hash()).hash(&mut hasher);
            let child_bits = pattern.flags().bits();
            TermFlags::from_bits(
                (child_bits & INHERITED_ANY_MASK)
                    | (child_bits & TermFlags::IS_CEIL_FREE.bits()),
            )
        }
        TermKind::Bottom { sort: bot_sort } => {
            (11_u8, bot_sort).hash(&mut hasher);
            TermFlags::IS_GROUND | TermFlags::IS_EVALUATED
        }
    };

    (hasher.finish(), flags)
}

const fn synthesize_application_flags(
    symbol_flags: SymbolFlags,
    and_bits: u32,
    or_bits: u32,
) -> TermFlags {
    let is_macro = symbol_flags.contains(SymbolFlags::MACRO);
    let is_ctor = symbol_flags.contains(SymbolFlags::CONSTRUCTOR)
        && !symbol_flags.contains(SymbolFlags::FUNCTION)
        && !is_macro;
    let total_mask = SymbolFlags::CEIL_FREE
        .union(SymbolFlags::TOTAL)
        .union(SymbolFlags::FUNCTIONAL);
    let sym_ceil_free = is_ctor || (!is_macro && symbol_flags.intersects(total_mask));

    let mut out = (and_bits & TermFlags::IS_GROUND.bits()) | (or_bits & INHERITED_ANY_MASK);
    if is_ctor && (and_bits & TermFlags::IS_CONSTRUCTOR_LIKE.bits()) != 0 {
        out |= TermFlags::IS_CONSTRUCTOR_LIKE.bits();
    }
    if is_ctor
        && !symbol_flags.contains(SymbolFlags::OVERLOADED)
        && (and_bits & TermFlags::IS_EVALUATED.bits()) != 0
    {
        out |= TermFlags::IS_EVALUATED.bits();
    }
    if sym_ceil_free && (and_bits & TermFlags::IS_CEIL_FREE.bits()) != 0 {
        out |= TermFlags::IS_CEIL_FREE.bits();
    }
    if symbol_flags.contains(SymbolFlags::OVERLOADED) {
        out |= TermFlags::CONTAINS_OVERLOADED.bits();
    }
    TermFlags::from_bits(out)
}

/// Deterministic total structural ordering over [`Term`] values for canonicalizing
/// [`TermKind::BuiltinSet`] elements and [`TermKind::BuiltinMap`] entries.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "iterative total-order comparator over all TermKind variants"
)]
pub fn cmp_term(left: &Term, right: &Term) -> std::cmp::Ordering {
    use std::cmp::Ordering;

    if left.ptr_eq(right) {
        return Ordering::Equal;
    }
    let mut stack: smallvec::SmallVec<[(&Term, &Term); 16]> = smallvec::SmallVec::new();
    stack.push((left, right));
    while let Some((lhs, rhs)) = stack.pop() {
        if lhs.ptr_eq(rhs) {
            continue;
        }
        let sort_ord = lhs.sort().cmp(&rhs.sort());
        if sort_ord != Ordering::Equal {
            return sort_ord;
        }
        let ord = match (lhs.kind(), rhs.kind()) {
            (
                TermKind::Variable {
                    id: la,
                    sort: sa,
                    is_set: seta,
                },
                TermKind::Variable {
                    id: lb,
                    sort: sb,
                    is_set: setb,
                },
            ) => la.cmp(lb).then_with(|| sa.cmp(sb)).then_with(|| seta.cmp(setb)),
            (TermKind::Bool(a), TermKind::Bool(b)) => a.cmp(b),
            (TermKind::Int(a), TermKind::Int(b)) => a.cmp(b),
            (TermKind::String(a), TermKind::String(b)) => a.cmp(b),
            (TermKind::Bytes(a), TermKind::Bytes(b)) => a.cmp(b),
            (
                TermKind::DomainValue {
                    sort: sa,
                    value: va,
                },
                TermKind::DomainValue {
                    sort: sb,
                    value: vb,
                },
            ) => sa.cmp(sb).then_with(|| va.cmp(vb)),
            (
                TermKind::Application {
                    symbol: sa,
                    args: aa,
                },
                TermKind::Application {
                    symbol: sb,
                    args: ab,
                },
            ) => {
                let sym_ord = sa.id().cmp(&sb.id()).then_with(|| aa.len().cmp(&ab.len()));
                if sym_ord == Ordering::Equal {
                    for (a, b) in aa.iter().zip(ab.iter()).rev() {
                        stack.push((a, b));
                    }
                }
                sym_ord
            }
            (
                TermKind::BuiltinList {
                    sort: sa,
                    items: ia,
                },
                TermKind::BuiltinList {
                    sort: sb,
                    items: ib,
                },
            ) => {
                let head_ord = sa.cmp(sb).then_with(|| ia.len().cmp(&ib.len()));
                if head_ord == Ordering::Equal {
                    for (a, b) in ia.iter().zip(ib.iter()).rev() {
                        stack.push((a, b));
                    }
                }
                head_ord
            }
            (
                TermKind::BuiltinSet {
                    sort: sa,
                    elements: ea,
                },
                TermKind::BuiltinSet {
                    sort: sb,
                    elements: eb,
                },
            ) => sa.cmp(sb).then_with(|| cmp_persistent_set(ea, eb)),
            (
                TermKind::BuiltinMap {
                    sort: sa,
                    entries: ea,
                },
                TermKind::BuiltinMap {
                    sort: sb,
                    entries: eb,
                },
            ) => sa.cmp(sb).then_with(|| cmp_persistent_map(ea, eb)),
            (
                TermKind::Injection {
                    from: fa,
                    to: ta,
                    child: ca,
                },
                TermKind::Injection {
                    from: fb,
                    to: tb,
                    child: cb,
                },
            ) => {
                let head_ord = fa.cmp(fb).then_with(|| ta.cmp(tb));
                if head_ord == Ordering::Equal {
                    stack.push((ca, cb));
                }
                head_ord
            }
            (
                TermKind::As {
                    var_id: va,
                    sort: sa,
                    pattern: pa,
                },
                TermKind::As {
                    var_id: vb,
                    sort: sb,
                    pattern: pb,
                },
            ) => {
                let head_ord = va.cmp(vb).then_with(|| sa.cmp(sb));
                if head_ord == Ordering::Equal {
                    stack.push((pa, pb));
                }
                head_ord
            }
            (TermKind::Bottom { sort: sa }, TermKind::Bottom { sort: sb }) => sa.cmp(sb),
            (a, b) => term_kind_discriminant(a).cmp(&term_kind_discriminant(b)),
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

const fn term_kind_discriminant(kind: &TermKind) -> u8 {
    match kind {
        TermKind::Variable { .. } => 0,
        TermKind::Bool(_) => 1,
        TermKind::Int(_) => 2,
        TermKind::String(_) => 3,
        TermKind::Bytes(_) => 4,
        TermKind::DomainValue { .. } => 5,
        TermKind::Application { .. } => 6,
        TermKind::BuiltinList { .. } => 7,
        TermKind::BuiltinSet { .. } => 8,
        TermKind::BuiltinMap { .. } => 9,
        TermKind::Injection { .. } => 10,
        TermKind::As { .. } => 11,
        TermKind::Bottom { .. } => 12,
    }
}

#[cfg(test)]
mod drop_tests {
    use std::cell::RefCell;

    use super::{DROP_STACK, Term, TermKind};
    use crate::native::symbol::{DefinitionEpoch, SortId, Symbol, SymbolFlags, SymbolTable};

    struct Fx {
        s: SortId,
        c0: Symbol,
        c1: Symbol,
        p2: Symbol,
        f: Symbol,
    }

    fn fx() -> Fx {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let s = table.intern_sort("SortS").id();
        let c0 = table.intern_symbol("Lblc0", &[], s, SymbolFlags::CONSTRUCTOR, None);
        let c1 = table.intern_symbol("Lblc1", &[s], s, SymbolFlags::CONSTRUCTOR, None);
        let p2 = table.intern_symbol("Lblp2", &[s, s], s, SymbolFlags::CONSTRUCTOR, None);
        let f = table.intern_symbol("Lblf", &[s], s, SymbolFlags::FUNCTION, None);
        Fx { s, c0, c1, p2, f }
    }

    fn chain(fx: &Fx, depth: usize, leaf: Term) -> Term {
        let mut t = leaf;
        for _ in 0..depth {
            t = Term::application(fx.c1.clone(), vec![t]);
        }
        t
    }

    fn drop_stack_is_empty() -> bool {
        DROP_STACK.with(|slot| {
            let v = slot.take();
            let empty = v.is_empty();
            slot.set(v);
            empty
        })
    }

    fn on_small_stack(f: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(f)
            .expect("spawn small-stack thread")
            .join()
            .expect("small-stack thread must not panic or overflow");
    }

    #[test]
    fn drop_deep_chain_no_stack_overflow() {
        on_small_stack(|| {
            let fx = fx();
            let leaf = Term::application(fx.c0.clone(), Vec::new());
            let deep = chain(&fx, 200_000, leaf);
            drop(deep);
            assert!(drop_stack_is_empty(), "I-DROP-1: only empty vectors are retained");
        });
    }

    #[test]
    fn drop_reenters_through_persistent_set() {
        on_small_stack(|| {
            let fx = fx();
            let leaf = Term::application(fx.c0.clone(), Vec::new());
            let mut spine = leaf.clone();
            for i in 0..2_000_usize {
                let inner = chain(&fx, 50 + (i % 7), leaf.clone());
                let set = Term::builtin_set(fx.s, vec![inner]);
                spine = Term::application(fx.p2.clone(), vec![set, spine]);
            }
            let mut nested = chain(&fx, 1_000, leaf.clone());
            for _ in 0..32 {
                let set = Term::builtin_set(fx.s, vec![chain(&fx, 100, nested)]);
                nested = Term::application(fx.c1.clone(), vec![set]);
            }
            let root = Term::application(fx.p2.clone(), vec![spine, nested]);
            drop(root);
            assert!(drop_stack_is_empty());
        });
    }

    thread_local! {
        static HELD: RefCell<Option<Term>> = const { RefCell::new(None) };
    }

    #[test]
    fn drop_during_tls_teardown() {
        on_small_stack(|| {
            let fx = fx();
            let leaf = Term::application(fx.c0.clone(), Vec::new());
            let warm = chain(&fx, 10_000, leaf.clone());
            drop(warm);
            let deep = chain(&fx, 100_000, leaf);
            HELD.with(|slot| *slot.borrow_mut() = Some(deep));
        });
    }

    #[test]
    fn drop_shared_child_survives() {
        let fx = fx();
        let leaf = Term::application(fx.c0.clone(), Vec::new());
        let shared = chain(&fx, 5_000, leaf.clone());
        let parent_a = Term::application(fx.p2.clone(), vec![shared.clone(), leaf.clone()]);
        let parent_b = Term::application(fx.c1.clone(), vec![shared.clone()]);
        let independent_copy =
            Term::application(fx.c1.clone(), vec![chain(&fx, 5_000, leaf.clone())]);
        drop(shared);
        drop(parent_a);
        assert!(!parent_b.ptr_eq(&independent_copy));
        assert_eq!(parent_b, independent_copy);
        let TermKind::Application { args, .. } = parent_b.kind() else {
            panic!("parent_b is an application");
        };
        assert_eq!(args[0].strong_count(), 1, "parent_b is now the sole owner");
        assert!(drop_stack_is_empty());
    }

    #[test]
    fn into_evaluated_in_place_when_unique() {
        let fx = fx();
        let leaf = Term::application(fx.c0.clone(), Vec::new());
        let unique = Term::application(fx.f.clone(), vec![leaf.clone()]);
        assert!(!unique.is_evaluated());
        let addr = unique.ptr_addr();
        let flipped = unique.into_evaluated();
        assert!(flipped.is_evaluated());
        assert_eq!(flipped.ptr_addr(), addr, "unique owner flips the flag in place");

        let shared = Term::application(fx.f.clone(), vec![leaf]);
        let witness = shared.clone();
        let shared_addr = shared.ptr_addr();
        let copied = shared.into_evaluated();
        assert!(copied.is_evaluated());
        assert_ne!(copied.ptr_addr(), shared_addr, "shared allocation is copied");
        assert!(!witness.is_evaluated(), "other owners never observe the flip");
        assert_eq!(copied, witness, "Eq ignores provenance flags");
        assert_eq!(copied.cached_hash(), witness.cached_hash());

        let again = copied.clone().into_evaluated();
        assert!(again.ptr_eq(&copied), "already-evaluated terms are returned unchanged");
    }

    #[test]
    fn contains_subterm_finds_shared_and_structurally_equal_occurrences() {
        let fx = fx();
        let leaf = Term::application(fx.c0.clone(), Vec::new());
        let partial = Term::application(fx.f.clone(), vec![Term::variable(0, fx.s, false)]);
        let haystack = Term::application(
            fx.p2.clone(),
            vec![chain(&fx, 40, leaf.clone()), chain(&fx, 3, partial.clone())],
        );

        assert!(haystack.contains_subterm(&haystack));
        assert!(haystack.contains_subterm(&partial));
        let rebuilt = Term::application(fx.f.clone(), vec![Term::variable(0, fx.s, false)]);
        assert!(!rebuilt.ptr_eq(&partial));
        assert!(haystack.contains_subterm(&rebuilt), "structural equality suffices");
        assert!(haystack.contains_subterm(&chain(&fx, 40, leaf.clone())));

        let other = Term::application(fx.f.clone(), vec![Term::variable(1, fx.s, false)]);
        assert!(!haystack.contains_subterm(&other));
        assert!(!chain(&fx, 40, leaf).contains_subterm(&partial));
    }
}
