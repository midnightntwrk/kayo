//! Indexed grammar IR with `O(1)` label lookup and precomputed priority/associativity bit-tables.

use std::collections::{BTreeMap, VecDeque};

use kayo_kore::Span;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;

use crate::FrontendError;
use crate::outer::{
    Associativity, OuterAttribute, OuterModule, OuterSentence, PriorityBlock, SyntaxBody,
    SyntaxDecl, SyntaxItem, SyntaxProduction,
};
use crate::sort_dag::{SortDag, SortId};

/// Dense identifier for a compiled grammar production.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ProductionId(pub u32);

impl ProductionId {
    /// Returns this production identifier as a `usize` slice index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Dense identifier for a compiled lexical token kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct TokenKindId(pub u32);

impl TokenKindId {
    /// Returns this token kind identifier as a `usize` slice index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Pattern backing a lexical token definition.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TokenPattern {
    /// Exact literal terminal string (for example `"+"`, `"\\top"`, `"("`).
    Literal(String),
    /// Regular expression pattern from `r"..."`.
    Regex(String),
}

/// Compiled lexical token specification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TokenDef {
    /// Dense token kind identifier.
    pub id: TokenKindId,
    /// Literal or regular expression pattern.
    pub pattern: TokenPattern,
    /// Lexical precedence from `prec(N)` (defaults to `0`).
    pub precedence: i32,
    /// `true` when declared by a `[token]` production rather than a keyword literal.
    pub is_token_sort: bool,
}

/// Single element in a compiled production right-hand side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum GrammarItem {
    /// Terminal token matched by the lexer.
    Terminal(TokenKindId),
    /// Nonterminal sort matched by the parser.
    NonTerminal(SortId),
}

/// Compact bitmask of semantic and disambiguation attributes on a [`Production`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ProductionFlags(u16);

impl ProductionFlags {
    /// Bracket production (`[bracket]`) that resets priority/associativity barriers.
    pub const BRACKET: u16 = 1 << 0;
    /// Preferred reading (`[prefer]`).
    pub const PREFER: u16 = 1 << 1;
    /// Avoided reading (`[avoid]`).
    pub const AVOID: u16 = 1 << 2;
    /// Token production (`[token]`).
    pub const TOKEN: u16 = 1 << 3;
    /// Label-only production (`[onlyLabel]`), excluded from mixfix parsing.
    pub const ONLY_LABEL: u16 = 1 << 4;
    /// Function production (`[function]`).
    pub const FUNCTION: u16 = 1 << 5;
    /// Total function production (`[total]`).
    pub const TOTAL: u16 = 1 << 6;
    /// Left-associative production (`[left]`).
    pub const LEFT: u16 = 1 << 7;
    /// Right-associative production (`[right]`).
    pub const RIGHT: u16 = 1 << 8;
    /// Non-associative production (`[non-assoc]`).
    pub const NON_ASSOC: u16 = 1 << 9;
    /// Transparent single-nonterminal subsort injection.
    pub const SUBSORT_INJECTION: u16 = 1 << 10;
    /// Generated cons production for `List{...}` / `NeList{...}`.
    pub const USER_LIST_CONS: u16 = 1 << 11;
    /// Generated empty-list production for `List{...}`.
    pub const USER_LIST_NIL: u16 = 1 << 12;
    /// Generated single-element production for `List{...}` / `NeList{...}`.
    pub const USER_LIST_SINGLE: u16 = 1 << 13;

    /// Creates an empty flag set.
    #[must_use]
    pub const fn empty() -> Self {
        Self(0)
    }

    /// Sets a bitmask flag.
    pub fn set(&mut self, bit: u16) {
        self.0 |= bit;
    }

    /// Returns the raw flag bitmask.
    #[must_use]
    pub const fn bits(self) -> u16 {
        self.0
    }

    /// Returns `true` if `bit` is set.
    #[must_use]
    pub const fn contains(self, bit: u16) -> bool {
        (self.0 & bit) != 0
    }

    /// Returns `true` if `[bracket]` is set.
    #[must_use]
    pub const fn is_bracket(self) -> bool {
        self.contains(Self::BRACKET)
    }

    /// Returns `true` if `[prefer]` is set.
    #[must_use]
    pub const fn is_prefer(self) -> bool {
        self.contains(Self::PREFER)
    }

    /// Returns `true` if `[avoid]` is set.
    #[must_use]
    pub const fn is_avoid(self) -> bool {
        self.contains(Self::AVOID)
    }

    /// Returns `true` if `[token]` is set.
    #[must_use]
    pub const fn is_token(self) -> bool {
        self.contains(Self::TOKEN)
    }

    /// Returns `true` if `[onlyLabel]` is set.
    #[must_use]
    pub const fn is_only_label(self) -> bool {
        self.contains(Self::ONLY_LABEL)
    }

    /// Returns `true` if `[function]` is set.
    #[must_use]
    pub const fn is_function(self) -> bool {
        self.contains(Self::FUNCTION)
    }

    /// Returns `true` if `[total]` is set.
    #[must_use]
    pub const fn is_total(self) -> bool {
        self.contains(Self::TOTAL)
    }

    /// Returns `true` if `[left]` is set.
    #[must_use]
    pub const fn is_left(self) -> bool {
        self.contains(Self::LEFT)
    }

    /// Returns `true` if `[right]` is set.
    #[must_use]
    pub const fn is_right(self) -> bool {
        self.contains(Self::RIGHT)
    }

    /// Returns `true` if `[non-assoc]` is set.
    #[must_use]
    pub const fn is_non_assoc(self) -> bool {
        self.contains(Self::NON_ASSOC)
    }

    /// Returns `true` if this production is a subsort injection.
    #[inline]
    #[must_use]
    pub const fn is_subsort_injection(self) -> bool {
        self.contains(Self::SUBSORT_INJECTION)
    }

    /// Returns `true` if this production is a generated user-list cons production.
    #[inline]
    #[must_use]
    pub const fn is_user_list_cons(self) -> bool {
        self.contains(Self::USER_LIST_CONS)
    }

    /// Returns `true` if this production is a generated user-list empty production.
    #[inline]
    #[must_use]
    pub const fn is_user_list_nil(self) -> bool {
        self.contains(Self::USER_LIST_NIL)
    }

    /// Returns `true` if this production is a generated user-list single-element production.
    #[inline]
    #[must_use]
    pub const fn is_user_list_single(self) -> bool {
        self.contains(Self::USER_LIST_SINGLE)
    }
}

/// Metadata recorded for each compiled `List{Elem, sep}` / `NeList{Elem, sep}` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UserListMeta {
    /// Declared list sort (e.g. `KoreSorts`, `KoreModules`).
    pub list_sort: SortId,
    /// Element sort (e.g. `KoreSort`, `KoreModule`).
    pub elem_sort: SortId,
    /// Non-empty helper sort (`$NeList_<L>` for `List`, equal to `list_sort` for `NeList`).
    pub ne_sort: SortId,
    /// Separator literal between list elements (may be empty `""`).
    pub separator: String,
    /// `true` when declared with `NeList{...}`, `false` for nullable `List{...}`.
    pub non_empty: bool,
    /// Cons symbol label (e.g. `kore'Sorts`).
    pub cons_label: String,
    /// Nil terminator symbol label (e.g. `.List{"kore'Sorts"}`).
    pub nil_label: String,
    /// Production ID of the compiled cons production.
    pub cons_prod: ProductionId,
}

/// Compiled grammar production stored in [`Grammar::productions`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    /// Dense production identifier.
    pub id: ProductionId,
    /// Left-hand side sort.
    pub lhs: SortId,
    /// Sequence of terminal and nonterminal items.
    pub items: SmallVec<[GrammarItem; 4]>,
    /// Optional `KLabel` / symbol name (explicit or derived).
    pub label: Option<String>,
    /// Number of nonterminal children in `items`.
    pub arity: u16,
    /// Semantic and disambiguation flags.
    pub flags: ProductionFlags,
    /// Original outer attributes.
    pub attributes: Vec<OuterAttribute>,
    /// Source byte span of the originating production.
    pub span: Span,
}

/// Precomputed compact bit-matrices encoding priority and associativity restrictions between
/// productions so disambiguation checks run in `O(1)` without scanning productions or allocating
/// `O(P^2)` matrices for unconstrained productions.
#[derive(Clone, Debug, Default)]
pub struct PackedFilter {
    prod_count: usize,
    prod_to_compact: Vec<u32>,
    compact_count: usize,
    words_per_row: usize,
    priority_forbidden: Vec<u64>,
    left_assoc_forbidden: Vec<u64>,
    right_assoc_forbidden: Vec<u64>,
    pending_priority: Vec<(ProductionId, ProductionId)>,
    pending_left: Vec<(ProductionId, ProductionId)>,
    pending_right: Vec<(ProductionId, ProductionId)>,
    closed: bool,
}

impl PackedFilter {
    const UNMAPPED: u32 = u32::MAX;

    /// Allocates an empty filter builder for `prod_count` productions.
    #[must_use]
    pub fn new(prod_count: usize) -> Self {
        Self {
            prod_count,
            prod_to_compact: vec![Self::UNMAPPED; prod_count],
            compact_count: 0,
            words_per_row: 0,
            priority_forbidden: Vec::new(),
            left_assoc_forbidden: Vec::new(),
            right_assoc_forbidden: Vec::new(),
            pending_priority: Vec::new(),
            pending_left: Vec::new(),
            pending_right: Vec::new(),
            closed: false,
        }
    }

    /// Marks `child` as strictly lower priority than `parent`.
    pub fn forbid_priority(&mut self, parent: ProductionId, child: ProductionId) {
        if parent.index() < self.prod_count && child.index() < self.prod_count {
            self.pending_priority.push((parent, child));
            self.closed = false;
        }
    }

    /// Marks `child` as forbidden in the right-exposed child position of `parent` (`left` / `non-assoc`).
    pub fn forbid_left_assoc(&mut self, parent: ProductionId, child: ProductionId) {
        if parent.index() < self.prod_count && child.index() < self.prod_count {
            self.pending_left.push((parent, child));
            self.closed = false;
        }
    }

    /// Marks `child` as forbidden in the left-exposed child position of `parent` (`right` / `non-assoc`).
    pub fn forbid_right_assoc(&mut self, parent: ProductionId, child: ProductionId) {
        if parent.index() < self.prod_count && child.index() < self.prod_count {
            self.pending_right.push((parent, child));
            self.closed = false;
        }
    }

    /// Compacts constrained productions and computes transitive closure of the priority relation
    /// via packed bitrow OR propagation.
    pub fn close_priorities(&mut self) {
        self.prod_to_compact.fill(Self::UNMAPPED);
        self.compact_count = 0;

        let map_prod = |prod_to_compact: &mut [u32], compact_count: &mut usize, id: ProductionId| -> usize {
            let entry = &mut prod_to_compact[id.index()];
            if *entry == Self::UNMAPPED {
                let c = *compact_count;
                *entry = u32::try_from(c).unwrap_or(u32::MAX - 1);
                *compact_count += 1;
                c
            } else {
                *entry as usize
            }
        };

        for &(p, c) in &self.pending_priority {
            let _ = map_prod(&mut self.prod_to_compact, &mut self.compact_count, p);
            let _ = map_prod(&mut self.prod_to_compact, &mut self.compact_count, c);
        }
        for &(p, c) in &self.pending_left {
            let _ = map_prod(&mut self.prod_to_compact, &mut self.compact_count, p);
            let _ = map_prod(&mut self.prod_to_compact, &mut self.compact_count, c);
        }
        for &(p, c) in &self.pending_right {
            let _ = map_prod(&mut self.prod_to_compact, &mut self.compact_count, p);
            let _ = map_prod(&mut self.prod_to_compact, &mut self.compact_count, c);
        }

        let n = self.compact_count;
        let w = n.div_ceil(64);
        self.words_per_row = w;
        let len = n * w;
        self.priority_forbidden = vec![0; len];
        self.left_assoc_forbidden = vec![0; len];
        self.right_assoc_forbidden = vec![0; len];

        for &(p, c) in &self.pending_priority {
            let pi = self.prod_to_compact[p.index()] as usize;
            let ci = self.prod_to_compact[c.index()] as usize;
            self.priority_forbidden[pi * w + (ci >> 6)] |= 1_u64 << (ci & 63);
        }
        for &(p, c) in &self.pending_left {
            let pi = self.prod_to_compact[p.index()] as usize;
            let ci = self.prod_to_compact[c.index()] as usize;
            self.left_assoc_forbidden[pi * w + (ci >> 6)] |= 1_u64 << (ci & 63);
        }
        for &(p, c) in &self.pending_right {
            let pi = self.prod_to_compact[p.index()] as usize;
            let ci = self.prod_to_compact[c.index()] as usize;
            self.right_assoc_forbidden[pi * w + (ci >> 6)] |= 1_u64 << (ci & 63);
        }

        for k in 0..n {
            let k_word = k >> 6;
            let k_mask = 1_u64 << (k & 63);
            let k_base = k * w;
            for i in 0..n {
                let i_base = i * w;
                if (self.priority_forbidden[i_base + k_word] & k_mask) != 0 {
                    for word in 0..w {
                        let bits = self.priority_forbidden[k_base + word];
                        self.priority_forbidden[i_base + word] |= bits;
                    }
                }
            }
        }

        self.pending_priority.clear();
        self.pending_left.clear();
        self.pending_right.clear();
        self.closed = true;
    }

    /// Returns `true` iff `child` is forbidden directly under `parent` by priority rules.
    #[inline]
    #[must_use]
    pub fn is_priority_forbidden(&self, parent: ProductionId, child: ProductionId) -> bool {
        if !self.closed {
            return self.pending_priority.contains(&(parent, child));
        }
        self.test_bit(&self.priority_forbidden, parent, child)
    }

    /// Returns `true` iff `child` is forbidden in the right-exposed position of `parent`
    /// (`left` or `non-assoc`).
    #[inline]
    #[must_use]
    pub fn is_left_assoc_forbidden(&self, parent: ProductionId, child: ProductionId) -> bool {
        if !self.closed {
            return self.pending_left.contains(&(parent, child));
        }
        self.test_bit(&self.left_assoc_forbidden, parent, child)
    }

    /// Returns `true` iff `child` is forbidden in the left-exposed position of `parent`
    /// (`right` or `non-assoc`).
    #[inline]
    #[must_use]
    pub fn is_right_assoc_forbidden(&self, parent: ProductionId, child: ProductionId) -> bool {
        if !self.closed {
            return self.pending_right.contains(&(parent, child));
        }
        self.test_bit(&self.right_assoc_forbidden, parent, child)
    }

    /// Returns every `(parent, child, mask)` restriction in ascending `(parent, child)` order.
    ///
    /// Mask bit `1` is a priority restriction, bit `2` a left-associativity restriction, and
    /// bit `4` a right-associativity restriction. Closed filters report the transitive priority
    /// closure.
    #[must_use]
    pub fn restriction_pairs(&self) -> Vec<(ProductionId, ProductionId, u8)> {
        if !self.closed {
            let mut merged: BTreeMap<(ProductionId, ProductionId), u8> = BTreeMap::new();
            for (pairs, bit) in [
                (&self.pending_priority, 1_u8),
                (&self.pending_left, 2_u8),
                (&self.pending_right, 4_u8),
            ] {
                for &pair in pairs {
                    *merged.entry(pair).or_insert(0) |= bit;
                }
            }
            return merged
                .into_iter()
                .map(|((parent, child), mask)| (parent, child, mask))
                .collect();
        }
        let mut compact_to_prod = vec![ProductionId(0); self.compact_count];
        for (prod_idx, &compact) in self.prod_to_compact.iter().enumerate() {
            if compact != Self::UNMAPPED
                && let Some(slot) = compact_to_prod.get_mut(compact as usize)
            {
                *slot = ProductionId(u32::try_from(prod_idx).unwrap_or(u32::MAX));
            }
        }
        let w = self.words_per_row;
        let mut out = Vec::new();
        for (pi, &parent) in compact_to_prod.iter().enumerate() {
            for (ci, &child) in compact_to_prod.iter().enumerate() {
                let word = pi * w + (ci >> 6);
                let bit = 1_u64 << (ci & 63);
                let mut mask = 0_u8;
                if (self.priority_forbidden[word] & bit) != 0 {
                    mask |= 1;
                }
                if (self.left_assoc_forbidden[word] & bit) != 0 {
                    mask |= 2;
                }
                if (self.right_assoc_forbidden[word] & bit) != 0 {
                    mask |= 4;
                }
                if mask != 0 {
                    out.push((parent, child, mask));
                }
            }
        }
        out.sort_unstable();
        out
    }

    #[inline]
    fn test_bit(&self, table: &[u64], parent: ProductionId, child: ProductionId) -> bool {
        if self.words_per_row == 0
            || parent.index() >= self.prod_count
            || child.index() >= self.prod_count
        {
            return false;
        }
        let pi = self.prod_to_compact[parent.index()];
        if pi == Self::UNMAPPED {
            return false;
        }
        let ci = self.prod_to_compact[child.index()];
        if ci == Self::UNMAPPED {
            return false;
        }
        let word = (pi as usize) * self.words_per_row + ((ci as usize) >> 6);
        let mask = 1_u64 << ((ci as usize) & 63);
        (table[word] & mask) != 0
    }
}

/// Compiled, indexed grammar ready for hybrid-DFA lexing and arena Earley parsing.
#[derive(Clone, Debug)]
pub struct Grammar {
    /// Interned sorts and `O(1)` bitset subsort closure.
    pub sort_dag: SortDag,
    /// Deduplicated lexical token definitions.
    pub tokens: Vec<TokenDef>,
    /// Custom `#Layout` regex patterns declared by the grammar (empty means default K layout).
    pub custom_layout: Vec<String>,
    /// Dense table of compiled productions.
    pub productions: Vec<Production>,
    /// Parseable productions indexed directly by `SortId::index()`.
    pub productions_by_lhs: Vec<SmallVec<[ProductionId; 4]>>,
    /// Productions starting with a nonterminal or empty RHS, indexed by `SortId::index()`.
    pub(crate) non_term_prods_by_lhs: Vec<SmallVec<[ProductionId; 4]>>,
    /// Sorted `(first_token, prod_id)` pairs per LHS sort for `O(log k)` lookahead prediction.
    pub(crate) term_prods_by_lhs: Vec<Vec<(TokenKindId, ProductionId)>>,
    /// `O(1)` label-to-production index eliminating linear production scans.
    pub productions_by_label: FxHashMap<String, SmallVec<[ProductionId; 2]>>,
    /// Precomputed nullability table indexed by `SortId::index()`.
    pub nullable_sorts: Vec<bool>,
    /// Compiled user-defined `List{...}` / `NeList{...}` declarations.
    pub user_lists: Vec<UserListMeta>,
    /// Precomputed priority and associativity bit-tables.
    pub packed_filter: PackedFilter,
    pub(crate) module_names: Vec<String>,
    pub(crate) production_modules: Vec<SmallVec<[u32; 2]>>,
}

impl Grammar {
    /// Returns a parsing view exposing only productions declared in `visible_modules`.
    ///
    /// Production identifiers, tokens, labels, and priority tables are shared with `self`, so
    /// lowering tables keyed by [`ProductionId`] stay valid for every view.
    #[must_use]
    pub(crate) fn restricted_to_modules(&self, visible_modules: &FxHashSet<&str>) -> Self {
        let visible_ids: Vec<bool> = self
            .module_names
            .iter()
            .map(|name| visible_modules.contains(name.as_str()))
            .collect();
        let is_visible = |pid: ProductionId| {
            self.production_modules
                .get(pid.index())
                .is_some_and(|mods| mods.iter().any(|&m| visible_ids[m as usize]))
        };
        let productions_by_lhs: Vec<SmallVec<[ProductionId; 4]>> = self
            .productions_by_lhs
            .iter()
            .map(|prods| prods.iter().copied().filter(|&pid| is_visible(pid)).collect())
            .collect();
        let nullable_sorts =
            compute_nullability_where(self.sort_dag.len(), &self.productions, &is_visible);
        let (non_term_prods_by_lhs, term_prods_by_lhs) =
            build_lookahead_tables(&self.productions, &productions_by_lhs);
        Self {
            sort_dag: self.sort_dag.clone(),
            tokens: self.tokens.clone(),
            custom_layout: self.custom_layout.clone(),
            productions: self.productions.clone(),
            productions_by_lhs,
            non_term_prods_by_lhs,
            term_prods_by_lhs,
            productions_by_label: self.productions_by_label.clone(),
            nullable_sorts,
            user_lists: self.user_lists.clone(),
            packed_filter: self.packed_filter.clone(),
            module_names: self.module_names.clone(),
            production_modules: self.production_modules.clone(),
        }
    }

    /// Returns `true` when every parseable production is declared in `visible_modules`.
    #[must_use]
    pub(crate) fn all_productions_visible_in(&self, visible_modules: &FxHashSet<&str>) -> bool {
        let visible_ids: Vec<bool> = self
            .module_names
            .iter()
            .map(|name| visible_modules.contains(name.as_str()))
            .collect();
        self.productions_by_lhs.iter().flatten().all(|pid| {
            self.production_modules
                .get(pid.index())
                .is_some_and(|mods| mods.iter().any(|&m| visible_ids[m as usize]))
        })
    }

    /// Compiles an indexed [`Grammar`] from a slice of outer modules rooted at `main_module`.
    ///
    /// Resolves module imports respecting `public`/`private` visibility, expands `List`/`NeList`
    /// productions, computes the `SortDag` transitive closure, and precomputes `productions_by_lhs`,
    /// `productions_by_label`, nullability, and `packed_filter` bit-tables.
    ///
    /// # Errors
    /// Returns [`FrontendError::Lowering`] if `main_module` or an imported module is missing, if
    /// the subsort hierarchy contains a cycle, or if a `#Layout` production is malformed.
    pub fn from_outer_modules(
        modules: &[OuterModule],
        main_module: &str,
    ) -> Result<Self, FrontendError> {
        let visible = collect_visible_modules(modules, main_module)?;
        let mut builder = GrammarBuilder::new(&visible);
        builder.build(&visible)
    }

    /// Compiles an indexed [`Grammar`] directly from a pre-resolved slice of outer modules.
    ///
    /// # Errors
    /// Returns [`FrontendError::Lowering`] if the subsort hierarchy contains a cycle or a
    /// `#Layout` production is malformed.
    pub(crate) fn from_flat_modules(modules: &[OuterModule]) -> Result<Self, FrontendError> {
        let refs: Vec<&OuterModule> = modules.iter().collect();
        let mut builder = GrammarBuilder::new(&refs);
        builder.build(&refs)
    }

    /// Returns all productions matching `label` in `O(1)` expected time.
    #[inline]
    #[must_use]
    pub fn productions_for_label(&self, label: &str) -> &[ProductionId] {
        self.productions_by_label
            .get(label)
            .map_or(&[], SmallVec::as_slice)
    }

    /// Returns all mixfix-parseable productions with left-hand side `sort` in `O(1)` time.
    #[inline]
    #[must_use]
    pub fn productions_for_lhs(&self, sort: SortId) -> &[ProductionId] {
        self.productions_by_lhs
            .get(sort.index())
            .map_or(&[], SmallVec::as_slice)
    }

    #[inline]
    pub(crate) fn non_term_productions_for_lhs(&self, sort: SortId) -> &[ProductionId] {
        self.non_term_prods_by_lhs
            .get(sort.index())
            .map_or(&[], SmallVec::as_slice)
    }

    #[inline]
    pub(crate) fn term_productions_for_lhs(
        &self,
        sort: SortId,
        tok: TokenKindId,
    ) -> &[(TokenKindId, ProductionId)] {
        let Some(entries) = self.term_prods_by_lhs.get(sort.index()) else {
            return &[];
        };
        let start = entries.partition_point(|&(k, _)| k < tok);
        let mut end = start;
        while end < entries.len() && entries[end].0 == tok {
            end += 1;
        }
        &entries[start..end]
    }

    /// Returns `true` if `sort` can derive the empty token sequence.
    #[inline]
    #[must_use]
    pub fn is_nullable(&self, sort: SortId) -> bool {
        self.nullable_sorts.get(sort.index()).copied().unwrap_or(false)
    }

    /// Returns `true` if `child` is strictly lower priority than `parent`.
    #[inline]
    #[must_use]
    pub fn is_priority_forbidden(&self, parent: ProductionId, child: ProductionId) -> bool {
        self.packed_filter.is_priority_forbidden(parent, child)
    }

    /// Returns `true` if `child` is forbidden in the right-exposed child of `parent`.
    #[inline]
    #[must_use]
    pub fn is_left_assoc_forbidden(&self, parent: ProductionId, child: ProductionId) -> bool {
        self.packed_filter.is_left_assoc_forbidden(parent, child)
    }

    /// Returns `true` if `child` is forbidden in the left-exposed child of `parent`.
    #[inline]
    #[must_use]
    pub fn is_right_assoc_forbidden(&self, parent: ProductionId, child: ProductionId) -> bool {
        self.packed_filter.is_right_assoc_forbidden(parent, child)
    }

    /// Returns `true` if `prod` is left-associative.
    #[inline]
    #[must_use]
    pub fn is_left_assoc(&self, prod: ProductionId) -> bool {
        self.productions[prod.index()].flags.is_left()
            || (self.packed_filter.is_left_assoc_forbidden(prod, prod)
                && !self.packed_filter.is_right_assoc_forbidden(prod, prod))
    }

    /// Returns `true` if `prod` is right-associative.
    #[inline]
    #[must_use]
    pub fn is_right_assoc(&self, prod: ProductionId) -> bool {
        self.productions[prod.index()].flags.is_right()
            || (self.packed_filter.is_right_assoc_forbidden(prod, prod)
                && !self.packed_filter.is_left_assoc_forbidden(prod, prod))
    }

    /// Returns `true` if `prod` is non-associative.
    #[inline]
    #[must_use]
    pub fn is_non_assoc(&self, prod: ProductionId) -> bool {
        self.productions[prod.index()].flags.is_non_assoc()
            || (self.packed_filter.is_left_assoc_forbidden(prod, prod)
                && self.packed_filter.is_right_assoc_forbidden(prod, prod))
    }
}

fn collect_visible_modules<'a>(
    modules: &'a [OuterModule],
    main_module: &str,
) -> Result<Vec<&'a OuterModule>, FrontendError> {
    let mut by_name: FxHashMap<&str, &'a OuterModule> = FxHashMap::default();
    for module in modules {
        by_name.insert(module.name.as_str(), module);
    }
    let Some(&root) = by_name.get(main_module) else {
        return Err(FrontendError::Lowering(format!(
            "main module `{main_module}` not found"
        )));
    };

    let mut visited: FxHashSet<&str> = FxHashSet::default();
    let mut queue: VecDeque<(&'a OuterModule, bool)> = VecDeque::new();
    let mut ordered: Vec<&'a OuterModule> = Vec::new();

    visited.insert(root.name.as_str());
    queue.push_back((root, true));

    while let Some((module, is_root)) = queue.pop_front() {
        ordered.push(module);
        for imp in &module.imports {
            if !is_root && !imp.public {
                continue;
            }
            if visited.contains(imp.module.as_str()) {
                continue;
            }
            let Some(&target) = by_name.get(imp.module.as_str()) else {
                return Err(FrontendError::Lowering(format!(
                    "imported module `{}` not found (imported by `{}`)",
                    imp.module, module.name
                )));
            };
            visited.insert(target.name.as_str());
            queue.push_back((target, false));
        }
    }

    Ok(ordered)
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct TokenKey {
    pattern: TokenPattern,
    precedence: i32,
    is_token_sort: bool,
}

struct UserListSpec<'a> {
    lhs: SortId,
    elem_sort_name: &'a str,
    separator: &'a str,
    non_empty: bool,
    explicit_label: Option<String>,
    base_flags: ProductionFlags,
    attributes: &'a [OuterAttribute],
    span: Span,
}

struct GrammarBuilder {
    sort_dag: SortDag,
    synonyms: FxHashMap<String, String>,
    lexicals: FxHashMap<String, String>,
    tokens: Vec<TokenDef>,
    token_ids: FxHashMap<TokenKey, TokenKindId>,
    custom_layout: Vec<String>,
    productions: Vec<Production>,
    productions_by_lhs: Vec<SmallVec<[ProductionId; 4]>>,
    productions_by_label: FxHashMap<String, SmallVec<[ProductionId; 2]>>,
    user_lists: Vec<UserListMeta>,
    inline_priorities: Vec<(ProductionId, ProductionId)>,
    inline_assoc: Vec<(Associativity, Vec<ProductionId>)>,
    module_names: Vec<String>,
    production_modules: Vec<SmallVec<[u32; 2]>>,
    current_module: u32,
}

impl GrammarBuilder {
    fn record_origin(&mut self, id: ProductionId) {
        while self.production_modules.len() <= id.index() {
            self.production_modules.push(SmallVec::new());
        }
        let origins = &mut self.production_modules[id.index()];
        if !origins.contains(&self.current_module) {
            origins.push(self.current_module);
        }
    }

    fn new(modules: &[&OuterModule]) -> Self {
        let mut synonyms = FxHashMap::default();
        let mut lexicals = FxHashMap::default();
        for module in modules {
            for sentence in &module.sentences {
                match sentence {
                    OuterSentence::Syntax(SyntaxDecl {
                        sort,
                        body: SyntaxBody::Synonym { target, .. },
                        ..
                    }) => {
                        synonyms.insert(sort.canonical_name(), target.canonical_name());
                    }
                    OuterSentence::Lexical(lex) => {
                        lexicals.insert(lex.name.clone(), lex.regex.clone());
                    }
                    _ => {}
                }
            }
        }
        Self {
            sort_dag: SortDag::new(),
            synonyms,
            lexicals,
            tokens: Vec::new(),
            token_ids: FxHashMap::default(),
            custom_layout: Vec::new(),
            productions: Vec::new(),
            productions_by_lhs: Vec::new(),
            productions_by_label: FxHashMap::default(),
            user_lists: Vec::new(),
            inline_priorities: Vec::new(),
            inline_assoc: Vec::new(),
            module_names: modules.iter().map(|m| m.name.clone()).collect(),
            production_modules: Vec::new(),
            current_module: 0,
        }
    }

    fn resolve_sort(&mut self, raw_name: &str) -> SortId {
        let mut current = raw_name;
        let mut hops = 0_usize;
        while let Some(next) = self.synonyms.get(current) {
            current = next.as_str();
            hops += 1;
            if hops > self.synonyms.len() {
                break;
            }
        }
        let id = self.sort_dag.intern(current);
        while self.productions_by_lhs.len() <= id.index() {
            self.productions_by_lhs.push(SmallVec::new());
        }
        id
    }

    fn intern_token(
        &mut self,
        pattern: TokenPattern,
        precedence: i32,
        is_token_sort: bool,
    ) -> TokenKindId {
        let key = TokenKey {
            pattern: pattern.clone(),
            precedence,
            is_token_sort,
        };
        if let Some(&id) = self.token_ids.get(&key) {
            return id;
        }
        let id = TokenKindId(
            u32::try_from(self.tokens.len()).expect("token count fits in u32"),
        );
        self.tokens.push(TokenDef {
            id,
            pattern,
            precedence,
            is_token_sort,
        });
        self.token_ids.insert(key, id);
        id
    }

    fn add_production(
        &mut self,
        lhs: SortId,
        items: SmallVec<[GrammarItem; 4]>,
        label: Option<String>,
        flags: ProductionFlags,
        attributes: Vec<OuterAttribute>,
        span: Span,
    ) -> ProductionId {
        if !flags.is_only_label()
            && let Some(&existing_id) = self.productions_by_lhs[lhs.index()].iter().find(|&&pid| {
                let existing = &self.productions[pid.index()];
                existing.lhs == lhs && existing.items == items && existing.label == label
            })
        {
            for attr in &attributes {
                if attr.key == "group"
                    && let Some(val) = &attr.value
                {
                    for raw_tag in val.split(',') {
                        let tag = raw_tag.trim();
                        if !tag.is_empty() {
                            let entry =
                                self.productions_by_label.entry(tag.to_owned()).or_default();
                            if !entry.contains(&existing_id) {
                                entry.push(existing_id);
                            }
                        }
                    }
                }
            }
            let existing = &mut self.productions[existing_id.index()];
            existing.flags.0 |= flags.0;
            for attr in attributes {
                if !existing
                    .attributes
                    .iter()
                    .any(|a| a.key == attr.key && a.value == attr.value)
                {
                    existing.attributes.push(attr);
                }
            }
            self.record_origin(existing_id);
            return existing_id;
        }
        let id = ProductionId(
            u32::try_from(self.productions.len()).expect("production count fits in u32"),
        );
        let arity = u16::try_from(
            items
                .iter()
                .filter(|item| matches!(item, GrammarItem::NonTerminal(_)))
                .count(),
        )
        .expect("production arity fits in u16");

        if let Some(ref lbl) = label {
            self.productions_by_label
                .entry(lbl.clone())
                .or_default()
                .push(id);
        }
        for attr in &attributes {
            if attr.key == "group"
                && let Some(val) = &attr.value
            {
                for raw_tag in val.split(',') {
                    let tag = raw_tag.trim();
                    if !tag.is_empty() {
                        let entry = self.productions_by_label.entry(tag.to_owned()).or_default();
                        if !entry.contains(&id) {
                            entry.push(id);
                        }
                    }
                }
            }
        }
        if !flags.is_only_label() {
            self.productions_by_lhs[lhs.index()].push(id);
        }

        self.productions.push(Production {
            id,
            lhs,
            items,
            label,
            arity,
            flags,
            attributes,
            span,
        });
        self.record_origin(id);
        id
    }

    fn build(&mut self, modules: &[&OuterModule]) -> Result<Grammar, FrontendError> {
        for (module_idx, module) in modules.iter().enumerate() {
            self.current_module = u32::try_from(module_idx).expect("module count fits in u32");
            for sentence in &module.sentences {
                if let OuterSentence::Syntax(decl) = sentence {
                    self.compile_syntax_decl(&module.name, decl)?;
                }
            }
        }

        self.sort_dag.compute_closure()?;

        let mut filter = PackedFilter::new(self.productions.len());
        for &(hi, lo) in &self.inline_priorities {
            filter.forbid_priority(hi, lo);
        }
        for (assoc, group) in &self.inline_assoc {
            apply_associativity_group(&mut filter, *assoc, group);
        }

        for prod in &self.productions {
            if prod.flags.is_left() {
                filter.forbid_left_assoc(prod.id, prod.id);
            }
            if prod.flags.is_right() {
                filter.forbid_right_assoc(prod.id, prod.id);
            }
            if prod.flags.is_non_assoc() {
                filter.forbid_left_assoc(prod.id, prod.id);
                filter.forbid_right_assoc(prod.id, prod.id);
            }
        }

        for module in modules {
            for sentence in &module.sentences {
                match sentence {
                    OuterSentence::Priority(decl) => {
                        self.apply_priority_decl(&mut filter, &decl.groups);
                    }
                    OuterSentence::Associativity(decl) => {
                        self.apply_assoc_decl(&mut filter, decl.associativity, &decl.tags);
                    }
                    _ => {}
                }
            }
        }

        filter.close_priorities();
        let nullable_sorts = compute_nullability(self.sort_dag.len(), &self.productions);
        let (non_term_prods_by_lhs, term_prods_by_lhs) =
            build_lookahead_tables(&self.productions, &self.productions_by_lhs);

        Ok(Grammar {
            sort_dag: std::mem::take(&mut self.sort_dag),
            tokens: std::mem::take(&mut self.tokens),
            custom_layout: std::mem::take(&mut self.custom_layout),
            productions: std::mem::take(&mut self.productions),
            productions_by_lhs: std::mem::take(&mut self.productions_by_lhs),
            non_term_prods_by_lhs,
            term_prods_by_lhs,
            productions_by_label: std::mem::take(&mut self.productions_by_label),
            nullable_sorts,
            user_lists: std::mem::take(&mut self.user_lists),
            packed_filter: filter,
            module_names: std::mem::take(&mut self.module_names),
            production_modules: std::mem::take(&mut self.production_modules),
        })
    }

    fn compile_syntax_decl(
        &mut self,
        module_name: &str,
        decl: &SyntaxDecl,
    ) -> Result<(), FrontendError> {
        if !decl.params.is_empty() {
            return Ok(());
        }
        let lhs_name = decl.sort.canonical_name();
        if lhs_name == "#Layout" {
            if let SyntaxBody::Productions(blocks) = &decl.body {
                for block in blocks {
                    for prod in &block.productions {
                        if let [SyntaxItem::Regex(pattern)] = prod.items.as_slice() {
                            self.custom_layout.push(self.expand_lexicals(pattern));
                        } else {
                            return Err(FrontendError::Lowering(
                                "#Layout production must contain a single regex item".to_owned(),
                            ));
                        }
                    }
                }
            }
            return Ok(());
        }

        let lhs = self.resolve_sort(&lhs_name);
        let lhs_base_sort = decl.sort.name.as_str();
        if let SyntaxBody::Productions(blocks) = &decl.body {
            self.compile_priority_blocks(module_name, lhs, lhs_base_sort, blocks);
        }
        Ok(())
    }

    fn compile_priority_blocks(
        &mut self,
        module_name: &str,
        lhs: SortId,
        lhs_base_sort: &str,
        blocks: &[PriorityBlock],
    ) {
        let mut block_prod_ids: Vec<Vec<ProductionId>> = Vec::with_capacity(blocks.len());
        for block in blocks {
            let mut ids = Vec::with_capacity(block.productions.len());
            for prod in &block.productions {
                let compiled =
                    self.compile_production(module_name, lhs, lhs_base_sort, prod, block.associativity);
                ids.extend(compiled);
            }
            if block.associativity != Associativity::Unspecified && !ids.is_empty() {
                self.inline_assoc.push((block.associativity, ids.clone()));
            }
            block_prod_ids.push(ids);
        }

        for hi_idx in 0..block_prod_ids.len() {
            for lo_idx in (hi_idx + 1)..block_prod_ids.len() {
                for &hi in &block_prod_ids[hi_idx] {
                    for &lo in &block_prod_ids[lo_idx] {
                        self.inline_priorities.push((hi, lo));
                    }
                }
            }
        }
    }

    fn compile_production(
        &mut self,
        module_name: &str,
        lhs: SortId,
        lhs_base_sort: &str,
        prod: &SyntaxProduction,
        block_assoc: Associativity,
    ) -> SmallVec<[ProductionId; 2]> {
        let mut flags = parse_production_flags(&prod.attributes, block_assoc);
        let explicit_label = extract_label(&prod.attributes);
        let prec = extract_precedence(&prod.attributes);

        // User-defined list desugaring (`List{Elem, sep}` / `NeList{Elem, sep}`).
        if let [
            SyntaxItem::UserList {
                sort,
                separator,
                non_empty,
            },
        ] = prod.items.as_slice()
        {
            let spec = UserListSpec {
                lhs,
                elem_sort_name: &sort.canonical_name(),
                separator,
                non_empty: *non_empty,
                explicit_label,
                base_flags: flags,
                attributes: &prod.attributes,
                span: prod.span,
            };
            return self.compile_user_list(&spec);
        }

        let mut items: SmallVec<[GrammarItem; 4]> = SmallVec::with_capacity(prod.items.len());
        for item in &prod.items {
            match item {
                SyntaxItem::Terminal(lit) => {
                    let tok = self.intern_token(
                        TokenPattern::Literal(lit.clone()),
                        prec,
                        flags.is_token(),
                    );
                    items.push(GrammarItem::Terminal(tok));
                }
                SyntaxItem::Regex(rx) => {
                    let expanded = self.expand_lexicals(rx);
                    let tok = self.intern_token(TokenPattern::Regex(expanded), prec, true);
                    items.push(GrammarItem::Terminal(tok));
                }
                SyntaxItem::NonTerminal { sort, .. } => {
                    let sort_id = self.resolve_sort(&sort.canonical_name());
                    items.push(GrammarItem::NonTerminal(sort_id));
                }
                SyntaxItem::UserList {
                    sort,
                    separator,
                    non_empty,
                } => {
                    let helper_name = format!(
                        "$InlineList_{}_{}_{}",
                        sort.canonical_name(),
                        separator,
                        if *non_empty { "ne" } else { "any" }
                    );
                    let helper_sort = self.resolve_sort(&helper_name);
                    if self.productions_by_lhs[helper_sort.index()].is_empty() {
                        let elem_name = sort.canonical_name();
                        let spec = UserListSpec {
                            lhs: helper_sort,
                            elem_sort_name: &elem_name,
                            separator,
                            non_empty: *non_empty,
                            explicit_label: None,
                            base_flags: ProductionFlags::empty(),
                            attributes: &[],
                            span: prod.span,
                        };
                        let _ = self.compile_user_list(&spec);
                    }
                    items.push(GrammarItem::NonTerminal(helper_sort));
                }
            }
        }

        // Single-nonterminal production without explicit constructor label is a subsort injection.
        let label = if let [GrammarItem::NonTerminal(sub)] = items.as_slice()
            && explicit_label.is_none()
            && !flags.is_only_label()
            && !flags.is_bracket()
        {
            flags.set(ProductionFlags::SUBSORT_INJECTION);
            self.sort_dag.add_subsort(*sub, lhs);
            None
        } else {
            explicit_label
                .or_else(|| derive_default_label(module_name, lhs_base_sort, &prod.items))
        };

        let id = self.add_production(lhs, items, label, flags, prod.attributes.clone(), prod.span);
        SmallVec::from_elem(id, 1)
    }

    fn compile_user_list(&mut self, spec: &UserListSpec<'_>) -> SmallVec<[ProductionId; 2]> {
        let elem_sort = self.resolve_sort(spec.elem_sort_name);
        let ne_sort = if spec.non_empty {
            spec.lhs
        } else {
            let helper = format!("$NeList_{}", self.sort_dag.name(spec.lhs));
            self.resolve_sort(&helper)
        };

        let cons_label = spec
            .explicit_label
            .clone()
            .unwrap_or_else(|| format!("_{}_", spec.separator));
        let nil_label = format!(".List{{\"{cons_label}\"}}");

        let mut cons_flags = spec.base_flags;
        cons_flags.set(ProductionFlags::USER_LIST_CONS);

        // Single-element base case for non-empty list (lowers to `cons(elem, nil)`).
        let mut base_flags_single = ProductionFlags::empty();
        base_flags_single.set(ProductionFlags::USER_LIST_SINGLE);
        let single_id = self.add_production(
            ne_sort,
            SmallVec::from_elem(GrammarItem::NonTerminal(elem_sort), 1),
            Some(cons_label.clone()),
            base_flags_single,
            Vec::new(),
            spec.span,
        );

        // Recursive cons case: Elem [sep] NeList.
        let mut cons_items: SmallVec<[GrammarItem; 4]> = SmallVec::new();
        cons_items.push(GrammarItem::NonTerminal(elem_sort));
        if !spec.separator.is_empty() {
            let sep_tok =
                self.intern_token(TokenPattern::Literal(spec.separator.to_owned()), 0, false);
            cons_items.push(GrammarItem::Terminal(sep_tok));
        }
        cons_items.push(GrammarItem::NonTerminal(ne_sort));
        let cons_id = self.add_production(
            ne_sort,
            cons_items,
            Some(cons_label.clone()),
            cons_flags,
            spec.attributes.to_vec(),
            spec.span,
        );

        self.user_lists.push(UserListMeta {
            list_sort: spec.lhs,
            elem_sort,
            ne_sort,
            separator: spec.separator.to_owned(),
            non_empty: spec.non_empty,
            cons_label: cons_label.clone(),
            nil_label: nil_label.clone(),
            cons_prod: cons_id,
        });

        if spec.non_empty {
            return SmallVec::from_slice(&[single_id, cons_id]);
        }

        // Nullable List: `lhs ::= ε | $NeList_lhs`.
        let mut nil_flags = ProductionFlags::empty();
        nil_flags.set(ProductionFlags::USER_LIST_NIL);
        let nil_id = self.add_production(
            spec.lhs,
            SmallVec::new(),
            Some(nil_label),
            nil_flags,
            Vec::new(),
            spec.span,
        );

        let mut lift_flags = ProductionFlags::empty();
        lift_flags.set(ProductionFlags::SUBSORT_INJECTION);
        let lift_id = self.add_production(
            spec.lhs,
            SmallVec::from_elem(GrammarItem::NonTerminal(ne_sort), 1),
            None,
            lift_flags,
            Vec::new(),
            spec.span,
        );
        self.sort_dag.add_subsort(ne_sort, spec.lhs);

        SmallVec::from_slice(&[nil_id, lift_id])
    }

    fn apply_priority_decl(&self, filter: &mut PackedFilter, groups: &[Vec<String>]) {
        for hi_idx in 0..groups.len() {
            for lo_idx in (hi_idx + 1)..groups.len() {
                for hi_tag in &groups[hi_idx] {
                    let Some(hi_prods) = self.productions_by_label.get(hi_tag) else {
                        continue;
                    };
                    for lo_tag in &groups[lo_idx] {
                        let Some(lo_prods) = self.productions_by_label.get(lo_tag) else {
                            continue;
                        };
                        for &hi in hi_prods {
                            for &lo in lo_prods {
                                filter.forbid_priority(hi, lo);
                            }
                        }
                    }
                }
            }
        }
    }

    fn apply_assoc_decl(
        &self,
        filter: &mut PackedFilter,
        assoc: Associativity,
        tags: &[String],
    ) {
        let mut group = Vec::new();
        for tag in tags {
            if let Some(prods) = self.productions_by_label.get(tag) {
                group.extend_from_slice(prods);
            }
        }
        apply_associativity_group(filter, assoc, &group);
    }

    fn expand_lexicals(&self, pattern: &str) -> String {
        if self.lexicals.is_empty() || !pattern.contains('{') {
            return pattern.to_owned();
        }
        let mut current = pattern.to_owned();
        for _ in 0..8 {
            let mut changed = false;
            for (name, body) in &self.lexicals {
                let needle = format!("{{{name}}}");
                if current.contains(&needle) {
                    current = current.replace(&needle, &format!("(?:{body})"));
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        current
    }
}

type LookaheadTables = (
    Vec<SmallVec<[ProductionId; 4]>>,
    Vec<Vec<(TokenKindId, ProductionId)>>,
);

fn build_lookahead_tables(
    productions: &[Production],
    productions_by_lhs: &[SmallVec<[ProductionId; 4]>],
) -> LookaheadTables {
    let sort_count = productions_by_lhs.len();
    let mut non_term = Vec::with_capacity(sort_count);
    let mut term = Vec::with_capacity(sort_count);

    for lhs_prods in productions_by_lhs {
        let mut nt_list: SmallVec<[ProductionId; 4]> = SmallVec::new();
        let mut t_list: Vec<(TokenKindId, ProductionId)> = Vec::new();
        for &prod_id in lhs_prods {
            match productions[prod_id.index()].items.first() {
                Some(&GrammarItem::Terminal(tok)) => t_list.push((tok, prod_id)),
                _ => nt_list.push(prod_id),
            }
        }
        t_list.sort_unstable_by_key(|&(tok, prod_id)| (tok, prod_id));
        non_term.push(nt_list);
        term.push(t_list);
    }

    (non_term, term)
}

fn apply_associativity_group(
    filter: &mut PackedFilter,
    assoc: Associativity,
    group: &[ProductionId],
) {
    for &parent in group {
        for &child in group {
            match assoc {
                Associativity::Left => filter.forbid_left_assoc(parent, child),
                Associativity::Right => filter.forbid_right_assoc(parent, child),
                Associativity::NonAssoc => {
                    filter.forbid_left_assoc(parent, child);
                    filter.forbid_right_assoc(parent, child);
                }
                Associativity::Unspecified => {}
            }
        }
    }
}

fn parse_production_flags(
    attributes: &[OuterAttribute],
    block_assoc: Associativity,
) -> ProductionFlags {
    let mut flags = ProductionFlags::empty();
    match block_assoc {
        Associativity::Left => flags.set(ProductionFlags::LEFT),
        Associativity::Right => flags.set(ProductionFlags::RIGHT),
        Associativity::NonAssoc => flags.set(ProductionFlags::NON_ASSOC),
        Associativity::Unspecified => {}
    }
    for attr in attributes {
        match attr.key.as_str() {
            "bracket" => flags.set(ProductionFlags::BRACKET),
            "prefer" => flags.set(ProductionFlags::PREFER),
            "avoid" => flags.set(ProductionFlags::AVOID),
            "token" => flags.set(ProductionFlags::TOKEN),
            "onlyLabel" => flags.set(ProductionFlags::ONLY_LABEL),
            "function" => flags.set(ProductionFlags::FUNCTION),
            "total" => flags.set(ProductionFlags::TOTAL),
            "left" => flags.set(ProductionFlags::LEFT),
            "right" => flags.set(ProductionFlags::RIGHT),
            "non-assoc" => flags.set(ProductionFlags::NON_ASSOC),
            _ => {}
        }
    }
    flags
}

fn extract_label(attributes: &[OuterAttribute]) -> Option<String> {
    for attr in attributes {
        if matches!(attr.key.as_str(), "klabel" | "symbol")
            && let Some(val) = &attr.value
        {
            return Some(val.clone());
        }
    }
    None
}

fn extract_precedence(attributes: &[OuterAttribute]) -> i32 {
    for attr in attributes {
        if attr.key == "prec"
            && let Some(val) = &attr.value
            && let Ok(parsed) = val.trim().parse::<i32>()
        {
            return parsed;
        }
    }
    0
}

fn derive_default_label(
    module_name: &str,
    lhs_base_sort: &str,
    items: &[SyntaxItem],
) -> Option<String> {
    let mut out = String::new();
    let mut has_terminal = false;
    let mut arg_sorts: Vec<&str> = Vec::new();
    for item in items {
        match item {
            SyntaxItem::Terminal(lit) => {
                out.push_str(lit);
                has_terminal = true;
            }
            SyntaxItem::NonTerminal { sort, .. } => {
                out.push('_');
                arg_sorts.push(sort.name.as_str());
            }
            SyntaxItem::Regex(_) | SyntaxItem::UserList { .. } => return None,
        }
    }
    if !has_terminal && items.len() < 2 {
        return None;
    }
    out.push('_');
    out.push_str(module_name);
    out.push('_');
    out.push_str(lhs_base_sort);
    for arg in arg_sorts {
        out.push('_');
        out.push_str(arg);
    }
    Some(out)
}

fn compute_nullability(sort_count: usize, productions: &[Production]) -> Vec<bool> {
    compute_nullability_where(sort_count, productions, &|_| true)
}

fn compute_nullability_where(
    sort_count: usize,
    productions: &[Production],
    keep: &dyn Fn(ProductionId) -> bool,
) -> Vec<bool> {
    let mut nullable = vec![false; sort_count];
    loop {
        let mut changed = false;
        for prod in productions {
            if prod.flags.is_only_label() || nullable[prod.lhs.index()] || !keep(prod.id) {
                continue;
            }
            let all_nullable = prod.items.iter().all(|item| match item {
                GrammarItem::Terminal(_) => false,
                GrammarItem::NonTerminal(sort) => nullable[sort.index()],
            });
            if all_nullable {
                nullable[prod.lhs.index()] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    nullable
}

#[cfg(test)]
mod tests {
    use super::Grammar;
    use crate::outer::parse_outer_file;

    #[test]
    fn indexes_productions_by_label_and_precomputes_packed_filter() {
        let src = r#"
            module ARITH
              syntax IntLit ::= r"[0-9]+" [token]
              syntax Exp ::= IntLit
                           | "(" Exp ")"            [bracket]
                           > right: Exp "^" Exp     [klabel(pow)]
                           > left: Exp "*" Exp      [klabel(mul)]
                           > left: Exp "+" Exp      [klabel(add)]
                           | Exp "-" Exp            [klabel(sub), left]
                           > non-assoc: Exp "==" Exp [klabel(eq)]
              syntax priorities mul > sub
            endmodule
        "#;

        let file = parse_outer_file(src).expect("outer syntax parses");
        let grammar =
            Grammar::from_outer_modules(&file.modules, "ARITH").expect("grammar compiles");

        let pow = grammar.productions_for_label("pow")[0];
        let mul = grammar.productions_for_label("mul")[0];
        let add = grammar.productions_for_label("add")[0];
        let sub = grammar.productions_for_label("sub")[0];
        let eq = grammar.productions_for_label("eq")[0];

        assert_eq!(grammar.productions_for_label("mul").len(), 1);
        assert!(grammar.productions_for_label("missing").is_empty());

        // Transitive priorities: pow > mul > add > eq
        assert!(grammar.is_priority_forbidden(pow, mul));
        assert!(grammar.is_priority_forbidden(pow, add));
        assert!(grammar.is_priority_forbidden(pow, eq));
        assert!(grammar.is_priority_forbidden(mul, add));
        assert!(grammar.is_priority_forbidden(mul, sub));
        assert!(!grammar.is_priority_forbidden(add, mul));

        // Associativity checks.
        assert!(grammar.is_right_assoc(pow));
        assert!(grammar.is_right_assoc_forbidden(pow, pow));
        assert!(!grammar.is_left_assoc_forbidden(pow, pow));

        assert!(grammar.is_left_assoc(mul));
        assert!(grammar.is_left_assoc_forbidden(mul, mul));
        assert!(!grammar.is_right_assoc_forbidden(mul, mul));

        assert!(grammar.is_non_assoc(eq));
        assert!(grammar.is_left_assoc_forbidden(eq, eq));
        assert!(grammar.is_right_assoc_forbidden(eq, eq));

        // Subsort closure: IntLit < Exp.
        let int_lit = grammar.sort_dag.get("IntLit").expect("IntLit exists");
        let exp = grammar.sort_dag.get("Exp").expect("Exp exists");
        assert!(grammar.sort_dag.is_subsort(int_lit, exp));
    }

    #[test]
    fn enforces_public_private_module_imports() {
        let src = r#"
            module SECRET
              syntax Secret ::= "secret" [klabel(secret)]
            endmodule
            module MID
              imports private SECRET
              syntax Mid ::= "mid" [klabel(mid)]
            endmodule
            module MAIN
              imports MID
              syntax Main ::= Mid
            endmodule
        "#;
        let file = parse_outer_file(src).expect("parses");
        let grammar =
            Grammar::from_outer_modules(&file.modules, "MAIN").expect("grammar compiles");
        assert!(!grammar.productions_for_label("mid").is_empty());
        assert!(grammar.productions_for_label("secret").is_empty());
    }

    #[test]
    fn deduplicated_production_merges_flags_of_every_declaration() {
        let src = r#"
            module DUP
              syntax Exp ::= "x" [klabel(x)]
              syntax Exp ::= Exp "+" Exp [klabel(plus)]
              syntax Exp ::= Exp "+" Exp [klabel(plus), left, prefer]
            endmodule
        "#;
        let file = parse_outer_file(src).expect("parses");
        let grammar = Grammar::from_outer_modules(&file.modules, "DUP").expect("grammar compiles");
        let plus_ids = grammar.productions_for_label("plus");
        assert_eq!(plus_ids.len(), 1, "identical productions must deduplicate");
        let plus = plus_ids[0];
        let flags = grammar.productions[plus.index()].flags;
        assert!(flags.is_left(), "`left` from the duplicate declaration must survive dedup");
        assert!(flags.is_prefer(), "`prefer` from the duplicate declaration must survive dedup");
        assert!(grammar.is_left_assoc(plus));
        assert!(grammar.is_left_assoc_forbidden(plus, plus));
        assert!(grammar.packed_filter.restriction_pairs().contains(&(plus, plus, 2)));
    }

    #[test]
    fn restricted_view_hides_productions_of_invisible_modules_and_keeps_ids() {
        let src = r#"
            module A
              syntax Exp ::= "a" [klabel(a)]
            endmodule
            module B
              syntax Exp ::= "b" [klabel(b)]
              syntax Exp ::= "a" [klabel(a)]
            endmodule
            module C
              syntax Opt ::= List{Exp, ","} [klabel(opts)]
            endmodule
        "#;
        let file = parse_outer_file(src).expect("parses");
        let grammar = Grammar::from_flat_modules(&file.modules).expect("grammar compiles");
        let exp = grammar.sort_dag.get("Exp").expect("Exp exists");
        let opt = grammar.sort_dag.get("Opt").expect("Opt exists");
        let a = grammar.productions_for_label("a")[0];
        let b = grammar.productions_for_label("b")[0];
        assert!(grammar.is_nullable(opt));

        let only_a: rustc_hash::FxHashSet<&str> = ["A"].into_iter().collect();
        assert!(!grammar.all_productions_visible_in(&only_a));
        let view = grammar.restricted_to_modules(&only_a);
        assert_eq!(view.productions_for_lhs(exp), &[a]);
        assert!(!view.is_nullable(opt));
        assert_eq!(view.productions_for_label("b"), &[b]);

        let only_b: rustc_hash::FxHashSet<&str> = ["B"].into_iter().collect();
        let view_b = grammar.restricted_to_modules(&only_b);
        assert_eq!(view_b.productions_for_lhs(exp), &[a, b]);

        let all: rustc_hash::FxHashSet<&str> = ["A", "B", "C"].into_iter().collect();
        assert!(grammar.all_productions_visible_in(&all));
    }
}
