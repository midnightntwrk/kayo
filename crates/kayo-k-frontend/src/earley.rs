//! Token-indexed arena Earley parser, Scott SPPF parse forest, and priority/associativity
//! disambiguation backed by precomputed grammar bit-tables.

use std::ops::ControlFlow;

use kayo_kore::Span;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;

use crate::FrontendError;
use crate::grammar::{Grammar, GrammarItem, ProductionId, TokenKindId};
use crate::lexer::{LexToken, Lexer, LexerCache};
use crate::sort_dag::SortId;
use crate::span::{NoSpan, SpanTracker};

/// Dense identifier for a node inside a [`ParseForest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ParseNodeId(pub u32);

impl ParseNodeId {
    /// Returns this forest node identifier as a `usize` slice index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Dense identifier for a node inside a disambiguated [`ParseTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct TreeNodeId(pub u32);

impl TreeNodeId {
    /// Returns this tree node identifier as a `usize` slice index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// One Earley dotted item stored inside a chart column arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EarleyItem {
    /// Production being recognized.
    pub prod: ProductionId,
    /// Dot position within `prod.items` (`0..=len`).
    pub dot: u16,
    /// Starting token column index.
    pub origin: u32,
    /// SPPF node attached to the prefix `0..dot` (when `dot > 0` and `dot < len`).
    pub sppf: Option<ParseNodeId>,
}

/// Packed derivation attached to a completed SPPF symbol node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedDerivation {
    /// Completed production.
    pub prod: ProductionId,
    /// Optional prefix SPPF node (`dot - 1`), `None` for arity 0 or 1.
    pub left: Option<ParseNodeId>,
    /// Final matched item SPPF node, `None` for empty productions.
    pub right: Option<ParseNodeId>,
}

/// Packed binary split attached to an intermediate SPPF prefix node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedPair {
    /// Prefix node covering `0..dot-1`.
    pub left: ParseNodeId,
    /// Item node covering item `dot-1`.
    pub right: ParseNodeId,
}

/// Kind of node inside a [`ParseForest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParseNodeKind {
    /// Matched lexical token at `token_index`.
    Token {
        /// Matched token kind.
        token_kind: TokenKindId,
        /// Index into the input token slice.
        token_index: u32,
    },
    /// Completed nonterminal covering token range `[start_tok, end_tok)`.
    Symbol {
        /// Recognized sort.
        sort: SortId,
        /// Inclusive starting token index.
        start_tok: u32,
        /// Exclusive ending token index.
        end_tok: u32,
        /// Packed derivation alternatives.
        packed: SmallVec<[PackedDerivation; 1]>,
    },
    /// Intermediate SPPF prefix node for `(prod, dot)` over `[start_tok, end_tok)`.
    Intermediate {
        /// Production being matched.
        prod: ProductionId,
        /// Prefix length (`2 <= dot < prod.items.len()`).
        dot: u16,
        /// Inclusive starting token index.
        start_tok: u32,
        /// Exclusive ending token index.
        end_tok: u32,
        /// Packed binary prefix splits.
        packed: SmallVec<[PackedPair; 1]>,
    },
}

/// Arena-allocated SPPF node with generic zero-cost span tracking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseNode<S = NoSpan> {
    /// Structural node payload.
    pub kind: ParseNodeKind,
    /// Tracked byte span (`NoSpan` is zero-sized).
    pub span: S,
}

/// Compact Shared Packed Parse Forest (SPPF) built by the arena Earley recognizer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseForest<S = NoSpan> {
    /// Dense arena of SPPF nodes.
    pub nodes: Vec<ParseNode<S>>,
    /// Root symbol node covering `0..tokens.len()` for the start sort.
    pub root: ParseNodeId,
}

impl<S> ParseForest<S> {
    /// Returns the SPPF node for `id`.
    #[inline]
    #[must_use]
    pub fn node(&self, id: ParseNodeId) -> &ParseNode<S> {
        &self.nodes[id.index()]
    }
}

/// Kind of node inside a disambiguated [`ParseTree`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TreeNodeKind {
    /// Matched lexical token leaf.
    Token {
        /// Matched token kind.
        token_kind: TokenKindId,
        /// Index into the input token slice.
        token_index: u32,
    },
    /// Production application node with its ordered child nodes (terminals and nonterminals).
    Apply {
        /// Applied production.
        prod: ProductionId,
        /// Left-hand side sort.
        sort: SortId,
        /// Ordered child node IDs matching `prod.items`.
        children: SmallVec<[TreeNodeId; 4]>,
    },
}

/// Arena-allocated node of a disambiguated [`ParseTree`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TreeNode<S = NoSpan> {
    /// Node payload.
    pub kind: TreeNodeKind,
    /// Tracked byte span (`NoSpan` is zero-sized).
    pub span: S,
}

/// Flat arena-backed disambiguated parse tree supporting stack-safe iteration and zero-cost spans.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParseTree<S = NoSpan> {
    /// Dense arena of tree nodes.
    pub nodes: Vec<TreeNode<S>>,
    /// Root node identifier.
    pub root: TreeNodeId,
}

impl<S> ParseTree<S> {
    /// Returns the tree node for `id`.
    #[inline]
    #[must_use]
    pub fn node(&self, id: TreeNodeId) -> &TreeNode<S> {
        &self.nodes[id.index()]
    }

    /// Walks the parse tree iteratively in pre-order using a non-monomorphizing visitor.
    pub fn visit_pre_order(
        &self,
        visitor: &mut dyn FnMut(TreeNodeId, &TreeNode<S>) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let mut stack: Vec<TreeNodeId> = Vec::with_capacity(32);
        stack.push(self.root);
        while let Some(id) = stack.pop() {
            let node = &self.nodes[id.index()];
            visitor(id, node)?;
            if let TreeNodeKind::Apply { children, .. } = &node.kind {
                for &child in children.iter().rev() {
                    stack.push(child);
                }
            }
        }
        ControlFlow::Continue(())
    }
}

/// Recognizes `tokens` against `grammar` starting from `start_sort` and returns the full SPPF
/// [`ParseForest`].
///
/// # Errors
/// Returns [`FrontendError::Parse`] if `tokens` cannot be derived from `start_sort`.
pub fn parse_tokens_to_forest<S: SpanTracker>(
    grammar: &Grammar,
    tokens: &[LexToken],
    source: &str,
    start_sort: SortId,
) -> Result<ParseForest<S>, FrontendError> {
    let mut engine = EarleyEngine::<S>::new(grammar, tokens, source);
    engine.recognize(start_sort)
}

/// Parses and disambiguates `tokens` against `grammar` starting from `start_sort`.
///
/// # Errors
/// Returns [`FrontendError::Parse`] on syntax error, priority/associativity rejection, or
/// unresolved ambiguity.
pub fn parse_tokens<S: SpanTracker>(
    grammar: &Grammar,
    tokens: &[LexToken],
    source: &str,
    start_sort: SortId,
) -> Result<ParseTree<S>, FrontendError> {
    let forest = parse_tokens_to_forest::<S>(grammar, tokens, source, start_sort)?;
    disambiguate_forest(grammar, &forest, tokens, source, start_sort)
}

/// Lexes and parses `source` end-to-end against `grammar` and `lexer` starting from `start_sort`.
///
/// # Errors
/// Returns [`FrontendError::Parse`] on lexical error, syntax error, or unresolved ambiguity.
pub fn parse_str<S: SpanTracker>(
    grammar: &Grammar,
    lexer: &Lexer,
    cache: &mut LexerCache,
    source: &str,
    start_sort: SortId,
) -> Result<ParseTree<S>, FrontendError> {
    let tokens = lexer.tokenize(source, cache)?;
    parse_tokens::<S>(grammar, &tokens, source, start_sort)
}

/// Disambiguates a [`ParseForest`] using `grammar`'s precomputed `packed_filter` and
/// `prefer`/`avoid` attributes.
///
/// # Errors
/// Returns [`FrontendError::Parse`] if all readings are rejected by priority/associativity rules
/// or if more than one distinct reading survives.
pub fn disambiguate_forest<S: SpanTracker>(
    grammar: &Grammar,
    forest: &ParseForest<S>,
    tokens: &[LexToken],
    source: &str,
    start_sort: SortId,
) -> Result<ParseTree<S>, FrontendError> {
    let mut disamb = Disambiguator::<S>::new(grammar, forest, tokens, source);
    let (candidates, _) = disamb.resolve_node(forest.root, 1);
    let root_span = token_range_span(tokens, source, 0, tokens.len());

    match candidates.as_slice() {
        [] => Err(FrontendError::Parse(format!(
            "parse rejected by priority or associativity constraints for sort `{}` at bytes {}..{}",
            grammar.sort_dag.name(start_sort),
            root_span.start,
            root_span.end
        ))),
        [only] if only.readings <= 1 => Ok(ParseTree {
            nodes: disamb.tree_nodes,
            root: only.tree_id,
        }),
        many => Err(FrontendError::Parse(format!(
            "ambiguous parse for sort `{}`: {} readings survive at bytes {}..{}",
            grammar.sort_dag.name(start_sort),
            many.iter()
                .fold(0_u32, |acc, cand| acc.saturating_add(cand.readings)),
            root_span.start,
            root_span.end
        ))),
    }
}

struct Column {
    items: Vec<EarleyItem>,
    /// Frozen sorted list of `(expected_sort, item_index)` once this column finishes.
    waiting: Vec<(SortId, u32)>,
}

impl Column {
    const fn new() -> Self {
        Self {
            items: Vec::new(),
            waiting: Vec::new(),
        }
    }

    fn waiting_for(&self, sort: SortId) -> &[(SortId, u32)] {
        let start = self.waiting.partition_point(|(s, _)| *s < sort);
        let mut end = start;
        while end < self.waiting.len() && self.waiting[end].0 == sort {
            end += 1;
        }
        &self.waiting[start..end]
    }
}

/// Reusable flat open-addressed deduplication table for one chart column (zero per-column
/// `HashMap` allocations).
struct ItemDedupTable {
    slots: Vec<u32>,
    count: usize,
}

impl ItemDedupTable {
    const EMPTY: u32 = u32::MAX;

    fn new(initial_pow2: usize) -> Self {
        let cap = initial_pow2.next_power_of_two().max(64);
        Self {
            slots: vec![Self::EMPTY; cap],
            count: 0,
        }
    }

    fn clear(&mut self) {
        if self.count > 0 {
            self.slots.fill(Self::EMPTY);
            self.count = 0;
        }
    }

    #[inline]
    fn hash_key(prod: ProductionId, dot: u16, origin: u32) -> usize {
        let packed = (u64::from(prod.0) << 32) ^ (u64::from(origin) << 16) ^ u64::from(dot);
        let mixed = packed.wrapping_mul(0x9E37_79B9_7F4A_7C15_u64);
        usize::try_from(mixed >> 32).unwrap_or(0)
    }

    fn find(&self, items: &[EarleyItem], prod: ProductionId, dot: u16, origin: u32) -> Option<usize> {
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(prod, dot, origin) & mask;
        loop {
            let entry = self.slots[slot];
            if entry == Self::EMPTY {
                return None;
            }
            let idx = entry as usize;
            let item = items[idx];
            if item.prod == prod && item.dot == dot && item.origin == origin {
                return Some(idx);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, items: &[EarleyItem], item_idx: usize) {
        if (self.count + 1) * 2 >= self.slots.len() {
            self.grow(&items[..item_idx]);
        }
        let item = items[item_idx];
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(item.prod, item.dot, item.origin) & mask;
        loop {
            if self.slots[slot] == Self::EMPTY {
                self.slots[slot] =
                    u32::try_from(item_idx).expect("column item index fits in u32");
                self.count += 1;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow(&mut self, existing: &[EarleyItem]) {
        let new_cap = self.slots.len() * 2;
        self.slots = vec![Self::EMPTY; new_cap];
        let mask = new_cap - 1;
        for (idx, item) in existing.iter().enumerate() {
            let mut slot = Self::hash_key(item.prod, item.dot, item.origin) & mask;
            while self.slots[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = u32::try_from(idx).expect("item index fits in u32");
        }
    }
}

struct EarleyEngine<'a, S: SpanTracker> {
    grammar: &'a Grammar,
    tokens: &'a [LexToken],
    source: &'a str,
    columns: Vec<Column>,
    nodes: Vec<ParseNode<S>>,
    cur_dedup: ItemDedupTable,
    next_dedup: ItemDedupTable,
    /// Generation-stamped predicted sort check (`predicted_gen[sort] == col + 1`).
    predicted_gen: Vec<u32>,
    /// Active column waiting lists indexed by `SortId::index()`.
    cur_waiting: Vec<SmallVec<[u32; 4]>>,
    cur_waiting_touched: Vec<SortId>,
    /// Zero-width completed symbol nodes at the current column, indexed by `SortId::index()`.
    cur_zero_completed: Vec<Option<ParseNodeId>>,
    cur_zero_touched: Vec<SortId>,
    /// Completed symbols `(sort, origin) -> ParseNodeId` at the current column (cleared per col).
    cur_symbols: FxHashMap<(SortId, u32), ParseNodeId>,
    /// Pre-allocated token SPPF nodes for the current column's token kinds.
    cur_token_nodes: SmallVec<[(TokenKindId, ParseNodeId); 2]>,
    furthest_col: usize,
}

impl<'a, S: SpanTracker> EarleyEngine<'a, S> {
    fn new(grammar: &'a Grammar, tokens: &'a [LexToken], source: &'a str) -> Self {
        let col_count = tokens.len() + 1;
        let sort_count = grammar.sort_dag.len();
        let mut columns = Vec::with_capacity(col_count);
        for _ in 0..col_count {
            columns.push(Column::new());
        }
        Self {
            grammar,
            tokens,
            source,
            columns,
            nodes: Vec::with_capacity(tokens.len() * 4 + 16),
            cur_dedup: ItemDedupTable::new(128),
            next_dedup: ItemDedupTable::new(128),
            predicted_gen: vec![0; sort_count],
            cur_waiting: vec![SmallVec::new(); sort_count],
            cur_waiting_touched: Vec::new(),
            cur_zero_completed: vec![None; sort_count],
            cur_zero_touched: Vec::new(),
            cur_symbols: FxHashMap::default(),
            cur_token_nodes: SmallVec::new(),
            furthest_col: 0,
        }
    }

    fn recognize(&mut self, start_sort: SortId) -> Result<ParseForest<S>, FrontendError> {
        let grammar = self.grammar;
        self.predict_sort(0, start_sort);

        let n = self.tokens.len();
        for col in 0..=n {
            if !self.columns[col].items.is_empty() {
                self.furthest_col = col;
            }
            self.cur_symbols.clear();
            self.cur_token_nodes.clear();

            if col < n {
                let tok = &self.tokens[col];
                let tok_span = S::capture(tok.span);
                let tok_idx = u32::try_from(col).expect("token index fits in u32");
                for &kind in &tok.kinds {
                    let id = self.alloc_node(
                        ParseNodeKind::Token {
                            token_kind: kind,
                            token_index: tok_idx,
                        },
                        tok_span,
                    );
                    self.cur_token_nodes.push((kind, id));
                }
            }

            let mut cursor = 0_usize;
            while cursor < self.columns[col].items.len() {
                let item = self.columns[col].items[cursor];
                let prod = &grammar.productions[item.prod.index()];
                let dot = usize::from(item.dot);

                if dot < prod.items.len() {
                    match prod.items[dot] {
                        GrammarItem::NonTerminal(expected_sort) => {
                            self.register_waiting(expected_sort, cursor);
                            self.predict_sort(col, expected_sort);
                            if let Some(zero_node) = self.cur_zero_completed[expected_sort.index()]
                            {
                                self.advance_in_same_col(col, item, zero_node);
                            }
                        }
                        GrammarItem::Terminal(expected_kind) => {
                            if col < n
                                && let Some(&(_, tok_node)) = self
                                    .cur_token_nodes
                                    .iter()
                                    .find(|&&(k, _)| k == expected_kind)
                            {
                                self.advance_to_next_col(col + 1, item, tok_node);
                            }
                        }
                    }
                } else {
                    self.complete_item_at_end(col, item, prod.lhs, prod.items.len());
                }

                cursor += 1;
            }

            if col == n
                && let Some(&root) = self.cur_symbols.get(&(start_sort, 0))
            {
                return Ok(ParseForest {
                    nodes: std::mem::take(&mut self.nodes),
                    root,
                });
            }

            // Freeze current column's waiting list and swap dedup tables for `col + 1`.
            self.freeze_waiting(col);
            self.clear_zero_completed();
            self.cur_dedup.clear();
            std::mem::swap(&mut self.cur_dedup, &mut self.next_dedup);
        }

        Err(self.build_syntax_error(start_sort))
    }

    fn complete_item_at_end(
        &mut self,
        col: usize,
        item: EarleyItem,
        lhs: SortId,
        prod_len: usize,
    ) {
        if prod_len == 0 {
            self.complete_symbol(col, lhs, item.origin, item.prod, None, None);
        } else if prod_len == 1 {
            self.complete_symbol(col, lhs, item.origin, item.prod, None, item.sppf);
        } else if let Some(holder_id) = item.sppf {
            let pairs: SmallVec<[PackedPair; 2]> = match &self.nodes[holder_id.index()].kind {
                ParseNodeKind::Intermediate { packed, .. } => packed.iter().copied().collect(),
                _ => SmallVec::new(),
            };
            for pair in pairs {
                self.complete_symbol(
                    col,
                    lhs,
                    item.origin,
                    item.prod,
                    Some(pair.left),
                    Some(pair.right),
                );
            }
        }
    }

    fn alloc_node(&mut self, kind: ParseNodeKind, span: S) -> ParseNodeId {
        let id = ParseNodeId(u32::try_from(self.nodes.len()).expect("SPPF node count fits in u32"));
        self.nodes.push(ParseNode { kind, span });
        id
    }

    fn register_waiting(&mut self, sort: SortId, item_idx: usize) {
        let bucket = &mut self.cur_waiting[sort.index()];
        if bucket.is_empty() {
            self.cur_waiting_touched.push(sort);
        }
        let idx = u32::try_from(item_idx).expect("item index fits in u32");
        if !bucket.contains(&idx) {
            bucket.push(idx);
        }
    }

    fn freeze_waiting(&mut self, col: usize) {
        let mut waiting = Vec::new();
        for sort in self.cur_waiting_touched.drain(..) {
            let bucket = &mut self.cur_waiting[sort.index()];
            for &item_idx in bucket.iter() {
                waiting.push((sort, item_idx));
            }
            bucket.clear();
        }
        waiting.sort_unstable_by_key(|&(sort, idx)| (sort, idx));
        self.columns[col].waiting = waiting;
    }

    fn clear_zero_completed(&mut self) {
        for sort in self.cur_zero_touched.drain(..) {
            self.cur_zero_completed[sort.index()] = None;
        }
    }

    fn predict_sort(&mut self, col: usize, sort: SortId) {
        let gen_stamp = u32::try_from(col + 1).expect("column generation fits in u32");
        if self.predicted_gen[sort.index()] == gen_stamp {
            return;
        }
        self.predicted_gen[sort.index()] = gen_stamp;

        let origin = u32::try_from(col).expect("origin fits in u32");
        let nt_count = self.grammar.non_term_productions_for_lhs(sort).len();
        for p_idx in 0..nt_count {
            let prod_id = self.grammar.non_term_productions_for_lhs(sort)[p_idx];
            self.insert_item_cur(col, prod_id, 0, origin, None);
        }
        if col < self.tokens.len() {
            let kinds = &self.tokens[col].kinds;
            for k_idx in 0..kinds.len() {
                let tok = kinds[k_idx];
                let t_count = self.grammar.term_productions_for_lhs(sort, tok).len();
                for t_idx in 0..t_count {
                    let prod_id = self.grammar.term_productions_for_lhs(sort, tok)[t_idx].1;
                    self.insert_item_cur(col, prod_id, 0, origin, None);
                }
            }
        }
    }

    fn insert_item_cur(
        &mut self,
        col: usize,
        prod: ProductionId,
        dot: u16,
        origin: u32,
        sppf: Option<ParseNodeId>,
    ) {
        if self
            .cur_dedup
            .find(&self.columns[col].items, prod, dot, origin)
            .is_some()
        {
            return;
        }
        let idx = self.columns[col].items.len();
        self.columns[col].items.push(EarleyItem {
            prod,
            dot,
            origin,
            sppf,
        });
        self.cur_dedup.insert(&self.columns[col].items, idx);
    }

    fn advance_in_same_col(&mut self, col: usize, prev: EarleyItem, child: ParseNodeId) {
        let prod_def = &self.grammar.productions[prev.prod.index()];
        let next_dot = prev.dot + 1;
        let prod_len = prod_def.items.len();

        if usize::from(next_dot) == prod_len {
            let lhs = prod_def.lhs;
            self.complete_symbol(col, lhs, prev.origin, prev.prod, prev.sppf, Some(child));
            return;
        }

        if next_dot == 1 {
            self.insert_item_cur(col, prev.prod, next_dot, prev.origin, Some(child));
            return;
        }

        let left = prev
            .sppf
            .expect("prefix item with dot >= 1 carries SPPF node");
        if let Some(existing_idx) =
            self.cur_dedup
                .find(&self.columns[col].items, prev.prod, next_dot, prev.origin)
        {
            let interm_id = self.columns[col].items[existing_idx]
                .sppf
                .expect("intermediate item carries SPPF node");
            self.append_packed_pair(interm_id, PackedPair { left, right: child });
            return;
        }

        let span = S::capture(token_range_span(
            self.tokens,
            self.source,
            prev.origin as usize,
            col,
        ));
        let mut packed = SmallVec::new();
        packed.push(PackedPair { left, right: child });
        let interm_id = self.alloc_node(
            ParseNodeKind::Intermediate {
                prod: prev.prod,
                dot: next_dot,
                start_tok: prev.origin,
                end_tok: u32::try_from(col).expect("col fits in u32"),
                packed,
            },
            span,
        );
        self.insert_item_cur(col, prev.prod, next_dot, prev.origin, Some(interm_id));
    }

    fn advance_to_next_col(&mut self, next_col: usize, prev: EarleyItem, tok_node: ParseNodeId) {
        let next_dot = prev.dot + 1;
        if next_dot == 1 {
            self.insert_item_next(next_col, prev.prod, next_dot, prev.origin, Some(tok_node));
            return;
        }

        let left = prev
            .sppf
            .expect("prefix item with dot >= 1 carries SPPF node");
        if let Some(existing_idx) = self.next_dedup.find(
            &self.columns[next_col].items,
            prev.prod,
            next_dot,
            prev.origin,
        ) {
            let interm_id = self.columns[next_col].items[existing_idx]
                .sppf
                .expect("intermediate item carries SPPF node");
            self.append_packed_pair(
                interm_id,
                PackedPair {
                    left,
                    right: tok_node,
                },
            );
            return;
        }

        let span = S::capture(token_range_span(
            self.tokens,
            self.source,
            prev.origin as usize,
            next_col,
        ));
        let mut packed = SmallVec::new();
        packed.push(PackedPair {
            left,
            right: tok_node,
        });
        let interm_id = self.alloc_node(
            ParseNodeKind::Intermediate {
                prod: prev.prod,
                dot: next_dot,
                start_tok: prev.origin,
                end_tok: u32::try_from(next_col).expect("next_col fits in u32"),
                packed,
            },
            span,
        );
        self.insert_item_next(next_col, prev.prod, next_dot, prev.origin, Some(interm_id));
    }

    fn insert_item_next(
        &mut self,
        next_col: usize,
        prod: ProductionId,
        dot: u16,
        origin: u32,
        sppf: Option<ParseNodeId>,
    ) {
        if self
            .next_dedup
            .find(&self.columns[next_col].items, prod, dot, origin)
            .is_some()
        {
            return;
        }
        let idx = self.columns[next_col].items.len();
        self.columns[next_col].items.push(EarleyItem {
            prod,
            dot,
            origin,
            sppf,
        });
        self.next_dedup.insert(&self.columns[next_col].items, idx);
    }

    fn append_packed_pair(&mut self, interm_id: ParseNodeId, pair: PackedPair) {
        if let ParseNodeKind::Intermediate { packed, .. } = &mut self.nodes[interm_id.index()].kind
            && !packed.contains(&pair)
        {
            packed.push(pair);
        }
    }

    fn complete_symbol(
        &mut self,
        col: usize,
        lhs: SortId,
        origin: u32,
        prod: ProductionId,
        left: Option<ParseNodeId>,
        right: Option<ParseNodeId>,
    ) {
        let deriv = PackedDerivation { prod, left, right };
        let is_new = if let Some(&sym_id) = self.cur_symbols.get(&(lhs, origin)) {
            if let ParseNodeKind::Symbol { packed, .. } = &mut self.nodes[sym_id.index()].kind
                && !packed.contains(&deriv)
            {
                packed.push(deriv);
            }
            false
        } else {
            let span = S::capture(token_range_span(
                self.tokens,
                self.source,
                origin as usize,
                col,
            ));
            let mut packed = SmallVec::new();
            packed.push(deriv);
            let sym_id = self.alloc_node(
                ParseNodeKind::Symbol {
                    sort: lhs,
                    start_tok: origin,
                    end_tok: u32::try_from(col).expect("col fits in u32"),
                    packed,
                },
                span,
            );
            self.cur_symbols.insert((lhs, origin), sym_id);
            true
        };

        if !is_new {
            return;
        }

        let sym_id = self.cur_symbols[&(lhs, origin)];
        let origin_col = origin as usize;

        if origin_col == col {
            if self.cur_zero_completed[lhs.index()].is_none() {
                self.cur_zero_touched.push(lhs);
            }
            self.cur_zero_completed[lhs.index()] = Some(sym_id);

            let waiting_count = self.cur_waiting[lhs.index()].len();
            for w_idx in 0..waiting_count {
                let item_idx = self.cur_waiting[lhs.index()][w_idx] as usize;
                let caller = self.columns[col].items[item_idx];
                self.advance_in_same_col(col, caller, sym_id);
            }
        } else {
            let caller_items: SmallVec<[EarleyItem; 8]> = self.columns[origin_col]
                .waiting_for(lhs)
                .iter()
                .map(|&(_, item_idx)| self.columns[origin_col].items[item_idx as usize])
                .collect();
            for caller in caller_items {
                self.advance_in_same_col(col, caller, sym_id);
            }
        }
    }

    fn build_syntax_error(&self, start_sort: SortId) -> FrontendError {
        let sort_name = self.grammar.sort_dag.name(start_sort);
        if self.furthest_col < self.tokens.len() {
            let tok = &self.tokens[self.furthest_col];
            FrontendError::Parse(format!(
                "syntax error parsing `{sort_name}`: unexpected token `{}` at bytes {}..{}",
                tok.lexeme(self.source),
                tok.span.start,
                tok.span.end
            ))
        } else {
            let end = self.source.len();
            FrontendError::Parse(format!(
                "syntax error parsing `{sort_name}`: unexpected end of input at byte {end}"
            ))
        }
    }
}

#[derive(Clone, Copy)]
struct ResolvedNode {
    tree_id: TreeNodeId,
    effective_prod: Option<ProductionId>,
    pref_rank: i8,
    readings: u32,
}

impl ResolvedNode {
    const fn class_key(self) -> (Option<ProductionId>, i8) {
        (self.effective_prod, self.pref_rank)
    }
}

fn merge_equivalence_classes(candidates: Vec<ResolvedNode>) -> Vec<ResolvedNode> {
    let mut merged: Vec<ResolvedNode> = Vec::with_capacity(candidates.len());
    let mut slot_by_key: FxHashMap<(Option<ProductionId>, i8), usize> = FxHashMap::default();
    for cand in candidates {
        if let Some(&slot) = slot_by_key.get(&cand.class_key()) {
            let kept = &mut merged[slot];
            kept.readings = kept.readings.saturating_add(cand.readings);
        } else {
            slot_by_key.insert(cand.class_key(), merged.len());
            merged.push(cand);
        }
    }
    merged
}

fn plain_token_sort(grammar: &Grammar, cand: &ResolvedNode) -> Option<SortId> {
    let prod = cand.effective_prod?;
    let def = &grammar.productions[prod.index()];
    let is_plain_token = def.flags.is_token()
        && !def
            .label
            .as_deref()
            .is_some_and(|lbl| lbl.starts_with("$kvar"));
    is_plain_token.then_some(def.lhs)
}

fn dedup_plain_tokens_by_sort(grammar: &Grammar, candidates: &mut Vec<ResolvedNode>) {
    let mut seen_sorts: SmallVec<[SortId; 4]> = SmallVec::new();
    candidates.retain(|cand| match plain_token_sort(grammar, cand) {
        Some(sort) if seen_sorts.contains(&sort) => false,
        Some(sort) => {
            seen_sorts.push(sort);
            true
        }
        None => true,
    });
}

struct Disambiguator<'a, S: SpanTracker> {
    grammar: &'a Grammar,
    forest: &'a ParseForest<S>,
    tokens: &'a [LexToken],
    source: &'a str,
    tree_nodes: Vec<TreeNode<S>>,
    memo: Vec<Option<Vec<ResolvedNode>>>,
    visit_depth: Vec<u32>,
}

impl<'a, S: SpanTracker> Disambiguator<'a, S> {
    fn new(
        grammar: &'a Grammar,
        forest: &'a ParseForest<S>,
        tokens: &'a [LexToken],
        source: &'a str,
    ) -> Self {
        let count = forest.nodes.len();
        Self {
            grammar,
            forest,
            tokens,
            source,
            tree_nodes: Vec::with_capacity(count),
            memo: vec![None; count],
            visit_depth: vec![0; count],
        }
    }

    fn alloc_tree(&mut self, kind: TreeNodeKind, span: S) -> TreeNodeId {
        let id = TreeNodeId(
            u32::try_from(self.tree_nodes.len()).expect("tree node count fits in u32"),
        );
        self.tree_nodes.push(TreeNode { kind, span });
        id
    }

    fn resolve_node(&mut self, node_id: ParseNodeId, depth: u32) -> (Vec<ResolvedNode>, u32) {
        if let Some(cached) = &self.memo[node_id.index()] {
            return (cached.clone(), u32::MAX);
        }
        let active_depth = self.visit_depth[node_id.index()];
        if active_depth != 0 {
            return (Vec::new(), active_depth);
        }
        self.visit_depth[node_id.index()] = depth;

        let forest = self.forest;
        let (result, low_cycle) = match &forest.nodes[node_id.index()].kind {
            ParseNodeKind::Token {
                token_kind,
                token_index,
            } => {
                let span = forest.nodes[node_id.index()].span;
                let tree_id = self.alloc_tree(
                    TreeNodeKind::Token {
                        token_kind: *token_kind,
                        token_index: *token_index,
                    },
                    span,
                );
                (
                    vec![ResolvedNode {
                        tree_id,
                        effective_prod: None,
                        pref_rank: 0,
                        readings: 1,
                    }],
                    u32::MAX,
                )
            }
            ParseNodeKind::Symbol {
                sort,
                start_tok,
                end_tok,
                packed,
            } => {
                let span = S::capture(token_range_span(
                    self.tokens,
                    self.source,
                    *start_tok as usize,
                    *end_tok as usize,
                ));
                self.resolve_symbol(*sort, span, packed, depth)
            }
            ParseNodeKind::Intermediate { .. } => (Vec::new(), u32::MAX),
        };

        self.visit_depth[node_id.index()] = 0;
        if low_cycle >= depth {
            self.memo[node_id.index()] = Some(result.clone());
            (result, u32::MAX)
        } else {
            (result, low_cycle)
        }
    }

    fn resolve_symbol(
        &mut self,
        sort: SortId,
        span: S,
        derivations: &[PackedDerivation],
        depth: u32,
    ) -> (Vec<ResolvedNode>, u32) {
        let grammar = self.grammar;
        let mut candidates: Vec<ResolvedNode> = Vec::new();
        let mut seen: FxHashSet<(ProductionId, SmallVec<[TreeNodeId; 4]>)> = FxHashSet::default();
        let mut min_cycle = u32::MAX;

        for deriv in derivations {
            let sequences = self.expand_derivation(*deriv);
            let prod_def = &grammar.productions[deriv.prod.index()];
            let is_bracket = prod_def.flags.is_bracket();

            for seq in sequences {
                if seq.len() != prod_def.items.len() {
                    continue;
                }
                let mut per_pos: SmallVec<[Vec<ResolvedNode>; 4]> =
                    SmallVec::with_capacity(seq.len());
                let mut dead = false;

                for (item_idx, &child_node_id) in seq.iter().enumerate() {
                    let (resolved, child_cycle) = self.resolve_node(child_node_id, depth + 1);
                    min_cycle = min_cycle.min(child_cycle);
                    let filtered = self.filter_child_candidates(
                        deriv.prod,
                        is_bracket,
                        item_idx,
                        prod_def.items.len(),
                        resolved,
                    );
                    if filtered.is_empty() {
                        dead = true;
                        break;
                    }
                    per_pos.push(filtered);
                }
                if dead {
                    continue;
                }

                for combo in cartesian_combos(&per_pos) {
                    self.push_resolved_candidate(
                        sort,
                        span,
                        deriv.prod,
                        &combo,
                        &mut seen,
                        &mut candidates,
                    );
                }
            }
        }

        if candidates.len() > 1
            && let Some(best_rank) = candidates.iter().map(|c| c.pref_rank).max()
        {
            candidates.retain(|c| c.pref_rank == best_rank);
        }
        if candidates.len() > 1 {
            dedup_plain_tokens_by_sort(grammar, &mut candidates);
        }
        (merge_equivalence_classes(candidates), min_cycle)
    }

    fn push_resolved_candidate(
        &mut self,
        sort: SortId,
        span: S,
        prod: ProductionId,
        combo: &[ResolvedNode],
        seen: &mut FxHashSet<(ProductionId, SmallVec<[TreeNodeId; 4]>)>,
        candidates: &mut Vec<ResolvedNode>,
    ) {
        let child_ids: SmallVec<[TreeNodeId; 4]> = combo.iter().map(|c| c.tree_id).collect();
        if !seen.insert((prod, child_ids.clone())) {
            return;
        }
        let readings = combo
            .iter()
            .fold(1_u32, |acc, child| acc.saturating_mul(child.readings));

        let prod_def = &self.grammar.productions[prod.index()];
        let is_subsort = prod_def.flags.is_subsort_injection() && combo.len() == 1;
        let is_list_single = prod_def.flags.is_user_list_single() && combo.len() == 1;
        let effective_prod = if is_subsort {
            combo[0].effective_prod
        } else if prod_def.flags.is_bracket() {
            None
        } else {
            Some(prod)
        };
        let pref_rank = if prod_def.flags.is_prefer() {
            1
        } else if prod_def.flags.is_avoid() {
            -1
        } else if is_subsort || is_list_single {
            combo[0].pref_rank
        } else {
            0
        };

        let tree_id = self.alloc_tree(
            TreeNodeKind::Apply {
                prod,
                sort,
                children: child_ids,
            },
            span,
        );
        candidates.push(ResolvedNode {
            tree_id,
            effective_prod,
            pref_rank,
            readings,
        });
    }

    fn filter_child_candidates(
        &self,
        parent: ProductionId,
        parent_is_bracket: bool,
        item_idx: usize,
        item_count: usize,
        resolved: Vec<ResolvedNode>,
    ) -> Vec<ResolvedNode> {
        if parent_is_bracket {
            return resolved;
        }
        let prod_def = &self.grammar.productions[parent.index()];
        if !matches!(prod_def.items[item_idx], GrammarItem::NonTerminal(_)) {
            return resolved;
        }
        let is_left_exposed = item_idx == 0;
        let is_right_exposed = item_idx + 1 == item_count;
        if !is_left_exposed && !is_right_exposed {
            return resolved;
        }

        resolved
            .into_iter()
            .filter(|cand| {
                let Some(child_prod) = cand.effective_prod else {
                    return true;
                };
                if self.grammar.is_priority_forbidden(parent, child_prod) {
                    return false;
                }
                if is_right_exposed && self.grammar.is_left_assoc_forbidden(parent, child_prod) {
                    return false;
                }
                if is_left_exposed && self.grammar.is_right_assoc_forbidden(parent, child_prod) {
                    return false;
                }
                true
            })
            .collect()
    }

    fn expand_derivation(&self, deriv: PackedDerivation) -> Vec<SmallVec<[ParseNodeId; 4]>> {
        match (deriv.left, deriv.right) {
            (None, None) => vec![SmallVec::new()],
            (None, Some(only)) => vec![SmallVec::from_elem(only, 1)],
            (Some(left), Some(right)) => {
                let mut results = Vec::new();
                for mut prefix in self.expand_prefix(left) {
                    prefix.push(right);
                    results.push(prefix);
                }
                results
            }
            (Some(left), None) => self.expand_prefix(left),
        }
    }

    fn expand_prefix(&self, node_id: ParseNodeId) -> Vec<SmallVec<[ParseNodeId; 4]>> {
        match &self.forest.nodes[node_id.index()].kind {
            ParseNodeKind::Intermediate { packed, .. } => {
                let mut results = Vec::new();
                for pair in packed {
                    for mut prefix in self.expand_prefix(pair.left) {
                        prefix.push(pair.right);
                        results.push(prefix);
                    }
                }
                results
            }
            ParseNodeKind::Token { .. } | ParseNodeKind::Symbol { .. } => {
                vec![SmallVec::from_elem(node_id, 1)]
            }
        }
    }
}

fn cartesian_combos(per_pos: &[Vec<ResolvedNode>]) -> Vec<SmallVec<[ResolvedNode; 4]>> {
    let mut combos: Vec<SmallVec<[ResolvedNode; 4]>> = vec![SmallVec::new()];
    for options in per_pos {
        let mut next = Vec::with_capacity(combos.len() * options.len());
        for prefix in &combos {
            for &opt in options {
                let mut extended = prefix.clone();
                extended.push(opt);
                next.push(extended);
            }
        }
        combos = next;
    }
    combos
}

fn token_range_span(tokens: &[LexToken], source: &str, start_tok: usize, end_tok: usize) -> Span {
    if start_tok < end_tok && end_tok <= tokens.len() {
        Span::new(tokens[start_tok].span.start, tokens[end_tok - 1].span.end)
    } else if start_tok < tokens.len() {
        let pos = tokens[start_tok].span.start;
        Span::new(pos, pos)
    } else {
        let end = u32::try_from(source.len()).expect("source length fits in u32");
        Span::new(end, end)
    }
}

#[cfg(test)]
mod tests {
    use std::mem::size_of;
    use std::ops::ControlFlow;

    use kayo_kore::Span;

    use super::{ParseTree, TreeNode, TreeNodeKind, parse_str};
    use crate::grammar::Grammar;
    use crate::lexer::Lexer;
    use crate::outer::parse_outer_file;
    use crate::span::{NoSpan, SpanTracker, TrackSpan};

    fn build_arith_parser() -> (Grammar, Lexer) {
        let src = r#"
            module ARITH
              syntax Nat ::= r"[0-9]+" [token]
              syntax Int ::= Nat
              syntax Exp ::= Int
                           | "(" Exp ")"              [bracket]
                           > right: Exp "^" Exp       [klabel(pow)]
                           > left: Exp "*" Exp        [klabel(mul)]
                           > left: Exp "+" Exp        [klabel(add)]
                           | Exp "-" Exp              [klabel(sub), left]
                           > non-assoc: Exp "==" Exp  [klabel(eq)]
            endmodule
        "#;
        let file = parse_outer_file(src).expect("outer parses");
        let grammar =
            Grammar::from_outer_modules(&file.modules, "ARITH").expect("grammar compiles");
        let lexer = Lexer::from_grammar(&grammar).expect("lexer compiles");
        (grammar, lexer)
    }

    fn format_expr<S>(grammar: &Grammar, tree: &ParseTree<S>, source: &str, tokens: &[crate::lexer::LexToken], id: super::TreeNodeId) -> String {
        match &tree.node(id).kind {
            TreeNodeKind::Token { token_index, .. } => tokens[*token_index as usize].lexeme(source).to_owned(),
            TreeNodeKind::Apply { prod, children, .. } => {
                let prod_def = &grammar.productions[prod.index()];
                if prod_def.flags.is_subsort_injection() && children.len() == 1 {
                    return format_expr(grammar, tree, source, tokens, children[0]);
                }
                if prod_def.flags.is_bracket() && children.len() == 3 {
                    return format_expr(grammar, tree, source, tokens, children[1]);
                }
                if prod_def.flags.is_token() && children.len() == 1 {
                    return format_expr(grammar, tree, source, tokens, children[0]);
                }
                let label = prod_def.label.as_deref().unwrap_or("?");
                let args: Vec<String> = children
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| matches!(prod_def.items[*i], crate::grammar::GrammarItem::NonTerminal(_)))
                    .map(|(_, &c)| format_expr(grammar, tree, source, tokens, c))
                    .collect();
                format!("({label} {})", args.join(" "))
            }
        }
    }

    #[test]
    fn disambiguates_precedence_brackets_and_associativity() {
        let (grammar, lexer) = build_arith_parser();
        let mut cache = lexer.create_cache();
        let exp = grammar.sort_dag.get("Exp").expect("Exp sort");

        // Precedence: 1 + 2 * 3 => (add 1 (mul 2 3))
        let s1 = "1 + 2 * 3";
        let toks1 = lexer.tokenize(s1, &mut cache).expect("lexes");
        let tree1 = super::parse_tokens::<TrackSpan>(&grammar, &toks1, s1, exp).expect("parses");
        assert_eq!(format_expr(&grammar, &tree1, s1, &toks1, tree1.root), "(add 1 (mul 2 3))");
        assert_eq!(tree1.node(tree1.root).span.as_span(), Some(Span::new(0, 9)));

        // Brackets override precedence: (1 + 2) * 3 => (mul (add 1 2) 3)
        let s2 = "(1 + 2) * 3";
        let toks2 = lexer.tokenize(s2, &mut cache).expect("lexes");
        let tree2 = super::parse_tokens::<NoSpan>(&grammar, &toks2, s2, exp).expect("parses");
        assert_eq!(format_expr(&grammar, &tree2, s2, &toks2, tree2.root), "(mul (add 1 2) 3)");

        // Left associativity: 10 - 3 - 2 => (sub (sub 10 3) 2)
        let s3 = "10 - 3 - 2";
        let toks3 = lexer.tokenize(s3, &mut cache).expect("lexes");
        let tree3 = super::parse_tokens::<NoSpan>(&grammar, &toks3, s3, exp).expect("parses");
        assert_eq!(format_expr(&grammar, &tree3, s3, &toks3, tree3.root), "(sub (sub 10 3) 2)");

        // Right associativity: 2 ^ 3 ^ 4 => (pow 2 (pow 3 4))
        let s4 = "2 ^ 3 ^ 4";
        let toks4 = lexer.tokenize(s4, &mut cache).expect("lexes");
        let tree4 = super::parse_tokens::<NoSpan>(&grammar, &toks4, s4, exp).expect("parses");
        assert_eq!(format_expr(&grammar, &tree4, s4, &toks4, tree4.root), "(pow 2 (pow 3 4))");

        // Non-associative rejection: 1 == 2 == 3 must fail!
        let err = parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "1 == 2 == 3", exp)
            .expect_err("non-assoc chain must be rejected");
        assert!(err.to_string().contains("priority or associativity"));
    }

    #[test]
    fn handles_nullable_user_lists_and_walker() {
        let src = r#"
            module LISTS
              syntax Id ::= r"[a-z]+" [token]
              syntax Ids ::= List{Id, ","} [klabel(ids)]
              syntax Call ::= Id "(" Ids ")" [klabel(call)]
            endmodule
        "#;
        let file = parse_outer_file(src).expect("outer parses");
        let grammar =
            Grammar::from_outer_modules(&file.modules, "LISTS").expect("grammar builds");
        let lexer = Lexer::from_grammar(&grammar).expect("lexer builds");
        let mut cache = lexer.create_cache();
        let call = grammar.sort_dag.get("Call").expect("Call sort");
        let ids = grammar.sort_dag.get("Ids").expect("Ids sort");

        assert!(grammar.is_nullable(ids));

        // Empty list: f()
        let empty_tree = parse_str::<TrackSpan>(&grammar, &lexer, &mut cache, "f()", call)
            .expect("empty list parses");
        let mut visited = 0_usize;
        let _ = empty_tree.visit_pre_order(&mut |_, _| {
            visited += 1;
            ControlFlow::Continue(())
        });
        assert!(visited >= 4);

        // Multi-element list: f(a, b, c)
        let multi_tree = parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "f(a, b, c)", call)
            .expect("3-element list parses");
        let mut token_count = 0_usize;
        let _ = multi_tree.visit_pre_order(&mut |_, node| {
            if matches!(node.kind, TreeNodeKind::Token { .. }) {
                token_count += 1;
            }
            ControlFlow::Continue(())
        });
        assert_eq!(token_count, 8);
    }

    #[test]
    fn resolves_prefer_avoid_and_reports_unresolved_ambiguity() {
        let src = r#"
            module AMBIG
              syntax A ::= "x" [klabel(a_x), prefer]
                         | "x" [klabel(a_x_alt)]
              syntax B ::= "y" [klabel(b_y)]
                         | "y" [klabel(b_y_avoid), avoid]
              syntax C ::= "z" [klabel(c_z1)]
                         | "z" [klabel(c_z2)]
            endmodule
        "#;
        let file = parse_outer_file(src).expect("outer parses");
        let grammar =
            Grammar::from_outer_modules(&file.modules, "AMBIG").expect("grammar builds");
        let lexer = Lexer::from_grammar(&grammar).expect("lexer builds");
        let mut cache = lexer.create_cache();

        let sort_a = grammar.sort_dag.get("A").expect("A");
        let tree_a = parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "x", sort_a)
            .expect("prefer resolves ambiguity");
        let TreeNodeKind::Apply { prod, .. } = tree_a.node(tree_a.root).kind else {
            panic!("expected Apply root");
        };
        assert_eq!(grammar.productions[prod.index()].label.as_deref(), Some("a_x"));

        let sort_b = grammar.sort_dag.get("B").expect("B");
        let tree_b = parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "y", sort_b)
            .expect("avoid resolves ambiguity");
        let TreeNodeKind::Apply { prod, .. } = tree_b.node(tree_b.root).kind else {
            panic!("expected Apply root");
        };
        assert_eq!(grammar.productions[prod.index()].label.as_deref(), Some("b_y"));

        let sort_c = grammar.sort_dag.get("C").expect("C");
        let err = parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "z", sort_c)
            .expect_err("unresolvable ambiguity must error");
        assert!(err.to_string().contains("ambiguous parse"));
    }

    #[test]
    fn no_span_tree_node_is_smaller_than_track_span_tree_node() {
        assert_eq!(size_of::<NoSpan>(), 0);
        assert!(size_of::<TreeNode<NoSpan>>() < size_of::<TreeNode<TrackSpan>>());
    }

    #[test]
    fn parses_kore_syntax_definition_end_to_end() {
        let grammar_src = r#"
module KORE-GRAMMAR-SYNTAX
  syntax #Layout ::= r"(\\/\\*([^\\*]|(\\*+([^\\*\\/])))*\\*+\\/)|(\\/\\/[^\\n]*)|([\\ \\t\\n-\\r])"
  syntax KoreId       ::= r"[A-Za-z][A-Za-z0-9'\\-]*"          [token]
  syntax KoreSlashId  ::= r"[\\\\][A-Za-z][A-Za-z0-9'\\-]*"    [token]
  syntax KoreString   ::= r"[\\\"]([^\\\"\\\\]|\\\\[tnfr\\\"\\\\])*[\\\"]" [token, prec(-1)]
  syntax KoreSymbolId ::= KoreId | KoreSlashId
  syntax KoreSort     ::= KoreId
                        | KoreId "{" KoreSorts "}"   [symbol(kore'Sort'App)]
  syntax KoreSorts    ::= List{KoreSort, ","}        [symbol(kore'Sorts)]
  syntax KoreSortVars ::= List{KoreId, ","}          [symbol(kore'SortVars)]
  syntax KoreApp      ::= KoreSymbolId "{" KoreSorts "}" "(" KorePatterns ")" [symbol(kore'App)]
  syntax KorePatterns ::= List{KorePattern, ","}     [symbol(kore'Patterns)]
  syntax KorePattern  ::= KoreApp
                        | KoreString
                        | "\\top" "{" KoreSort "}" "(" ")" [symbol(kore'Top)]
  syntax KoreAttrs    ::= "[" KoreAppList "]"        [symbol(kore'Attrs)]
  syntax KoreAppList  ::= List{KoreApp, ","}         [symbol(kore'AppList)]
  syntax KoreSentence ::= "sort" KoreId "{" KoreSortVars "}" KoreAttrs [symbol(kore'SortDecl)]
                        | "axiom" "{" KoreSortVars "}" KorePattern KoreAttrs [symbol(kore'Axiom)]
  syntax KoreSentences ::= List{KoreSentence, ""}    [symbol(kore'Sentences)]
  syntax KoreModule   ::= "module" KoreId KoreSentences "endmodule" KoreAttrs [symbol(kore'Module)]
  syntax KoreModules  ::= NeList{KoreModule, ""}     [symbol(kore'Modules)]
  syntax KoreDefinition ::= KoreAttrs KoreModules    [symbol(kore'Definition)]
endmodule
        "#;

        let file = parse_outer_file(grammar_src).expect("kore-syntax outer parses");
        let grammar = Grammar::from_outer_modules(&file.modules, "KORE-GRAMMAR-SYNTAX")
            .expect("kore-syntax grammar builds");
        let lexer = Lexer::from_grammar(&grammar).expect("kore-syntax lexer builds");
        let mut cache = lexer.create_cache();

        let def_sort = grammar
            .sort_dag
            .get("KoreDefinition")
            .expect("KoreDefinition sort");

        let kore_program = r#"
            // sample KORE definition
            []
            module DEMO
              sort SortBool{} []
              axiom{} \top{SortBool{}}() [label{}("ok")]
            endmodule []
        "#;

        let tree = parse_str::<TrackSpan>(&grammar, &lexer, &mut cache, kore_program, def_sort)
            .expect("kore definition parses cleanly");
        assert!(!tree.nodes.is_empty());
        assert!(tree.node(tree.root).span.as_span().is_some());
    }

    fn build_single_module(src: &str, module: &str) -> (Grammar, Lexer) {
        let file = parse_outer_file(src).expect("outer parses");
        let grammar = Grammar::from_outer_modules(&file.modules, module).expect("grammar builds");
        let lexer = Lexer::from_grammar(&grammar).expect("lexer builds");
        (grammar, lexer)
    }

    #[test]
    fn catalan_ambiguity_is_reported_without_enumerating_every_tree() {
        let (grammar, lexer) = build_single_module(
            r#"
            module CATALAN
              syntax E ::= "a" [klabel(leaf)]
                         | E E [klabel(cat)]
            endmodule
            "#,
            "CATALAN",
        );
        let mut cache = lexer.create_cache();
        let sort_e = grammar.sort_dag.get("E").expect("E");
        parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "a", sort_e).expect("single leaf parses");
        parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "a a", sort_e).expect("one split parses");
        let input = vec!["a"; 40].join(" ");
        let err = parse_str::<NoSpan>(&grammar, &lexer, &mut cache, &input, sort_e)
            .expect_err("exponentially many readings must be reported as ambiguity");
        assert!(err.to_string().contains("ambiguous parse"), "{err}");
    }

    #[test]
    fn plain_tokens_are_deduplicated_per_sort_only() {
        let (grammar, lexer) = build_single_module(
            r#"
            module TOKEN-SORTS
              syntax Lo ::= r"[a-z]+" [token]
              syntax Hi ::= r"[a-z]+" [token]
              syntax Top ::= Lo | Hi
              syntax Name ::= r"[a-z]+" [token]
                            | r"[a-z][a-z]*" [token]
            endmodule
            "#,
            "TOKEN-SORTS",
        );
        let mut cache = lexer.create_cache();
        let name = grammar.sort_dag.get("Name").expect("Name");
        parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "abc", name)
            .expect("one lexeme of one token sort is a single reading");
        let top = grammar.sort_dag.get("Top").expect("Top");
        let err = parse_str::<NoSpan>(&grammar, &lexer, &mut cache, "abc", top)
            .expect_err("the same lexeme at two distinct token sorts stays ambiguous");
        assert!(err.to_string().contains("ambiguous parse"), "{err}");
    }
}
