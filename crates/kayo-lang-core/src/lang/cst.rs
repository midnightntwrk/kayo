#![forbid(unsafe_code)]
//! Lossless Concrete Syntax Trees (`Cst<T>`), automatic `Span` provenance, and precedence-aware
//! bidirectional `*_unparse` for any [`CoreGrammar`].
//!
//! Powered by the same Van Wyk Context-Aware `LR(1)` engine in [`crate::lang::grammar_lr`],
//! providing two ironclad roundtrip guarantees with ZERO `span: Span` pollution on user ASTs:
//! 1. **Lossless CST roundtrip**: `unparse_cst(parse_cst(src)) == src` byte-for-byte, preserving
//!    all whitespace and comments.
//! 2. **Canonical AST roundtrip**: `parse_str(unparse(ast)) == Some(ast)` with automatic minimal
//!    parenthesization derived directly from the grammar's `precedence { ... }` table.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use serde::{Deserialize, Serialize};

use crate::lang::val::Val;
use crate::lang::core_ir::{
    Assoc, CoreGrammar, CoreGrammarRule, CoreNonTerm, GrammarItem, GrammarRepeat, GrammarRhs,
    GrammarSourceKind, IntWidth,
};
use crate::lang::cst_runtime::{ArenaTriviaSpan, CompiledGrammarRuntime, PackedAction};
use crate::lang::grammar_lr::{
    CfgAction, CfgTerm, LrAction, LrTable, cached_lalr1_table, scan_next_token_context_aware,
    try_skip_grammar_trivia_for_grammar,
};
use crate::lang::syntax_tree::{
    ARENA_NO_LR_STATE, ARENA_NO_TOKEN, ArenaChild, ArenaToken, NodeId, SyntaxArena, SyntaxKind,
    TokenId,
    offset_to_line_col,
};

pub use crate::lang::fmt::generic::{
    FmtDirectiveKind, FmtTriviaShape, GenericFmtCoverage, GenericFmtMutantKind,
    GenericFormatDetailed, expand_grammar_smashed_lines, format_grammar_source,
    format_grammar_source_detailed, format_grammar_source_detailed_with_lr_hits,
    format_grammar_source_cow_with_lints, format_grammar_source_with_lints,
    format_grammar_source_with_mutant,
    grammar_applicable_fmt_mutants, grammar_applicable_trivia_shapes,
    grammar_directive_trivia_pairs, grammar_formable_merge_hazards,
    grammar_format_directive_keys,
    grammar_lr_spacing_boundaries, grammar_observed_spacing_boundaries,
    grammar_observed_terminal_pairs, grammar_positive_resolved_conflicts,
    grammar_production_ctor_map, grammar_production_labels, lint_grammar_smashed_lines,
    reachable_terminal_pairs,
    try_format_grammar_source_detailed_with_lr_hits,
};

/// Byte + 1-based `(line, col)` span attached automatically to CST/AST nodes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct NodeSpan {
    /// Start byte offset (inclusive).
    pub start: usize,
    /// End byte offset (exclusive).
    pub end: usize,
    /// 1-based start line.
    pub line: usize,
    /// 1-based start column (UTF-8 char offset within line).
    pub col: usize,
}

impl NodeSpan {
    /// Compute 1-based `(line, col)` from `src` and byte offsets `(start, end)`.
    #[must_use]
    pub fn from_bytes(src: &str, start: usize, end: usize) -> Self {
        let (line, col) = line_col_at(src, start);
        Self {
            start,
            end,
            line,
            col,
        }
    }

    /// Materialize this span as a Kayo `Span { start, end, line, col }` struct value.
    #[must_use]
    pub fn to_val(self) -> Val {
        let mut fields = BTreeMap::new();
        fields.insert(
            "start".to_owned(),
            Val::Int(IntWidth::U64, i128::try_from(self.start).unwrap_or(0)),
        );
        fields.insert(
            "end".to_owned(),
            Val::Int(IntWidth::U64, i128::try_from(self.end).unwrap_or(0)),
        );
        fields.insert(
            "line".to_owned(),
            Val::Int(IntWidth::U64, i128::try_from(self.line).unwrap_or(1)),
        );
        fields.insert(
            "col".to_owned(),
            Val::Int(IntWidth::U64, i128::try_from(self.col).unwrap_or(1)),
        );
        Val::structure("Span", fields)
    }
}

/// Compute 1-based `(line, col)` for `byte_offset` in `src`.
#[must_use]
pub fn line_col_at(src: &str, byte_offset: usize) -> (usize, usize) {
    let (line, col) = offset_to_line_col(src, byte_offset);
    (line as usize, col as usize)
}

/// Single lossless concrete token with its exact leading trivia (whitespace & comments).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CstToken {
    /// Exact byte slice of leading whitespace/comments before this token.
    pub leading_trivia: String,
    /// Exact token text slice.
    pub text: String,
    /// Token start byte offset.
    pub start: usize,
    /// Token end byte offset.
    pub end: usize,
}

/// Single CST provenance node storing its exact source span, ordered child node IDs,
/// and named field-to-child node ID bindings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CstSpanNode {
    /// Exact source byte/line/column span of this reduced node.
    pub span: NodeSpan,
    /// Shared backing slice of ordered child CST node IDs matching constructor argument /
    /// element positions (active elements start at [`Self::children_offset`]).
    pub children: Arc<[u64]>,
    /// Start index into [`Self::children`] for `O(1)` tail-slice provenance sharing.
    pub children_offset: usize,
    /// Named child CST node IDs keyed by constructor/struct field binding name.
    pub fields: BTreeMap<String, u64>,
}

impl CstSpanNode {
    /// Creates a new [`CstSpanNode`] from owned ordered children and named field bindings.
    #[must_use]
    pub fn new(span: NodeSpan, children: Vec<u64>, fields: BTreeMap<String, u64>) -> Self {
        Self {
            span,
            children: Arc::from(children),
            children_offset: 0,
            fields,
        }
    }

    /// Returns the active slice of ordered child CST node IDs.
    #[must_use]
    pub fn child_slice(&self) -> &[u64] {
        self.children
            .get(self.children_offset..)
            .unwrap_or_default()
    }

    /// Returns the `idx`-th child CST node ID, if present.
    #[must_use]
    pub fn child_at(&self, idx: usize) -> Option<u64> {
        self.child_slice().get(idx).copied()
    }

    /// Returns an `O(1)` tail view skipping `skip` leading children while sharing the backing
    /// [`Arc`] allocation with zero element cloning.
    #[must_use]
    pub fn tail_view(&self, span: NodeSpan, skip: usize) -> Self {
        let next_offset = self
            .children_offset
            .saturating_add(skip)
            .min(self.children.len());
        Self {
            span,
            children: Arc::clone(&self.children),
            children_offset: next_offset,
            fields: BTreeMap::new(),
        }
    }
}

/// Lossless Concrete Syntax Tree paired with its clean AST and node-ID `Span` provenance tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CstTree {
    /// Grammar name that produced this tree.
    pub grammar: String,
    /// All concrete tokens in source order with exact leading trivia.
    pub tokens: Vec<CstToken>,
    /// Exact trailing trivia (whitespace/comments) after the final token before EOF.
    pub trailing_trivia: String,
    /// Root AST node span.
    pub root_span: NodeSpan,
    /// Clean AST value (zero `span` field pollution).
    pub ast: Val,
    /// Root node ID in [`Self::nodes`].
    pub root_id: u64,
    /// Node-ID indexed CST provenance tree (immune to value-equality collisions).
    pub nodes: BTreeMap<u64, CstSpanNode>,
    /// User grammar production keys (`grammar::<G>::<label>`) reduced while building this CST.
    pub fired_productions: Vec<String>,
}

/// Reconstruct the exact original source byte-for-byte from a [`CstTree`].
#[must_use]
pub fn unparse_cst(cst: &CstTree) -> String {
    let mut out = String::new();
    for tok in &cst.tokens {
        out.push_str(&tok.leading_trivia);
        out.push_str(&tok.text);
    }
    out.push_str(&cst.trailing_trivia);
    out
}

fn token_val_for_cst(g: &CoreGrammar, table: &LrTable, tid: usize, text: &str) -> Option<Val> {
    match &table.cfg.terms[tid] {
        CfgTerm::Eof => Some(Val::Unit),
        CfgTerm::Lit(_) => Some(Val::str(text)),
        CfgTerm::Tok(tname) => {
            if let Some(spec) = g.tokens.iter().find(|t| t.name == *tname) {
                return crate::lang::grammar_lr::parse_token_val_for_type(&spec.ty, text);
            }
            Some(Val::str(text))
        }
    }
}

fn push_cst_node(
    nodes: &mut BTreeMap<u64, CstSpanNode>,
    next_id: &mut u64,
    span: NodeSpan,
    children: Vec<u64>,
    fields: BTreeMap<String, u64>,
) -> u64 {
    let id = *next_id;
    *next_id += 1;
    nodes.insert(id, CstSpanNode::new(span, children, fields));
    id
}

/// Parse `src` with `g` using the Van Wyk Context-Aware `LR(1)` automaton, returning a lossless
/// [`CstTree`] preserving all trivia and recording exact [`NodeSpan`]s keyed by unique CST node ID.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "context-aware LR(1) shift-reduce CST & node-ID span recorder"
)]
pub fn parse_cst_lr(g: &CoreGrammar, src: &str) -> Option<CstTree> {
    let table = cached_lalr1_table(g);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<(Val, usize, usize, u64)> = Vec::new();
    let mut tokens: Vec<CstToken> = Vec::new();
    let mut nodes: BTreeMap<u64, CstSpanNode> = BTreeMap::new();
    let mut next_id: u64 = 1;
    let mut fired_productions: Vec<String> = Vec::new();
    let mut byte_pos = 0usize;

    loop {
        let state = *state_stack.last()?;
        let (lookahead_tid, lookahead_text, tok_start, next_byte_pos) =
            scan_next_token_context_aware(g, &table, state, src, byte_pos)?;

        match table.actions[state].get(&lookahead_tid).copied()? {
            LrAction::Shift(next_state) => {
                let leading_trivia = src[byte_pos..tok_start].to_owned();
                tokens.push(CstToken {
                    leading_trivia,
                    text: lookahead_text.clone(),
                    start: tok_start,
                    end: next_byte_pos,
                });
                let tok_val = token_val_for_cst(g, &table, lookahead_tid, &lookahead_text)?;
                let id = push_cst_node(
                    &mut nodes,
                    &mut next_id,
                    NodeSpan::from_bytes(src, tok_start, next_byte_pos),
                    Vec::new(),
                    BTreeMap::new(),
                );
                state_stack.push(next_state);
                val_stack.push((tok_val, tok_start, next_byte_pos, id));
                byte_pos = next_byte_pos;
            }
            LrAction::Reduce(prod_idx) => {
                let prod = &table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || val_stack.len() < pop_n {
                    return None;
                }
                let start_idx = val_stack.len() - pop_n;
                let children: Vec<(Val, usize, usize, u64)> = val_stack.drain(start_idx..).collect();
                state_stack.truncate(state_stack.len() - pop_n);

                let (span_start, span_end) = if let (Some((_, s, _, _)), Some((_, _, e, _))) =
                    (children.first(), children.last())
                {
                    (*s, *e)
                } else {
                    let p = try_skip_grammar_trivia_for_grammar(g, src, byte_pos).ok()?;
                    (p, p)
                };

                let node_span = NodeSpan::from_bytes(src, span_start, span_end);
                let (reduced, reduced_id) = match &prod.action {
                    CfgAction::Accept => {
                        let (ast, rs, re, root_id) = children.into_iter().next()?;
                        let trailing_trivia = src[byte_pos..].to_owned();
                        let root_span = NodeSpan::from_bytes(src, rs, re);
                        return Some(CstTree {
                            grammar: g.name.clone(),
                            tokens,
                            trailing_trivia,
                            root_span,
                            ast,
                            root_id,
                            nodes,
                            fired_productions,
                        });
                    }
                    CfgAction::OptNone => {
                        let id = push_cst_node(
                            &mut nodes,
                            &mut next_id,
                            node_span,
                            Vec::new(),
                            BTreeMap::new(),
                        );
                        (Val::None, id)
                    }
                    CfgAction::OptSome => {
                        let (v, _, _, cid) = children.into_iter().next()?;
                        let id = push_cst_node(
                            &mut nodes,
                            &mut next_id,
                            node_span,
                            vec![cid],
                            BTreeMap::new(),
                        );
                        (Val::Some(Box::new(v)), id)
                    }
                    CfgAction::ListEmpty => {
                        let id = push_cst_node(
                            &mut nodes,
                            &mut next_id,
                            node_span,
                            Vec::new(),
                            BTreeMap::new(),
                        );
                        (Val::List(super::val::ListVal::new()), id)
                    }
                    CfgAction::ListSingle => {
                        let (v, _, _, cid) = children.into_iter().next()?;
                        let id = push_cst_node(
                            &mut nodes,
                            &mut next_id,
                            node_span,
                            vec![cid],
                            BTreeMap::new(),
                        );
                        (Val::List(vec![v].into()), id)
                    }
                    CfgAction::ListPush => {
                        let mut it = children.into_iter();
                        let (Val::List(mut xs), _, _, list_id) = it.next()? else {
                            return None;
                        };
                        let (el, _, _, el_id) = it.next()?;
                        xs.push(el);
                        let mut cids = nodes
                            .get(&list_id)
                            .map(|n| n.child_slice().to_vec())
                            .unwrap_or_default();
                        cids.push(el_id);
                        let id = push_cst_node(
                            &mut nodes,
                            &mut next_id,
                            node_span,
                            cids,
                            BTreeMap::new(),
                        );
                        (Val::List(xs), id)
                    }
                    CfgAction::ListSepPush => {
                        let mut it = children.into_iter();
                        let (Val::List(mut xs), _, _, list_id) = it.next()? else {
                            return None;
                        };
                        let _sep = it.next()?;
                        let (el, _, _, el_id) = it.next()?;
                        xs.push(el);
                        let mut cids = nodes
                            .get(&list_id)
                            .map(|n| n.child_slice().to_vec())
                            .unwrap_or_default();
                        cids.push(el_id);
                        let id = push_cst_node(
                            &mut nodes,
                            &mut next_id,
                            node_span,
                            cids,
                            BTreeMap::new(),
                        );
                        (Val::List(xs), id)
                    }
                    CfgAction::PassThrough => {
                        let (v, _, _, cid) = children.into_iter().next()?;
                        (v, cid)
                    }
                    CfgAction::UserRule { rhs, arg_slots } => {
                        let (val, child_ids, fields) = match rhs {
                            GrammarRhs::BracketVar(_) => {
                                let slot = *arg_slots.first()?;
                                let (v, _, _, cid) = children.get(slot)?.clone();
                                let (cids, flds) = nodes
                                    .get(&cid)
                                    .map(|n| (n.child_slice().to_vec(), n.fields.clone()))
                                    .unwrap_or_default();
                                (v, cids, flds)
                            }
                            GrammarRhs::UnitCtor { enum_name, variant } => (
                                Val::ctor(enum_name.clone(), variant.clone(), Vec::new()),
                                Vec::new(),
                                BTreeMap::new(),
                            ),
                            GrammarRhs::Ctor {
                                enum_name,
                                variant,
                                args: arg_names,
                            } => {
                                let mut args = Vec::with_capacity(arg_slots.len());
                                let mut cids = Vec::with_capacity(arg_slots.len());
                                let mut flds = BTreeMap::new();
                                for (idx, &slot) in arg_slots.iter().enumerate() {
                                    let c = children.get(slot)?;
                                    args.push(c.0.clone());
                                    cids.push(c.3);
                                    if let Some(name) = arg_names.get(idx) {
                                        flds.insert(name.clone(), c.3);
                                    }
                                }
                                (
                                    Val::ctor(enum_name.clone(), variant.clone(), args),
                                    cids,
                                    flds,
                                )
                            }
                        };
                        fired_productions.push(format!("grammar::{}::{}", g.name, prod.label));
                        let id = push_cst_node(&mut nodes, &mut next_id, node_span, child_ids, fields);
                        (val, id)
                    }
                };

                let top_state = *state_stack.last()?;
                let next_state = *table.gotos[top_state].get(&prod.lhs)?;
                state_stack.push(next_state);
                val_stack.push((reduced, span_start, span_end, reduced_id));
            }
            LrAction::Accept => {
                let (ast, rs, re, root_id) = val_stack.pop()?;
                let trailing_trivia = src[byte_pos..].to_owned();
                let root_span = NodeSpan::from_bytes(src, rs, re);
                return Some(CstTree {
                    grammar: g.name.clone(),
                    tokens,
                    trailing_trivia,
                    root_span,
                    ast,
                    root_id,
                    nodes,
                    fired_productions,
                });
            }
            LrAction::NonAssocError => return None,
        }
    }
}

/// First-class precedence-aware canonical unparser `G_unparse(ast) -> Str` for any [`CoreGrammar`].
///
/// Automatically inserts minimal grouping parentheses `"(" e ")"` whenever child precedence is
/// looser than parent precedence or violates associativity, and separates adjacent tokens safely
/// so `parse_str(unparse(ast)) == Some(ast)`.
#[must_use]
pub fn unparse_ast(g: &CoreGrammar, ast: &Val) -> Option<String> {
    let start_nt = g.nonterms.first()?;
    let nt_map: BTreeMap<&str, &CoreNonTerm> =
        g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut toks = Vec::new();
    let mut active_pt = Vec::new();
    unparse_nt(g, &nt_map, start_nt, ast, None, 0, &mut active_pt, &mut toks)?;
    Some(join_tokens_safely(g, &toks))
}

#[derive(Clone, Copy)]
struct ParentPrec {
    level: usize,
    assoc: Assoc,
    is_right_child: bool,
}

/// Finds grouping bracket delimiters `open e close <-> e;` reachable from `nt` either directly
/// or through single-item pass-through nonterminals (e.g. `Expr -> Atom -> "(" Expr ")"`).
fn grammar_item_subsumes(
    a: &GrammarItem,
    b: &GrammarItem,
    child_nt: &str,
    parent_nt: &str,
) -> bool {
    fn single_nt<'a>(item: &'a GrammarItem, owner: &'a str) -> Option<&'a str> {
        match item {
            GrammarItem::NonTerm(_) => Some(owner),
            GrammarItem::TypedNonTerm {
                nonterm,
                repeat: GrammarRepeat::One,
                args,
                ..
            } if args.is_empty() => Some(nonterm.as_str()),
            _ => None,
        }
    }
    if let (Some(na), Some(nb)) = (single_nt(a, child_nt), single_nt(b, parent_nt)) {
        return na == nb || (na == child_nt && nb == parent_nt);
    }
    match (a, b) {
        (GrammarItem::Lit(x), GrammarItem::Lit(y)) => x == y,
        (GrammarItem::TokCap { tok_name: tx, .. }, GrammarItem::TokCap { tok_name: ty, .. }) => {
            tx == ty
        }
        (
            GrammarItem::TokVariant {
                enum_name: ea,
                variant: va,
                ..
            },
            GrammarItem::TokVariant {
                enum_name: eb,
                variant: vb,
                ..
            },
        ) => ea == eb && va == vb,
        (
            GrammarItem::TypedNonTerm {
                nonterm: nx,
                repeat: rx,
                args: ax,
                ..
            },
            GrammarItem::TypedNonTerm {
                nonterm: ny,
                repeat: ry,
                args: ay,
                ..
            },
        ) => rx == ry && ax == ay && (nx == ny || (nx == child_nt && ny == parent_nt)),
        _ => false,
    }
}

fn capture_slot(items: &[GrammarItem], var: &str) -> Option<(usize, usize)> {
    for (idx, item) in items.iter().enumerate() {
        match item {
            GrammarItem::TokCap { var: v, .. }
            | GrammarItem::ByteRead { var: v, .. }
            | GrammarItem::NonTerm(v)
            | GrammarItem::TypedNonTerm { var: v, .. } => {
                if v == var {
                    return Some((idx, 0));
                }
            }
            GrammarItem::TokVariant { vars, .. } => {
                if let Some(sub_idx) = vars.iter().position(|v| v == var) {
                    return Some((idx, sub_idx));
                }
            }
            GrammarItem::Lit(_) => {}
        }
    }
    None
}

fn grammar_rhs_subsumes(child_rule: &CoreGrammarRule, parent_rule: &CoreGrammarRule) -> bool {
    match (&child_rule.rhs, &parent_rule.rhs) {
        (
            GrammarRhs::UnitCtor {
                enum_name: ea,
                variant: va,
            },
            GrammarRhs::UnitCtor {
                enum_name: eb,
                variant: vb,
            },
        ) => ea == eb && va == vb,
        (
            GrammarRhs::Ctor {
                enum_name: ea,
                variant: va,
                args: aa,
            },
            GrammarRhs::Ctor {
                enum_name: eb,
                variant: vb,
                args: ab,
            },
        ) => {
            ea == eb
                && va == vb
                && aa.len() == ab.len()
                && aa.iter().zip(ab).all(|(va_n, vb_n)| {
                    let sa = capture_slot(&child_rule.items, va_n);
                    sa.is_some() && sa == capture_slot(&parent_rule.items, vb_n)
                })
        }
        (GrammarRhs::BracketVar(va), GrammarRhs::BracketVar(vb)) => {
            let sa = capture_slot(&child_rule.items, va);
            sa.is_some() && sa == capture_slot(&parent_rule.items, vb)
        }
        _ => false,
    }
}

/// Whether the unparameterized nonterminal in `b` structurally subsumes the one in `a`, under the
/// same repetition.
fn nested_nt_subsumes(
    g: &CoreGrammar,
    a: &GrammarItem,
    b: &GrammarItem,
    active: &mut BTreeSet<(String, String)>,
    memo: &mut BTreeMap<(String, String), bool>,
) -> bool {
    let (
        GrammarItem::TypedNonTerm {
            nonterm: narrow,
            repeat: narrow_repeat,
            args: narrow_args,
            ..
        },
        GrammarItem::TypedNonTerm {
            nonterm: wide,
            repeat: wide_repeat,
            args: wide_args,
            ..
        },
    ) = (a, b)
    else {
        return false;
    };
    let find = |name: &str| g.nonterms.iter().find(|n| n.name == name);
    narrow_repeat == wide_repeat
        && narrow_args.is_empty()
        && wide_args.is_empty()
        && matches!((find(wide), find(narrow)), (Some(wide), Some(narrow))
            if nt_structurally_subsumes(g, wide, narrow, active, memo))
}

/// Structural subsumption check: returns `true` iff every rule of `sub` (including
/// `BracketVar` pass-throughs) is structurally producible by `sup` with identical RHS
/// (including exact capture-variable slot mapping), compatible items (modulo `sub -> sup`
/// self-substitution), non-stronger guards, and non-weaker precedence/assoc.
#[must_use]
fn nt_structurally_subsumes(
    g: &CoreGrammar,
    sup: &CoreNonTerm,
    sub: &CoreNonTerm,
    active: &mut BTreeSet<(String, String)>,
    memo: &mut BTreeMap<(String, String), bool>,
) -> bool {
    if sup.name == sub.name {
        return true;
    }
    if sup.ast_ty != sub.ast_ty {
        return false;
    }
    let key = (sup.name.clone(), sub.name.clone());
    if let Some(&cached) = memo.get(&key) {
        return cached;
    }
    if !active.insert(key.clone()) {
        return false;
    }
    let res = nt_structurally_subsumes_inner(g, sup, sub, active, memo);
    active.remove(&key);
    memo.insert(key, res);
    res
}

fn nt_structurally_subsumes_inner(
    g: &CoreGrammar,
    sup: &CoreNonTerm,
    sub: &CoreNonTerm,
    active: &mut BTreeSet<(String, String)>,
    memo: &mut BTreeMap<(String, String), bool>,
) -> bool {
    // Direct pass-through `x:sub <-> x` in `sup` guarantees L(sub) ⊆ L(sup).
    if sup.rules.iter().any(|r| {
        r.guard.is_none()
            && matches!(&r.rhs, GrammarRhs::BracketVar(_))
            && matches!(
                r.items.as_slice(),
                [GrammarItem::TypedNonTerm {
                    nonterm,
                    repeat: GrammarRepeat::One,
                    args,
                    ..
                }] if args.is_empty() && nonterm == &sub.name
            )
    }) {
        return true;
    }

    let mut prec_pairs: Vec<(usize, usize)> = Vec::new();
    for r_sub in &sub.rules {
        // If `sub` has a single-item pass-through `x:Inner <-> x`, verify `sup` also subsumes `Inner`
        // (or contains a matching rule directly).
        if let GrammarRhs::BracketVar(_) = &r_sub.rhs
            && let [
                GrammarItem::TypedNonTerm {
                    nonterm,
                    repeat: GrammarRepeat::One,
                    args,
                    ..
                },
            ] = r_sub.items.as_slice()
            && args.is_empty()
            && let Some(inner) = g.nonterms.iter().find(|n| n.name == *nonterm)
            && nt_structurally_subsumes(g, sup, inner, active, memo)
        {
            continue;
        }
        let Some(r_sup) = sup.rules.iter().find(|r_sup| {
            (r_sup.guard.is_none() || r_sub.guard == r_sup.guard)
                && grammar_rhs_subsumes(r_sub, r_sup)
                && r_sub.items.len() == r_sup.items.len()
                && r_sub
                    .items
                    .iter()
                    .zip(&r_sup.items)
                    .all(|(ia, ib)| {
                        grammar_item_subsumes(ia, ib, &sub.name, &sup.name)
                            || nested_nt_subsumes(g, ia, ib, active, memo)
                    })
                && ((r_sub.level == 0 && r_sup.level == 0)
                    || (r_sub.level > 0 && r_sup.level > 0 && r_sup.assoc == r_sub.assoc))
        }) else {
            return false;
        };
        if r_sub.level > 0 {
            prec_pairs.push((r_sub.level, r_sup.level));
        }
    }
    // Precedence levels in `sup` must preserve the exact relative ordering of `sub`.
    for &(sa, pa) in &prec_pairs {
        for &(sb, pb) in &prec_pairs {
            if sa.cmp(&sb) != pa.cmp(&pb) {
                return false;
            }
        }
    }
    !sub.rules.is_empty()
}

/// Finds a grouping bracket pair `(open, close)` reachable from `nt` (for example `"("` / `")"`).
#[must_use]
pub fn find_bracket_delims<'a>(
    g: &'a CoreGrammar,
    nt: &'a CoreNonTerm,
) -> Option<(&'a str, &'a str)> {
    fn search<'a>(
        g: &'a CoreGrammar,
        cur: &'a CoreNonTerm,
        target: &'a CoreNonTerm,
        visited: &mut BTreeSet<&'a str>,
    ) -> Option<(&'a str, &'a str)> {
        if !visited.insert(cur.name.as_str()) {
            return None;
        }
        for r in &cur.rules {
            if let GrammarRhs::BracketVar(_) = &r.rhs
                && let [GrammarItem::Lit(open), mid, GrammarItem::Lit(close)] = r.items.as_slice()
            {
                let matches_target = match mid {
                    GrammarItem::NonTerm(_) => cur.name == target.name,
                    GrammarItem::TypedNonTerm {
                        nonterm,
                        repeat: GrammarRepeat::One,
                        ..
                    } => {
                        nonterm == &target.name
                            || g.nonterms
                                .iter()
                                .find(|candidate| candidate.name == *nonterm)
                                .is_some_and(|candidate| {
                                    let mut active = BTreeSet::new();
                                    let mut memo = BTreeMap::new();
                                    nt_structurally_subsumes(
                                        g,
                                        candidate,
                                        target,
                                        &mut active,
                                        &mut memo,
                                    )
                                })
                    }
                    _ => false,
                };
                if matches_target {
                    return Some((open.as_str(), close.as_str()));
                }
            }
        }
        for r in &cur.rules {
            if let GrammarRhs::BracketVar(_) = &r.rhs
                && let [
                    GrammarItem::TypedNonTerm {
                        nonterm,
                        repeat: GrammarRepeat::One,
                        ..
                    },
                ] = r.items.as_slice()
                && let Some(sub) = g.nonterms.iter().find(|candidate| candidate.name == *nonterm)
                && let Some(delims) = search(g, sub, target, visited)
            {
                return Some(delims);
            }
        }
        None
    }
    let mut visited = BTreeSet::new();
    search(g, nt, nt, &mut visited)
}

fn needs_parens(rule: &CoreGrammarRule, parent: Option<ParentPrec>) -> bool {
    let Some(p) = parent else {
        return false;
    };
    if rule.level == 0 || p.level == 0 {
        return false;
    }
    // Lower level number = tighter binding (`1` tightest .. `N` loosest).
    if rule.level > p.level {
        return true;
    }
    if rule.level == p.level {
        match p.assoc {
            Assoc::Left => p.is_right_child,
            Assoc::Right => !p.is_right_child,
            Assoc::NonAssoc => true,
        }
    } else {
        false
    }
}

const MAX_UNPARSE_DEPTH: usize = 256;

#[expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "recursive precedence-aware AST-to-token unparser across all EBNF forms with cycle guard"
)]
fn unparse_nt<'a>(
    g: &CoreGrammar,
    nt_map: &BTreeMap<&'a str, &'a CoreNonTerm>,
    nt: &'a CoreNonTerm,
    val: &Val,
    parent: Option<ParentPrec>,
    depth: usize,
    active_pass_through: &mut Vec<&'a str>,
    out: &mut Vec<String>,
) -> Option<()> {
    if depth >= MAX_UNPARSE_DEPTH {
        return None;
    }
    // 1. Try direct constructor rules (`Ctor` / `UnitCtor`) in this nonterminal first.
    for rule in &nt.rules {
        let bindings = match (&rule.rhs, val) {
            (GrammarRhs::UnitCtor { enum_name, variant }, Val::Ctor(cv))
                if &cv.enum_name == enum_name && &cv.variant == variant && cv.args.is_empty() =>
            {
                BTreeMap::new()
            }
            (
                GrammarRhs::Ctor {
                    enum_name,
                    variant,
                    args,
                },
                Val::Ctor(cv),
            ) if &cv.enum_name == enum_name && &cv.variant == variant && args.len() == cv.args.len() => {
                let vargs = &cv.args;
                let mut map = BTreeMap::new();
                for (aname, aval) in args.iter().zip(vargs.iter()) {
                    map.insert(aname.as_str(), aval);
                }
                map
            }
            _ => continue,
        };

        let mut trial = Vec::new();
        let wrap = needs_parens(rule, parent);
        let delims = if wrap {
            find_bracket_delims(g, nt)
        } else {
            None
        };
        if let Some((open, _)) = delims {
            trial.push(open.to_owned());
        }

        let mut ok = true;
        let nt_positions: Vec<usize> = rule
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, it)| match it {
                GrammarItem::NonTerm(_) => Some(i),
                GrammarItem::TypedNonTerm {
                    nonterm,
                    repeat: GrammarRepeat::One,
                    ..
                } if nonterm == &nt.name => Some(i),
                _ => None,
            })
            .collect();
        let first_nt_pos = nt_positions.first().copied();

        for (idx, item) in rule.items.iter().enumerate() {
            match item {
                GrammarItem::Lit(lit) => trial.push(lit.clone()),
                GrammarItem::TokCap { tok_name, var } => {
                    let Some(&arg_val) = bindings.get(var.as_str()) else {
                        ok = false;
                        break;
                    };
                    let Some(txt) = unparse_token_val(g, tok_name, arg_val) else {
                        ok = false;
                        break;
                    };
                    trial.push(txt);
                }
                GrammarItem::NonTerm(var) => {
                    let Some(&arg_val) = bindings.get(var.as_str()) else {
                        ok = false;
                        break;
                    };
                    let is_right = first_nt_pos.is_some_and(|fp| idx > fp);
                    let child_parent = if rule.level > 0 {
                        Some(ParentPrec {
                            level: rule.level,
                            assoc: rule.assoc,
                            is_right_child: is_right,
                        })
                    } else {
                        None
                    };
                    let mut child_pt = Vec::new();
                    if unparse_nt(
                        g,
                        nt_map,
                        nt,
                        arg_val,
                        child_parent,
                        depth + 1,
                        &mut child_pt,
                        &mut trial,
                    )
                    .is_none()
                    {
                        ok = false;
                        break;
                    }
                }
                GrammarItem::TypedNonTerm {
                    var,
                    nonterm,
                    repeat,
                    ..
                } => {
                    let Some(&arg_val) = bindings.get(var.as_str()) else {
                        ok = false;
                        break;
                    };
                    let mut child_pt = Vec::new();
                    if matches!(repeat, GrammarRepeat::One) && nonterm == &nt.name {
                        let is_right = first_nt_pos.is_some_and(|fp| idx > fp);
                        let child_parent = if rule.level > 0 {
                            Some(ParentPrec {
                                level: rule.level,
                                assoc: rule.assoc,
                                is_right_child: is_right,
                            })
                        } else {
                            None
                        };
                        if unparse_nt(
                            g,
                            nt_map,
                            nt,
                            arg_val,
                            child_parent,
                            depth + 1,
                            &mut child_pt,
                            &mut trial,
                        )
                        .is_none()
                        {
                            ok = false;
                            break;
                        }
                    } else if unparse_typed_item(
                        g,
                        nt_map,
                        nonterm,
                        repeat,
                        arg_val,
                        depth + 1,
                        &mut child_pt,
                        &mut trial,
                    )
                    .is_none()
                    {
                        ok = false;
                        break;
                    }
                }
                GrammarItem::TokVariant { .. } | GrammarItem::ByteRead { .. } => {
                    ok = false;
                    break;
                }
            }
        }

        if ok {
            if let Some((_, close)) = delims {
                trial.push(close.to_owned());
            }
            out.extend(trial);
            return Some(());
        }
    }

    // 2. Try pass-through wrapper rules (`x:SubNt <-> x;` or `"(" e ")" <-> e;` / `"else" e:If <-> e;`)
    //    guarded against mutual pass-through cycles (`A <-> B <-> A`, `GGEN-1`).
    if active_pass_through.contains(&nt.name.as_str()) {
        return None;
    }
    active_pass_through.push(nt.name.as_str());
    let mut found = None;
    for rule in &nt.rules {
        let GrammarRhs::BracketVar(bvar) = &rule.rhs else {
            continue;
        };
        // Skip self-recursive grouping brackets like `"(" e ")" <-> e;` to prevent infinite loops!
        if rule.items.iter().any(|it| {
            matches!(it, GrammarItem::NonTerm(v) if v == bvar)
                || matches!(
                    it,
                    GrammarItem::TypedNonTerm {
                        var,
                        nonterm,
                        repeat: GrammarRepeat::One,
                        ..
                    } if var == bvar && nonterm == &nt.name
                )
        }) {
            continue;
        }
        let mut trial = Vec::new();
        let mut ok = true;
        for item in &rule.items {
            match item {
                GrammarItem::Lit(lit) => trial.push(lit.clone()),
                GrammarItem::TokCap { tok_name, var } if var == bvar => {
                    let Some(txt) = unparse_token_val(g, tok_name, val) else {
                        ok = false;
                        break;
                    };
                    trial.push(txt);
                }
                GrammarItem::TypedNonTerm {
                    var,
                    nonterm,
                    repeat,
                    ..
                } if var == bvar => {
                    if unparse_typed_item(
                        g,
                        nt_map,
                        nonterm,
                        repeat,
                        val,
                        depth + 1,
                        active_pass_through,
                        &mut trial,
                    )
                    .is_none()
                    {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            out.extend(trial);
            found = Some(());
            break;
        }
    }
    active_pass_through.pop();
    found
}

#[expect(clippy::too_many_arguments, reason = "internal recursive EBNF unparse helper")]
fn unparse_typed_item<'a>(
    g: &CoreGrammar,
    nt_map: &BTreeMap<&'a str, &'a CoreNonTerm>,
    target: &str,
    repeat: &GrammarRepeat,
    val: &Val,
    depth: usize,
    active_pass_through: &mut Vec<&'a str>,
    out: &mut Vec<String>,
) -> Option<()> {
    let mut emit_single = |v: &Val, dst: &mut Vec<String>| -> Option<()> {
        if let Some(&sub_nt) = nt_map.get(target) {
            unparse_nt(g, nt_map, sub_nt, v, None, depth, active_pass_through, dst)
        } else {
            let txt = unparse_token_val(g, target, v)?;
            dst.push(txt);
            Some(())
        }
    };

    match repeat {
        GrammarRepeat::One => emit_single(val, out),
        GrammarRepeat::Opt => match val {
            Val::None => Some(()),
            Val::Some(inner) => emit_single(inner, out),
            _ => None,
        },
        GrammarRepeat::Many0 => {
            let Val::List(xs) = val else {
                return None;
            };
            for x in xs {
                emit_single(x, out)?;
            }
            Some(())
        }
        GrammarRepeat::Many1 => {
            let Val::List(xs) = val else {
                return None;
            };
            if xs.is_empty() {
                return None;
            }
            for x in xs {
                emit_single(x, out)?;
            }
            Some(())
        }
        // Trailing-separator lists unparse canonically, without the optional trailing `sep`.
        GrammarRepeat::Sep0(sep) | GrammarRepeat::Sep0Trailing(sep) => {
            let Val::List(xs) = val else {
                return None;
            };
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(sep.clone());
                }
                emit_single(x, out)?;
            }
            Some(())
        }
        GrammarRepeat::Sep1(sep) | GrammarRepeat::Sep1Trailing(sep) => {
            let Val::List(xs) = val else {
                return None;
            };
            if xs.is_empty() {
                return None;
            }
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(sep.clone());
                }
                emit_single(x, out)?;
            }
            Some(())
        }
    }
}

/// One `(prefix, uppercase)` hex formatting candidate accepted by a token's [`TokenDfa`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HexCandidate {
    /// Hex prefix accepted by the DFA (`"0x"` or `"0X"`).
    pub prefix: &'static str,
    /// Emit uppercase hex digits (`A`–`F`) when `true`, lowercase (`a`–`f`) when `false`.
    pub uppercase: bool,
}

/// Canonical hex-formatting parameters derived directly from a token's compiled [`TokenDfa`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HexTokenFormat {
    /// Ordered reachable `(prefix, uppercase)` candidates for non-negative values.
    pub pos_candidates: Vec<HexCandidate>,
    /// Ordered reachable `(prefix, uppercase)` candidates for negative values (after leading `'-'`).
    pub neg_candidates: Vec<HexCandidate>,
    /// Upper bound on leading-zero padding search (bounded by `dfa.states.len()`).
    pub max_pad: usize,
    /// Whether the DFA also accepts decimal syntax (positive or negative) as a fallback when no
    /// hex candidate accepts a value (e.g. `0x[0-9a-f]+|-[0-9]+` on `-5`).
    pub decimal_fallback: bool,
}

fn dfa_accepts_nonempty_alphabet(
    dfa: &crate::lang::grammar_lr::TokenDfa,
    start: u32,
    alphabet: &[u8],
) -> Option<usize> {
    if dfa.states.is_empty() {
        return None;
    }
    let mut visited = vec![false; dfa.states.len()];
    let mut queue = std::collections::VecDeque::new();
    for &b in alphabet {
        if let Some(next) = dfa.step(start, b) {
            let idx = next as usize;
            if idx < dfa.states.len() && !visited[idx] {
                visited[idx] = true;
                if dfa.states[idx].accept {
                    return Some(1);
                }
                queue.push_back((next, 1usize));
            }
        }
    }
    while let Some((st, dist)) = queue.pop_front() {
        for &b in alphabet {
            if let Some(next) = dfa.step(st, b) {
                let idx = next as usize;
                if idx < dfa.states.len() && !visited[idx] {
                    visited[idx] = true;
                    if dfa.states[idx].accept {
                        return Some(dist + 1);
                    }
                    queue.push_back((next, dist + 1));
                }
            }
        }
    }
    None
}

/// Returns `true` iff `dfa` has an accepting path from `start` over `alphabet` that traverses at
/// least one byte in `required` (distinguishes `0x[0-9][0-9A-F]{3}` from lowercase hex).
fn dfa_accepts_with_required_byte(
    dfa: &crate::lang::grammar_lr::TokenDfa,
    start: u32,
    alphabet: &[u8],
    required: &[u8],
) -> bool {
    if dfa.states.is_empty() {
        return false;
    }
    let n = dfa.states.len();
    let mut visited = vec![[false; 2]; n];
    let mut queue = std::collections::VecDeque::new();
    for &b in alphabet {
        if let Some(next) = dfa.step(start, b) {
            let idx = next as usize;
            let seen_req = usize::from(required.contains(&b));
            if idx < n && !visited[idx][seen_req] {
                visited[idx][seen_req] = true;
                if seen_req == 1 && dfa.states[idx].accept {
                    return true;
                }
                queue.push_back((next, seen_req));
            }
        }
    }
    while let Some((st, seen_req)) = queue.pop_front() {
        for &b in alphabet {
            if let Some(next) = dfa.step(st, b) {
                let idx = next as usize;
                let next_req = seen_req | usize::from(required.contains(&b));
                if idx < n && !visited[idx][next_req] {
                    visited[idx][next_req] = true;
                    if next_req == 1 && dfa.states[idx].accept {
                        return true;
                    }
                    queue.push_back((next, next_req));
                }
            }
        }
    }
    false
}

/// Inspects `spec`'s compiled [`TokenDfa`] to determine whether it represents a hexadecimal
/// numeric token (and its exact per-sign `(prefix, uppercase)` candidates, padding bound, and
/// decimal fallback eligibility).
#[must_use]
pub fn detect_hex_token_format(
    g: &CoreGrammar,
    spec: &crate::lang::core_ir::CoreTokenSpec,
) -> Option<HexTokenFormat> {
    let owned_dfa;
    let dfa = if let Some(d) = g.token_dfas.get(&spec.name) {
        d
    } else {
        owned_dfa = crate::lang::grammar_lr::compile_token_dfa(&spec.pattern).ok()?;
        &owned_dfa
    };
    let pos_decimal = dfa_accepts_nonempty_alphabet(dfa, dfa.start, b"0123456789").is_some();
    if spec.scope != "hex" && pos_decimal {
        return None;
    }
    let neg_decimal = dfa
        .step(dfa.start, b'-')
        .is_some_and(|s_neg| dfa_accepts_nonempty_alphabet(dfa, s_neg, b"0123456789").is_some());
    let collect_candidates = |start: u32| -> Vec<HexCandidate> {
        let mut out = Vec::new();
        for (prefix, x_byte) in [("0x", b'x'), ("0X", b'X')] {
            let Some(s0) = dfa.step(start, b'0') else {
                continue;
            };
            let Some(sx) = dfa.step(s0, x_byte) else {
                continue;
            };
            let has_lower_letters =
                dfa_accepts_with_required_byte(dfa, sx, b"0123456789abcdef", b"abcdef");
            let has_upper_letters =
                dfa_accepts_with_required_byte(dfa, sx, b"0123456789ABCDEF", b"ABCDEF");
            let has_digits_only = dfa_accepts_nonempty_alphabet(dfa, sx, b"0123456789").is_some();
            if has_lower_letters || (!has_upper_letters && has_digits_only) {
                out.push(HexCandidate {
                    prefix,
                    uppercase: false,
                });
            }
            if has_upper_letters {
                out.push(HexCandidate {
                    prefix,
                    uppercase: true,
                });
            }
        }
        out
    };
    let pos_candidates = collect_candidates(dfa.start);
    let neg_candidates = dfa
        .step(dfa.start, b'-')
        .map(collect_candidates)
        .unwrap_or_default();
    if pos_candidates.is_empty() && neg_candidates.is_empty() {
        return None;
    }
    Some(HexTokenFormat {
        pos_candidates,
        neg_candidates,
        max_pad: dfa.states.len(),
        decimal_fallback: pos_decimal || neg_decimal,
    })
}

/// Returns `true` when `spec` represents a hexadecimal numeric token (via `#[highlight(hex)]`
/// or DFA acceptance of a hex token while rejecting pure decimal tokens).
#[must_use]
pub fn is_hex_token_spec(g: &CoreGrammar, spec: &crate::lang::core_ir::CoreTokenSpec) -> bool {
    detect_hex_token_format(g, spec).is_some()
}

/// Formats unsigned lowercase hex digits `raw_lower` according to `cand` with `pad_zeros` leading
/// zeros, applying uppercase when required and optionally prefixing `'-'`.
#[must_use]
pub fn format_hex_digits(
    raw_lower: &str,
    neg: bool,
    cand: HexCandidate,
    pad_zeros: usize,
) -> String {
    let sign = if neg { "-" } else { "" };
    let mut out =
        String::with_capacity(sign.len() + cand.prefix.len() + pad_zeros + raw_lower.len());
    out.push_str(sign);
    out.push_str(cand.prefix);
    for _ in 0..pad_zeros {
        out.push('0');
    }
    if cand.uppercase {
        out.push_str(&raw_lower.to_ascii_uppercase());
    } else {
        out.push_str(raw_lower);
    }
    out
}

/// Validates that formatted token text `s` is accepted by `tok_name`'s compiled DFA in `g`.
fn token_text_matches_dfa(
    g: &CoreGrammar,
    spec: Option<&crate::lang::core_ir::CoreTokenSpec>,
    tok_name: &str,
    s: &str,
) -> bool {
    if let Some(dfa) = g.token_dfas.get(tok_name) {
        dfa.matches_exact(s)
    } else if let Some(sp) = spec {
        crate::lang::grammar_lr::token_matches_spec(sp, s)
    } else {
        true
    }
}

/// Formats a typed [`Val`] for token `tok_name` in `g`, shared across `cst`, `grammar_ddg`, and
/// codec verification.
#[must_use]
pub fn unparse_token_val(g: &CoreGrammar, tok_name: &str, val: &Val) -> Option<String> {
    let spec = g.tokens.iter().find(|t| t.name == tok_name);
    let hex_fmt = spec.and_then(|s| detect_hex_token_format(g, s));
    let finish_hex =
        |raw_lower: String, neg: bool, fmt: &HexTokenFormat, dec_fallback: Option<String>| -> Option<String> {
            let candidates = if neg {
                &fmt.neg_candidates
            } else {
                &fmt.pos_candidates
            };
            // DFA-native multi-candidate + minimal leading-zero padding search: tries each
            // reachable `(prefix, uppercase)` candidate with `0..=max_pad` leading zeros, then
            // falls back to decimal if the DFA also accepts decimal syntax.
            for &cand in candidates {
                for extra in 0..=fmt.max_pad {
                    let s = format_hex_digits(&raw_lower, neg, cand, extra);
                    if token_text_matches_dfa(g, spec, tok_name, &s) {
                        return Some(s);
                    }
                }
            }
            if fmt.decimal_fallback
                && let Some(dec) = dec_fallback
                && token_text_matches_dfa(g, spec, tok_name, &dec)
            {
                return Some(dec);
            }
            None
        };
    let formatted = match (val, hex_fmt.as_ref()) {
        (Val::Z(n), Some(fmt)) => {
            let neg = n.negative();
            let raw = if neg {
                format!("{:x}", -n.clone())
            } else {
                format!("{n:x}")
            };
            let dec = fmt.decimal_fallback.then(|| n.to_string());
            return finish_hex(raw, neg, fmt, dec);
        }
        (Val::Z(n), None) => n.to_string(),
        (Val::Int(_, n), Some(fmt)) => {
            let neg = *n < 0;
            let raw = format!("{:x}", n.unsigned_abs());
            let dec = fmt.decimal_fallback.then(|| n.to_string());
            return finish_hex(raw, neg, fmt, dec);
        }
        (Val::Int(_, n), None) => n.to_string(),
        (Val::U256(u), Some(fmt)) => {
            let [l0, l1, l2, l3] = u.0;
            let raw = if l3 != 0 {
                format!("{l3:x}{l2:016x}{l1:016x}{l0:016x}")
            } else if l2 != 0 {
                format!("{l2:x}{l1:016x}{l0:016x}")
            } else if l1 != 0 {
                format!("{l1:x}{l0:016x}")
            } else {
                format!("{l0:x}")
            };
            let dec = fmt.decimal_fallback.then(|| u.to_string());
            return finish_hex(raw, false, fmt, dec);
        }
        (Val::U256(u), None) => u.to_string(),
        (Val::Bool(b), _) => (if *b { "true" } else { "false" }).to_owned(),
        (Val::Str(s), _) => String::clone(s),
        _ => return None,
    };
    if !token_text_matches_dfa(g, spec, tok_name, &formatted) {
        return None;
    }
    Some(formatted)
}

/// Single-source-of-truth literal classifier shared by `CoreEval`, `Native`, `Lean`, and
/// `ToolingLayer` (`GGEN-3` / `FMT-31b`): prevents keyword/operator/punctuation drift across
/// backends and includes EBNF `Sep0`/`Sep1` separators.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GrammarLiteralClasses {
    /// Identifier-shaped literals (e.g. `fn`, `u8`, `f32`).
    pub keywords: std::collections::BTreeSet<String>,
    /// Symbolic or multi-char operator literals (e.g. `+`, `->`, `::`).
    pub operators: std::collections::BTreeSet<String>,
    /// Single-character delimiter/separator punctuation literals (`( ) { } [ ] , ;`).
    pub punctuation: std::collections::BTreeSet<String>,
}

/// Classifies a single grammar literal string into `"punctuation"`, `"keyword"`, or `"operator"`.
#[must_use]
pub fn classify_grammar_literal(lit: &str) -> &'static str {
    if matches!(lit, "(" | ")" | "{" | "}" | "[" | "]" | "," | ";") {
        return "punctuation";
    }
    let bs = lit.as_bytes();
    if bs
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && bs.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return "keyword";
    }
    "operator"
}

impl GrammarLiteralClasses {
    /// Collects and classifies every literal across `g.nonterms` (including EBNF
    /// `Sep0`/`Sep1` separators).
    #[must_use]
    pub fn from_grammar(g: &CoreGrammar) -> Self {
        let mut out = Self::default();
        let mut insert_lit = |lit: &str| match classify_grammar_literal(lit) {
            "punctuation" => {
                out.punctuation.insert(lit.to_owned());
            }
            "keyword" => {
                out.keywords.insert(lit.to_owned());
            }
            _ => {
                out.operators.insert(lit.to_owned());
            }
        };
        for r in g.all_rules() {
            for it in &r.items {
                match it {
                    GrammarItem::Lit(lit) => insert_lit(lit),
                    GrammarItem::TypedNonTerm {
                        repeat:
                            GrammarRepeat::Sep0(sep)
                            | GrammarRepeat::Sep1(sep)
                            | GrammarRepeat::Sep0Trailing(sep)
                            | GrammarRepeat::Sep1Trailing(sep),
                        ..
                    } => insert_lit(sep),
                    _ => {}
                }
            }
        }
        out
    }

    /// Returns the literal highlight scope for `tok`, or `None` if `tok` is not a grammar literal.
    #[must_use]
    pub fn classify(&self, tok: &str) -> Option<&'static str> {
        if self.punctuation.contains(tok) {
            Some("punctuation")
        } else if self.keywords.contains(tok) {
            Some("keyword")
        } else if self.operators.contains(tok) {
            Some("operator")
        } else {
            None
        }
    }
}

/// Returns the preferred whitespace separator skipped by `g` (e.g. `" "`, `"\t"`, `"\n"`), or `""`
/// when `g` declares explicit `#[skip]` tokens none of which skip whitespace (matching `CoreEval`,
/// `cst_runtime`, `Native`, and `Lean`, where zero `#[skip]` tokens implicitly skip ASCII
/// whitespace).
#[must_use]
pub fn grammar_unparse_sep(g: &CoreGrammar) -> &'static str {
    if !g.tokens.iter().any(|t| t.is_skip) {
        return " ";
    }
    for candidate in [" ", "\t", "\n"] {
        for tok in &g.tokens {
            if !tok.is_skip {
                continue;
            }
            if let Some(dfa) = g.token_dfas.get(&tok.name) {
                if dfa.matches_exact(candidate) {
                    return candidate;
                }
            } else if crate::lang::grammar_lr::token_matches_spec(tok, candidate) {
                return candidate;
            }
        }
    }
    ""
}

/// Join emitted tokens with minimal spaces when the grammar skips whitespace, or directly when
/// the grammar is whitespace-free.
#[must_use]
pub fn join_tokens_safely(g: &CoreGrammar, toks: &[String]) -> String {
    let sep = grammar_unparse_sep(g);
    let mut out = String::new();
    let mut emitted = false;
    for tok in toks {
        if tok.is_empty() {
            continue;
        }
        if emitted && !sep.is_empty() {
            out.push_str(sep);
        }
        out.push_str(tok);
        emitted = true;
    }
    out
}

// ============================================================================
// Unified Green/Red CST, Context-Aware CPCT+ Error Recovery &
// Topiary-Style Generic DSL Formatting for Any `CoreGrammar`
// ============================================================================

/// Reserved [`SyntaxKind`] tags for [`CoreGrammar`] lossless Green/Red CSTs.
pub const GRAMMAR_ROOT_KIND: SyntaxKind = SyntaxKind(0);
/// Error-recovery wrapper node kind in [`CoreGrammar`] CSTs.
pub const GRAMMAR_ERROR_KIND: SyntaxKind = SyntaxKind(1);
/// Leaf token kind in [`CoreGrammar`] CSTs.
pub const GRAMMAR_TOKEN_KIND: SyntaxKind = SyntaxKind(2);
/// Synthetic EOF token kind carrying trailing file trivia in [`CoreGrammar`] CSTs.
pub const GRAMMAR_EOF_KIND: SyntaxKind = SyntaxKind(3);
/// Base offset added to CFG nonterminal indices (`4 + nt_idx`).
pub const GRAMMAR_NT_BASE: u16 = 4;

/// A single syntax error and minimal CPCT+ repair recorded during resilient LR parsing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrammarParseDiagnostic {
    /// Source span where the error occurred.
    pub span: NodeSpan,
    /// Human-readable diagnostic message.
    pub message: String,
    /// Human-readable description of the applied CPCT+ repair (`insert ...` / `delete ...`).
    pub repair: String,
}

/// EBNF repetition classification for a CFG production (eliminates impossible boolean combinations).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EbnfListKind {
    /// Regular non-repetition production.
    None,
    /// Unseparated repetition (`X*` / `X+`).
    Many,
    /// Separated repetition (`{E sep}*` / `{E sep}+`) carrying its literal separator.
    Sep(String),
    /// Separated repetition with one optional trailing separator (`{E sep?}*` / `{E sep?}+`)
    /// carrying its literal separator.
    SepTrailing(String),
}

/// Precedence operator arity classification for a CFG production.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum PrecArity {
    /// Not a ranked precedence operator.
    None,
    /// Ranked unary operator (`level > 0`, 1 non-literal operand).
    Unary,
    /// Ranked binary operator (`level > 0`, 2 non-literal operands).
    Binary,
}

/// Production-level metadata attached to each interior `SyntaxKind` (`GRAMMAR_NT_BASE + prod_idx`)
/// produced by [`parse_grammar_cst_resilient`], powering both Option D2 declarative `format { ... }`
/// formatting and generic 5-axis `hillclimb` completeness (`FMT-1`, `FMT-2`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GrammarProdMeta {
    /// Nonterminal name owning this production.
    pub nonterm: String,
    /// Stable production label (`Nt::Ctor` or `CfgProd::label`).
    pub label: String,
    /// Optional AST constructor (`Enum::Variant`) produced by this rule.
    pub ctor: Option<String>,
    /// Optional child binding names aligned 1:1 with `GreenNode::children`.
    pub child_bindings: Vec<Option<String>>,
    /// EBNF repetition classification (`None` / `Many` / `Sep(lit)` / `SepTrailing(lit)`).
    pub ebnf_list: EbnfListKind,
    /// Structural recursion classification (true iff EBNF list OR self-recursive list nonterminal).
    pub is_recursive_list: bool,
    /// Optional separator literal inferred from EBNF or recursive list structure.
    pub default_sep: Option<String>,
    /// Ranked operator precedence arity (`None` / `Unary` / `Binary`).
    pub prec_arity: PrecArity,
}

/// Output of resilient lossless CST parsing for any [`CoreGrammar`]
/// ([`parse_grammar_cst_resilient`]).
#[derive(Debug, Clone)]
pub struct GrammarCstResult {
    /// Flat index-based lossless CST arena (`arena.full_text() == src` unconditionally).
    pub arena: SyntaxArena,
    /// Reduced AST value when zero errors occurred (`Some` iff `diagnostics.is_empty()` and
    /// `build_ast` was requested).
    pub ast: Option<Val>,
    /// Exact diagnostics and CPCT+ repairs encountered during parsing.
    pub diagnostics: Vec<GrammarParseDiagnostic>,
    /// Rich per-production metadata indexed by `SyntaxKind.0 - GRAMMAR_NT_BASE`.
    pub prod_meta: Arc<Vec<GrammarProdMeta>>,
}

impl GrammarCstResult {
    /// Returns `true` when parsing succeeded with zero errors.
    #[must_use]
    pub const fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// Resolves a [`SyntaxKind`] back to its production metadata (when an interior production node).
    #[must_use]
    pub fn prod_info(&self, kind: SyntaxKind) -> Option<&GrammarProdMeta> {
        if kind.0 < GRAMMAR_NT_BASE {
            return None;
        }
        let idx = usize::from(kind.0 - GRAMMAR_NT_BASE);
        self.prod_meta.get(idx)
    }

    /// Resolves a [`SyntaxKind`] back to a display label.
    #[must_use]
    pub fn kind_name(&self, kind: SyntaxKind) -> String {
        match kind {
            GRAMMAR_ROOT_KIND => "Root".to_owned(),
            GRAMMAR_ERROR_KIND => "Error".to_owned(),
            GRAMMAR_TOKEN_KIND => "Token".to_owned(),
            GRAMMAR_EOF_KIND => "Eof".to_owned(),
            other => {
                let idx = usize::from(other.0.saturating_sub(GRAMMAR_NT_BASE));
                self.prod_meta
                    .get(idx)
                    .map_or_else(|| format!("NT#{idx}"), |m| m.nonterm.clone())
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CpctOp {
    Insert(usize),
    Delete,
}

fn cpct_op_tiebreak(op: &CpctOp) -> (u8, usize) {
    match *op {
        CpctOp::Insert(tid) => (1, tid),
        CpctOp::Delete => (2, usize::MAX),
    }
}

/// Maximum reduce steps one inserted terminal may trigger before it must shift.
const CPCT_INSERT_REDUCE_BUDGET: usize = 32;
/// Maximum CPCT+ repairs applied per parse; later errors fall through to sync recovery.
const MAX_CPCT_REPAIRS_PER_PARSE: usize = 64;

/// LR state stack operations shared by the CPCT+ search and the CST applier, so both execute an
/// insertion with exactly the driver's reduce-then-shift semantics.
trait LrStack {
    fn top(&self) -> usize;
    /// State exposed after popping `n` states, or `None` if fewer than `n + 1` remain.
    fn state_below(&self, n: usize) -> Option<usize>;
    /// Reduces by production `prod_idx` (`pop_n` RHS symbols) and pushes `goto_state`.
    fn reduce(&mut self, prod_idx: usize, pop_n: usize, goto_state: usize);
    /// Pushes the state reached by shifting the inserted terminal.
    fn shift(&mut self, state: usize);
}

/// Runs the reduce chain for lookahead `tid` and shifts it, exactly as the driver would.
///
/// Returns `false` (not insertable) on `Error`, `Accept`, a missing goto, stack underflow, or after
/// `budget` reduces without a shift. A reduce is only applied once its goto is known to exist.
fn apply_insert(rt: &CompiledGrammarRuntime, st: &mut impl LrStack, tid: usize, budget: usize) -> bool {
    for _ in 0..budget {
        match rt.action(st.top(), tid) {
            PackedAction::Shift(ns) => {
                st.shift(ns as usize);
                return true;
            }
            PackedAction::Reduce(p) => {
                let prod_idx = p as usize;
                let prod = &rt.table.cfg.prods[prod_idx];
                if matches!(prod.action, CfgAction::Accept) {
                    return false;
                }
                let pop_n = prod.rhs.len();
                let Some(below) = st.state_below(pop_n) else {
                    return false;
                };
                let Some(ns) = rt.goto(below, prod.lhs) else {
                    return false;
                };
                st.reduce(prod_idx, pop_n, ns);
            }
            PackedAction::Accept | PackedAction::Error => return false,
        }
    }
    false
}

/// End offset of the next deletable unit at or after `pos`: the token scanned in `state`, or a
/// single scalar when nothing scans there (so unscannable bytes are deletable at cost 1).
fn delete_extent(rt: &CompiledGrammarRuntime, state: usize, src: &str, pos: usize) -> Option<usize> {
    let start = rt.skip_trivia_fast(src, pos);
    match rt.scan_token_at(state, src, start) {
        Some((_, end)) if end > start => Some(end),
        _ if start < src.len() => Some(next_char_boundary(src, start)),
        _ => None,
    }
}

const CACTUS_NIL: u32 = u32::MAX;

/// Persistent parse stack shared by every CPCT+ search node: an immutable `base` (the driver's
/// stack) plus an arena of pushed states with parent links. A node's stack is an 8-byte
/// [`CactusRef`], so cloning is `O(1)` and popping is `O(|rhs|)`.
struct Cactus<'b> {
    base: &'b [usize],
    nodes: Vec<(usize, u32)>,
}

#[derive(Clone, Copy)]
struct CactusRef {
    base_len: u32,
    top: u32,
}

impl Cactus<'_> {
    fn top(&self, at: CactusRef) -> Option<usize> {
        if at.top == CACTUS_NIL {
            (at.base_len > 0).then(|| self.base[at.base_len as usize - 1])
        } else {
            Some(self.nodes[at.top as usize].0)
        }
    }

    fn pop(&self, mut at: CactusRef, n: usize) -> Option<CactusRef> {
        for _ in 0..n {
            if at.top == CACTUS_NIL {
                at.base_len = at.base_len.checked_sub(1)?;
            } else {
                at.top = self.nodes[at.top as usize].1;
            }
        }
        Some(at)
    }

    fn push(&mut self, at: CactusRef, state: usize) -> CactusRef {
        let idx = u32::try_from(self.nodes.len()).unwrap_or(CACTUS_NIL);
        self.nodes.push((state, at.top));
        CactusRef {
            base_len: at.base_len,
            top: idx,
        }
    }
}

struct CactusCursor<'a, 'b> {
    cactus: &'a mut Cactus<'b>,
    at: CactusRef,
}

impl LrStack for CactusCursor<'_, '_> {
    fn top(&self) -> usize {
        self.cactus.top(self.at).unwrap_or(0)
    }

    fn state_below(&self, n: usize) -> Option<usize> {
        let below = self.cactus.pop(self.at, n)?;
        self.cactus.top(below)
    }

    fn reduce(&mut self, _prod_idx: usize, pop_n: usize, goto_state: usize) {
        if let Some(below) = self.cactus.pop(self.at, pop_n) {
            self.at = self.cactus.push(below, goto_state);
        }
    }

    fn shift(&mut self, state: usize) {
        self.at = self.cactus.push(self.at, state);
    }
}

/// Bounded Diekmann & Tratt CPCT+ minimal-cost repair search over `(state_stack, byte_pos)` pairs
/// using the compiled dense runtime (cost <= 3, expanded nodes <= 500, cactus arena <= 64k).
///
/// Collects all valid candidates at the minimal repair cost and selects deterministically by:
/// 1. minimal repair cost,
/// 2. longest shift-validation horizon (up to 6 real tokens, with clean `Accept` ranked highest),
/// 3. `Insert` preferred over `Delete`,
/// 4. canonical terminal ID (`tid`) order.
#[expect(
    clippy::too_many_lines,
    reason = "bounded BFS CPCT+ repair search with deterministic minimal-cost ranking"
)]
fn find_cpct_repair(
    rt: &CompiledGrammarRuntime,
    state_stack: &[usize],
    src: &str,
    byte_pos: usize,
) -> Option<CpctOp> {
    const MAX_COST: usize = 3;
    const MAX_NODES: usize = 500;
    const MAX_ARENA: usize = 1 << 16;
    const VALIDATE_SHIFTS: usize = 3;
    const MAX_HORIZON: usize = 6;
    const ACCEPT_HORIZON: usize = MAX_HORIZON + 1;

    #[derive(Clone)]
    struct SearchNode {
        stack: CactusRef,
        pos: usize,
        cost: usize,
        first_op: Option<CpctOp>,
    }

    fn measure_shift_horizon(
        rt: &CompiledGrammarRuntime,
        cactus: &mut Cactus<'_>,
        stack: CactusRef,
        src: &str,
        mut pos: usize,
    ) -> Option<usize> {
        let saved_nodes = cactus.nodes.len();
        let mut cur = CactusCursor { cactus, at: stack };
        let mut shifts = 0usize;
        let mut steps = 0usize;
        let mut accepted = false;
        while shifts < MAX_HORIZON && steps < 128 {
            steps += 1;
            let state = cur.top();
            let Some((tid, _, next_pos)) = rt.scan_next_token_fast(state, src, pos) else {
                break;
            };
            match rt.action(state, tid) {
                PackedAction::Accept => {
                    accepted = true;
                    break;
                }
                PackedAction::Reduce(pidx) => {
                    let prod_idx = pidx as usize;
                    let prod = &rt.table.cfg.prods[prod_idx];
                    let pop_n = prod.rhs.len();
                    let Some(below) = cur.state_below(pop_n) else {
                        break;
                    };
                    if matches!(prod.action, CfgAction::Accept) {
                        accepted = true;
                        break;
                    }
                    let Some(ns) = rt.goto(below, prod.lhs) else {
                        break;
                    };
                    cur.reduce(prod_idx, pop_n, ns);
                }
                PackedAction::Shift(ns) => {
                    cur.shift(ns as usize);
                    pos = next_pos;
                    shifts += 1;
                }
                PackedAction::Error => break,
            }
        }
        cur.cactus.nodes.truncate(saved_nodes);
        if accepted {
            Some(ACCEPT_HORIZON)
        } else if shifts >= VALIDATE_SHIFTS {
            Some(shifts)
        } else {
            None
        }
    }

    let mut cactus = Cactus {
        base: state_stack,
        nodes: Vec::new(),
    };
    let root = CactusRef {
        base_len: u32::try_from(state_stack.len()).ok()?,
        top: CACTUS_NIL,
    };
    let mut queue = VecDeque::new();
    queue.push_back(SearchNode {
        stack: root,
        pos: byte_pos,
        cost: 0,
        first_op: None,
    });
    let mut expanded = 0usize;
    let mut best_cost: Option<usize> = None;
    let mut best_candidate: Option<(usize, CpctOp)> = None;

    while let Some(node) = queue.pop_front() {
        if best_cost.is_some_and(|bc| node.cost > bc) {
            break;
        }
        if expanded >= MAX_NODES || cactus.nodes.len() >= MAX_ARENA {
            break;
        }
        expanded += 1;
        if node.cost > 0
            && let Some(horizon) =
                measure_shift_horizon(rt, &mut cactus, node.stack, src, node.pos)
        {
            best_cost = Some(node.cost);
            if let Some(op) = node.first_op {
                let replace = match &best_candidate {
                    None => true,
                    Some((cur_h, cur_op)) => {
                        horizon > *cur_h
                            || (horizon == *cur_h && cpct_op_tiebreak(&op) < cpct_op_tiebreak(cur_op))
                    }
                };
                if replace {
                    best_candidate = Some((horizon, op));
                }
            }
            continue;
        }
        if best_cost.is_some() || node.cost >= MAX_COST {
            continue;
        }
        let Some(state) = cactus.top(node.stack) else {
            continue;
        };

        // 1. Insert any terminal with an action in `state` (reduce chain + shift, as the driver).
        for &tid in rt.table.actions[state].keys() {
            if matches!(rt.table.cfg.terms[tid], CfgTerm::Eof) {
                continue;
            }
            let mut cur = CactusCursor {
                cactus: &mut cactus,
                at: node.stack,
            };
            if apply_insert(rt, &mut cur, tid, CPCT_INSERT_REDUCE_BUDGET) {
                let stack = cur.at;
                queue.push_back(SearchNode {
                    stack,
                    pos: node.pos,
                    cost: node.cost + 1,
                    first_op: node.first_op.clone().or(Some(CpctOp::Insert(tid))),
                });
            }
        }

        // 2. Delete the next token, or one unscannable scalar, at `node.pos`.
        if let Some(next_pos) = delete_extent(rt, state, src, node.pos) {
            queue.push_back(SearchNode {
                stack: node.stack,
                pos: next_pos,
                cost: node.cost + 1,
                first_op: node.first_op.clone().or(Some(CpctOp::Delete)),
            });
        }
    }
    best_candidate.map(|(_, op)| op)
}

/// [`LrStack`] over the driver's `(state_stack, child_stack, arena)`, building one CST node per
/// reduction and an empty error node for the inserted terminal.
struct ArenaInsertStack<'a> {
    state_stack: &'a mut Vec<usize>,
    child_stack: &'a mut Vec<ArenaChild>,
    extras: &'a mut Vec<(usize, ArenaChild)>,
    reduce_buf: &'a mut Vec<ArenaChild>,
    arena: &'a mut SyntaxArena,
    at: usize,
}

impl LrStack for ArenaInsertStack<'_> {
    fn top(&self) -> usize {
        *self.state_stack.last().unwrap_or(&0)
    }

    fn state_below(&self, n: usize) -> Option<usize> {
        let len = self.state_stack.len();
        (len > n && self.child_stack.len() >= n).then(|| self.state_stack[len - 1 - n])
    }

    fn reduce(&mut self, prod_idx: usize, pop_n: usize, goto_state: usize) {
        let start_idx = self.child_stack.len() - pop_n;
        self.state_stack.truncate(self.state_stack.len() - pop_n);
        let prod_kind =
            SyntaxKind(GRAMMAR_NT_BASE.saturating_add(u16::try_from(prod_idx).unwrap_or(0)));
        let node_id = if self.extras.is_empty() {
            let nid = self
                .arena
                .push_node(prod_kind, &self.child_stack[start_idx..], self.at, false);
            self.child_stack.truncate(start_idx);
            nid
        } else {
            drain_arena_interleaved(self.child_stack, self.extras, start_idx, pop_n, self.reduce_buf);
            self.arena.push_node(prod_kind, self.reduce_buf.as_slice(), self.at, false)
        };
        self.state_stack.push(goto_state);
        self.child_stack.push(ArenaChild::node(node_id));
    }

    fn shift(&mut self, state: usize) {
        let ghost = self.arena.push_node(GRAMMAR_ERROR_KIND, &[], self.at, true);
        self.child_stack.push(ArenaChild::node(ghost));
        self.state_stack.push(state);
    }
}

fn reduce_cfg_action_val(action: &CfgAction, children: Vec<Val>) -> Option<Val> {
    match action {
        CfgAction::Accept | CfgAction::PassThrough => children.into_iter().next(),
        CfgAction::OptNone => Some(Val::None),
        CfgAction::OptSome => Some(Val::Some(Box::new(children.into_iter().next()?))),
        CfgAction::ListEmpty => Some(Val::List(super::val::ListVal::new())),
        CfgAction::ListSingle => Some(Val::List(vec![children.into_iter().next()?].into())),
        CfgAction::ListPush => {
            let mut it = children.into_iter();
            let Val::List(mut xs) = it.next()? else {
                return None;
            };
            xs.push(it.next()?);
            Some(Val::List(xs))
        }
        CfgAction::ListSepPush => {
            let mut it = children.into_iter();
            let Val::List(mut xs) = it.next()? else {
                return None;
            };
            let _sep = it.next()?;
            xs.push(it.next()?);
            Some(Val::List(xs))
        }
        CfgAction::UserRule { rhs, arg_slots } => match rhs {
            GrammarRhs::BracketVar(_) => children.get(*arg_slots.first()?).cloned(),
            GrammarRhs::UnitCtor { enum_name, variant } => {
                Some(Val::ctor(enum_name.clone(), variant.clone(), Vec::new()))
            }
            GrammarRhs::Ctor {
                enum_name, variant, ..
            } => {
                let mut args = Vec::with_capacity(arg_slots.len());
                for &slot in arg_slots {
                    args.push(children.get(slot)?.clone());
                }
                Some(Val::ctor(enum_name.clone(), variant.clone(), args))
            }
        },
    }
}

/// Parses `src` with `g` into the unified lossless Green/Red CST ([`GreenNode`]) with automatic
/// context-aware CPCT+ error recovery over `(lr_state, byte_offset)` pairs and strict LR stack
/// lockstep (`green_stack.len() + 1 == state_stack.len()`).
///
/// Guarantees `result.root.full_text() == src` unconditionally — even on broken/partial inputs.
#[must_use]
pub fn parse_grammar_cst_resilient(g: &CoreGrammar, src: &str) -> GrammarCstResult {
    parse_grammar_cst_with_options(g, src, true)
}

/// Parses `src` with `g` into the unified lossless Green/Red CST, optionally skipping [`Val`] AST
/// reduction (`build_ast = false`) for maximum clean-check throughput.
#[must_use]
pub fn parse_grammar_cst_with_options(
    g: &CoreGrammar,
    src: &str,
    build_ast: bool,
) -> GrammarCstResult {
    let rt = g.runtime_cache.runtime(g);
    parse_grammar_cst_with_runtime(&rt, src, build_ast)
}

/// Builds the [`CstTree`] that [`parse_cst_lr`] returns for `src`
/// from the compiled green-arena parse instead of a second LR driver.
///
/// Node IDs, spans, token trivia, the AST and `fired_productions`
/// replay the shift/reduce order of [`parse_cst_lr`]:
/// an LR parse reduces in tree post-order,
/// so a left-to-right post-order walk of the arena visits every shift and reduce in the same sequence.
/// Returns `None` whenever the green parse needed error recovery.
#[must_use]
pub fn cst_tree_from_green(g: &CoreGrammar, src: &str) -> Option<CstTree> {
    if g.scanner_machine().is_some()
        || g.is_data_dependent()
        || matches!(g.source_kind, GrammarSourceKind::Bytes)
    {
        return None;
    }
    let rt = g.runtime_cache.runtime(g);
    let parsed = parse_grammar_cst_with_runtime(&rt, src, false);
    if !parsed.is_ok() {
        return None;
    }
    let arena = &parsed.arena;
    let mut builder = GreenCstBuilder {
        g,
        table: rt.table.as_ref(),
        arena,
        src,
        tokens: Vec::new(),
        nodes: BTreeMap::new(),
        next_id: 1,
        fired_productions: Vec::new(),
        last_end: 0,
    };
    let roots: Vec<ArenaChild> = arena
        .node_children(arena.root)
        .iter()
        .copied()
        .filter(|c| c.as_token().is_none_or(|t| arena.token(t).kind != GRAMMAR_EOF_KIND))
        .collect();
    let (ast, rs, re, root_id) = builder.walk(&roots)?.into_iter().next()?;
    Some(CstTree {
        grammar: g.name.clone(),
        trailing_trivia: src.get(builder.last_end..)?.to_owned(),
        tokens: builder.tokens,
        root_span: NodeSpan::from_bytes(src, rs, re),
        ast,
        root_id,
        nodes: builder.nodes,
        fired_productions: builder.fired_productions,
    })
}

type BuiltCst = (Val, usize, usize, u64);

struct GreenCstBuilder<'a> {
    g: &'a CoreGrammar,
    table: &'a LrTable,
    arena: &'a SyntaxArena,
    src: &'a str,
    tokens: Vec<CstToken>,
    nodes: BTreeMap<u64, CstSpanNode>,
    next_id: u64,
    fired_productions: Vec<String>,
    last_end: usize,
}

enum GreenVisit {
    Enter(ArenaChild),
    Exit(NodeId, usize),
}

impl GreenCstBuilder<'_> {
    fn walk(&mut self, roots: &[ArenaChild]) -> Option<Vec<BuiltCst>> {
        let mut work: Vec<GreenVisit> = roots.iter().rev().copied().map(GreenVisit::Enter).collect();
        let mut built: Vec<BuiltCst> = Vec::new();
        while let Some(visit) = work.pop() {
            match visit {
                GreenVisit::Enter(child) => {
                    if let Some(tok) = child.as_token() {
                        built.push(self.shift(tok)?);
                    } else if let Some(node) = child.as_node() {
                        work.push(GreenVisit::Exit(node, built.len()));
                        work.extend(
                            self.arena
                                .node_children(node)
                                .iter()
                                .rev()
                                .copied()
                                .map(GreenVisit::Enter),
                        );
                    }
                }
                GreenVisit::Exit(node, base) => {
                    let kids = built.split_off(base);
                    built.push(self.reduce(node, kids)?);
                }
            }
        }
        Some(built)
    }

    fn fresh_node(
        &mut self,
        span: NodeSpan,
        children: Vec<u64>,
        fields: BTreeMap<String, u64>,
    ) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.nodes
            .insert(id, CstSpanNode::new(span, children, fields));
        id
    }

    fn shift(&mut self, tok: TokenId) -> Option<BuiltCst> {
        let arena = self.arena;
        let t = arena.token(tok);
        if t.kind != GRAMMAR_TOKEN_KIND {
            return None;
        }
        let start = t.text_start as usize;
        let end = start + t.text_len as usize;
        let text = self.src.get(start..end)?;
        let val = token_val_for_cst(self.g, self.table, usize::from(t.term_id), text)?;
        self.tokens.push(CstToken {
            leading_trivia: self.src.get(self.last_end..start)?.to_owned(),
            text: text.to_owned(),
            start,
            end,
        });
        self.last_end = end;
        let id = self.fresh_node(
            NodeSpan::from_bytes(self.src, start, end),
            Vec::new(),
            BTreeMap::new(),
        );
        Some((val, start, end, id))
    }

    fn reduce(&mut self, node: NodeId, kids: Vec<BuiltCst>) -> Option<BuiltCst> {
        let table = self.table;
        let prod_idx = usize::from(self.arena.node(node).kind.0.checked_sub(GRAMMAR_NT_BASE)?);
        let prod = table.cfg.prods.get(prod_idx)?;
        if kids.len() != prod.rhs.len() {
            return None;
        }
        let (span_start, span_end) = if let (Some(first), Some(last)) = (kids.first(), kids.last())
        {
            (first.1, last.2)
        } else {
            let p = try_skip_grammar_trivia_for_grammar(self.g, self.src, self.last_end).ok()?;
            (p, p)
        };
        let span = NodeSpan::from_bytes(self.src, span_start, span_end);
        let (val, children, fields) = match &prod.action {
            CfgAction::Accept => return None,
            CfgAction::PassThrough => {
                let (v, _, _, cid) = kids.into_iter().next()?;
                return Some((v, span_start, span_end, cid));
            }
            CfgAction::OptNone => (Val::None, Vec::new(), BTreeMap::new()),
            CfgAction::OptSome => {
                let (v, _, _, cid) = kids.into_iter().next()?;
                (Val::Some(Box::new(v)), vec![cid], BTreeMap::new())
            }
            CfgAction::ListEmpty => (
                Val::List(super::val::ListVal::new()),
                Vec::new(),
                BTreeMap::new(),
            ),
            CfgAction::ListSingle => {
                let (v, _, _, cid) = kids.into_iter().next()?;
                (Val::List(vec![v].into()), vec![cid], BTreeMap::new())
            }
            action @ (CfgAction::ListPush | CfgAction::ListSepPush) => {
                let mut it = kids.into_iter();
                let (Val::List(mut xs), _, _, list_id) = it.next()? else {
                    return None;
                };
                if matches!(action, CfgAction::ListSepPush) {
                    it.next()?;
                }
                let (el, _, _, el_id) = it.next()?;
                xs.push(el);
                let mut cids = self
                    .nodes
                    .get(&list_id)
                    .map(|n| n.child_slice().to_vec())
                    .unwrap_or_default();
                cids.push(el_id);
                (Val::List(xs), cids, BTreeMap::new())
            }
            CfgAction::UserRule { rhs, arg_slots } => {
                let reduced = match rhs {
                    GrammarRhs::BracketVar(_) => {
                        let (v, _, _, cid) = kids.get(*arg_slots.first()?)?.clone();
                        let (cids, flds) = self
                            .nodes
                            .get(&cid)
                            .map(|n| (n.child_slice().to_vec(), n.fields.clone()))
                            .unwrap_or_default();
                        (v, cids, flds)
                    }
                    GrammarRhs::UnitCtor { enum_name, variant } => (
                        Val::ctor(enum_name.clone(), variant.clone(), Vec::new()),
                        Vec::new(),
                        BTreeMap::new(),
                    ),
                    GrammarRhs::Ctor {
                        enum_name,
                        variant,
                        args: arg_names,
                    } => {
                        let mut args = Vec::with_capacity(arg_slots.len());
                        let mut cids = Vec::with_capacity(arg_slots.len());
                        let mut flds = BTreeMap::new();
                        for (idx, &slot) in arg_slots.iter().enumerate() {
                            let c = kids.get(slot)?;
                            args.push(c.0.clone());
                            cids.push(c.3);
                            if let Some(name) = arg_names.get(idx) {
                                flds.insert(name.clone(), c.3);
                            }
                        }
                        (
                            Val::ctor(enum_name.clone(), variant.clone(), args),
                            cids,
                            flds,
                        )
                    }
                };
                self.fired_productions
                    .push(format!("grammar::{}::{}", self.g.name, prod.label));
                reduced
            }
        };
        let id = self.fresh_node(span, children, fields);
        Some((val, span_start, span_end, id))
    }
}

/// Core compiled shift-reduce parser building a flat index-based [`SyntaxArena`] directly
/// (4 `Vec` allocations total per file, zero `Arc`/`Box<str>` per node/token, strict LR stack
/// lockstep `child_stack.len() + 1 == state_stack.len()`, and FIRST-set declaration-sync fallback).
pub(crate) fn parse_grammar_cst_with_runtime(
    rt: &CompiledGrammarRuntime,
    src: &str,
    build_ast: bool,
) -> GrammarCstResult {
    parse_grammar_cst_with_runtime_and_lr_hits(rt, src, build_ast, None)
}

fn lr_step_budget(rt: &CompiledGrammarRuntime, byte_len: usize) -> usize {
    let factor = rt.table.cfg.prods.len().clamp(16, 256);
    byte_len.saturating_mul(factor).max(256)
}

/// Fast zero-allocation LR(1) acceptance predicate: aborts immediately on the first
/// `PackedAction::Error` or missing `goto` with ZERO `SyntaxArena` allocation and ZERO 500-node
/// CPCT+ error recovery BFS (`GGEN-1` / `GGEN-4` negative probe & mutant classification fast path).
#[must_use]
pub(crate) fn accepts_grammar_str(rt: &CompiledGrammarRuntime, src: &str) -> bool {
    if rt.unsupported_dfa_error.is_some() {
        return false;
    }
    let mut state_stack: Vec<usize> = Vec::with_capacity(64);
    state_stack.push(0);
    let (mut tok_start, _) = rt.skip_trivia_fast_flagged(src, 0);
    if rt.has_unterminated_block_comment_at(src, tok_start) {
        return false;
    }
    let mut cached_la: Option<(u32, Option<(usize, usize)>)> = None;
    let mut steps = 0usize;
    let max_steps = lr_step_budget(rt, src.len());

    while steps < max_steps {
        steps += 1;
        let state = *state_stack.last().unwrap_or(&0);
        let cur_cls = rt.lex_class[state];
        let tok_res = match cached_la {
            Some((cls, res)) if cls == cur_cls => res,
            _ => {
                let res = rt.scan_token_at(state, src, tok_start);
                cached_la = Some((cur_cls, res));
                res
            }
        };
        let action = tok_res.map_or(PackedAction::Error, |(tid, _)| rt.action(state, tid));
        match (tok_res, action) {
            (Some((tid, next_pos)), PackedAction::Shift(next_state)) => {
                let text = src.get(tok_start..next_pos).unwrap_or("");
                if !rt.token_val_is_valid(tid, text) {
                    return false;
                }
                let (after_gap, _) = rt.skip_trivia_fast_flagged(src, next_pos);
                if rt.has_unterminated_block_comment_at(src, after_gap) {
                    return false;
                }
                tok_start = after_gap;
                state_stack.push(next_state as usize);
                cached_la = None;
            }
            (_, PackedAction::Reduce(prod_idx_u32)) => {
                let prod = &rt.table.cfg.prods[prod_idx_u32 as usize];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n {
                    return false;
                }
                if matches!(prod.action, CfgAction::Accept) {
                    return true;
                }
                state_stack.truncate(state_stack.len() - pop_n);
                let top = *state_stack.last().unwrap_or(&0);
                let Some(next_state) = rt.goto(top, prod.lhs) else {
                    return false;
                };
                state_stack.push(next_state);
            }
            (_, PackedAction::Accept) => return true,
            _ => return false,
        }
    }
    false
}

/// Public fast LR(1) acceptance predicate for any [`CoreGrammar`] (zero `SyntaxArena` / CPCT+
/// error-recovery allocation).
#[must_use]
pub fn grammar_accepts_str(g: &CoreGrammar, src: &str) -> bool {
    let rt = g.runtime_cache.runtime(g);
    accepts_grammar_str(&rt, src)
}

#[expect(
    clippy::too_many_lines,
    reason = "shift-reduce flat-arena CST builder with lookahead cache, CPCT+ recovery, and FIRST-set sync"
)]
pub(crate) fn parse_grammar_cst_with_runtime_and_lr_hits(
    rt: &CompiledGrammarRuntime,
    src: &str,
    build_ast: bool,
    mut lr_conflict_hits: Option<&mut std::collections::BTreeSet<String>>,
) -> GrammarCstResult {
    let prod_meta = Arc::clone(&rt.prod_meta);
    let mut arena = SyntaxArena::with_capacity_for(src);
    if let Some(msg) = &rt.unsupported_dfa_error {
        return GrammarCstResult {
            arena,
            ast: None,
            diagnostics: vec![GrammarParseDiagnostic {
                span: NodeSpan::from_bytes(src, 0, 0),
                message: msg.clone(),
                repair: String::new(),
            }],
            prod_meta,
        };
    }

    let mut state_stack: Vec<usize> = Vec::with_capacity(64);
    state_stack.push(0);
    let mut child_stack: Vec<ArenaChild> = Vec::with_capacity(64);
    // Sparse side slots `(stack_depth, error_child)` — completely empty on valid files (0 overhead!).
    let mut extras: Vec<(usize, ArenaChild)> = Vec::new();
    let mut reduce_buf: Vec<ArenaChild> = Vec::new();
    let mut val_stack: Option<Vec<Val>> = build_ast.then(|| Vec::with_capacity(64));
    let mut diagnostics: Vec<GrammarParseDiagnostic> = Vec::new();

    let (mut tok_start, lead_non_ws) = rt.skip_trivia_fast_flagged(src, 0);
    if rt.has_unterminated_block_comment_at(src, tok_start) {
        let (line, col) = line_col_at(src, tok_start);
        diagnostics.push(GrammarParseDiagnostic {
            message: "unterminated block comment".to_owned(),
            span: NodeSpan {
                start: tok_start,
                end: src.len(),
                line,
                col,
            },
            repair: String::new(),
        });
        val_stack = None;
    }
    let mut pending_leading =
        rt.push_leading_trivia_arena(src, 0, tok_start, lead_non_ws, &mut arena.trivia);
    let mut cached_la: Option<(u32, Option<(usize, usize)>)> = None;
    // `true` once a class change along the current lookahead's reduce chain re-scanned a
    // different `(tid, end)`; the shifted token then records no LR state (`FMT-32`).
    let mut lex_switched = false;
    let mut cpct_repairs = 0usize;
    let mut steps = 0usize;
    let max_steps = lr_step_budget(rt, src.len());

    while steps < max_steps {
        steps += 1;
        debug_assert_eq!(child_stack.len() + 1, state_stack.len());

        let state = *state_stack.last().unwrap_or(&0);
        let cur_cls = rt.lex_class[state];
        let tok_res = match cached_la {
            Some((cls, res)) if cls == cur_cls => res,
            prior => {
                let res = rt.scan_token_at(state, src, tok_start);
                if prior.is_some_and(|(_, prev_res)| prev_res != res) {
                    lex_switched = true;
                }
                cached_la = Some((cur_cls, res));
                res
            }
        };

        let action = tok_res.map_or(PackedAction::Error, |(tid, _)| rt.action(state, tid));
        if let (Some(hits), Some((tid, _))) = (&mut lr_conflict_hits, tok_res)
            && let Some(key) = rt.resolved_conflict_at(state, tid)
        {
            hits.insert(key.to_owned());
        }

        match (tok_res, action) {
            (Some((tid, next_pos)), PackedAction::Shift(next_state)) => {
                let text = src.get(tok_start..next_pos).unwrap_or("");
                if let Some(vs) = &mut val_stack {
                    if let Some(v) = rt.token_val(tid, text) {
                        vs.push(v);
                    } else {
                        val_stack = None;
                        let (line, col) = line_col_at(src, tok_start);
                        diagnostics.push(GrammarParseDiagnostic {
                            message: format!("token `{text}` value out of range"),
                            span: NodeSpan {
                                start: tok_start,
                                end: next_pos,
                                line,
                                col,
                            },
                            repair: String::new(),
                        });
                    }
                } else if !rt.token_val_is_valid(tid, text) {
                    let (line, col) = line_col_at(src, tok_start);
                    diagnostics.push(GrammarParseDiagnostic {
                        message: format!("token `{text}` value out of range"),
                        span: NodeSpan {
                            start: tok_start,
                            end: next_pos,
                            line,
                            col,
                        },
                        repair: String::new(),
                    });
                }
                let (after_gap, gap_non_ws) = rt.skip_trivia_fast_flagged(src, next_pos);
                if rt.has_unterminated_block_comment_at(src, after_gap) {
                    let (line, col) = line_col_at(src, after_gap);
                    diagnostics.push(GrammarParseDiagnostic {
                        message: "unterminated block comment".to_owned(),
                        span: NodeSpan {
                            start: after_gap,
                            end: src.len(),
                            line,
                            col,
                        },
                        repair: String::new(),
                    });
                    val_stack = None;
                }
                let (trail_span, next_lead) = rt.push_roslyn_gap_arena(
                    src,
                    next_pos,
                    after_gap,
                    gap_non_ws,
                    &mut arena.trivia,
                );
                let tok_id = push_arena_token(
                    &mut arena,
                    GRAMMAR_TOKEN_KIND,
                    u16::try_from(tid).unwrap_or(u16::MAX),
                    arena_shift_lr_state(state, lex_switched),
                    pending_leading,
                    tok_start,
                    next_pos,
                    trail_span,
                );
                pending_leading = next_lead;
                tok_start = after_gap;
                child_stack.push(ArenaChild::token(tok_id));
                state_stack.push(next_state as usize);
                cached_la = None;
                lex_switched = false;
            }
            (_, PackedAction::Reduce(prod_idx_u32)) => {
                let prod_idx = prod_idx_u32 as usize;
                let prod = &rt.table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || child_stack.len() < pop_n {
                    diagnostics.push(lr_driver_stop_diagnostic(
                        src,
                        tok_start,
                        format!(
                            "internal LR stack underflow reducing `{}` ({pop_n} symbols, stack depth {})",
                            prod.label,
                            child_stack.len()
                        ),
                    ));
                    break;
                }
                let start_idx = child_stack.len() - pop_n;
                state_stack.truncate(state_stack.len() - pop_n);

                let building_ast = val_stack.is_some();
                let reduced_val = if let Some(vs) = &mut val_stack {
                    if vs.len() >= pop_n {
                        let vstart = vs.len() - pop_n;
                        let popped: Vec<Val> = vs.drain(vstart..).collect();
                        reduce_cfg_action_val(&prod.action, popped)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if reduced_val.is_none() {
                    if building_ast && diagnostics.is_empty() {
                        diagnostics.push(lr_driver_stop_diagnostic(
                            src,
                            tok_start,
                            format!("AST reduction failed for production `{}`", prod.label),
                        ));
                    }
                    val_stack = None;
                }

                if matches!(prod.action, CfgAction::Accept) {
                    let mut root_children =
                        flatten_arena_stack_with_extras(&mut child_stack, &mut extras);
                    append_eof_arena_token(&mut arena, pending_leading, tok_start, &mut root_children);
                    arena.finalize_root(GRAMMAR_ROOT_KIND, &root_children);
                    let ast = if diagnostics.is_empty() {
                        reduced_val
                    } else {
                        None
                    };
                    if build_ast && ast.is_none() && diagnostics.is_empty() {
                        diagnostics.push(lr_driver_stop_diagnostic(
                            src,
                            tok_start,
                            "accepted input produced no AST value".to_owned(),
                        ));
                    }
                    return GrammarCstResult {
                        arena,
                        ast,
                        diagnostics,
                        prod_meta,
                    };
                }

                let prod_kind = SyntaxKind(
                    GRAMMAR_NT_BASE.saturating_add(u16::try_from(prod_idx).unwrap_or(0)),
                );
                let node_id = if extras.is_empty() {
                    let nid = arena.push_node(prod_kind, &child_stack[start_idx..], tok_start, false);
                    child_stack.truncate(start_idx);
                    nid
                } else {
                    drain_arena_interleaved(&mut child_stack, &mut extras, start_idx, pop_n, &mut reduce_buf);
                    arena.push_node(prod_kind, &reduce_buf, tok_start, false)
                };

                let top = *state_stack.last().unwrap_or(&0);
                let Some(next_state) = rt.goto(top, prod.lhs) else {
                    diagnostics.push(lr_driver_stop_diagnostic(
                        src,
                        tok_start,
                        format!(
                            "internal LR table has no goto from state {top} after reducing `{}`",
                            prod.label
                        ),
                    ));
                    child_stack.push(ArenaChild::node(node_id));
                    break;
                };
                state_stack.push(next_state);
                child_stack.push(ArenaChild::node(node_id));
                if let (Some(vs), Some(v)) = (&mut val_stack, reduced_val) {
                    vs.push(v);
                }
            }
            (_, PackedAction::Accept) => {
                let mut root_children =
                    flatten_arena_stack_with_extras(&mut child_stack, &mut extras);
                append_eof_arena_token(&mut arena, pending_leading, tok_start, &mut root_children);
                arena.finalize_root(GRAMMAR_ROOT_KIND, &root_children);
                let ast = if diagnostics.is_empty() {
                    val_stack.and_then(|mut vs| vs.pop())
                } else {
                    None
                };
                if build_ast && ast.is_none() && diagnostics.is_empty() {
                    diagnostics.push(lr_driver_stop_diagnostic(
                        src,
                        tok_start,
                        "accepted input produced no AST value".to_owned(),
                    ));
                }
                return GrammarCstResult {
                    arena,
                    ast,
                    diagnostics,
                    prod_meta,
                };
            }
            (scanned_opt, _) => {
                val_stack = None;
                let expected: Vec<String> = rt.table.actions[state]
                    .keys()
                    .take(4)
                    .map(|&tid| rt.table.cfg.terms[tid].display())
                    .collect();
                let (err_span, found_desc) = match scanned_opt {
                    Some((_, end)) if end > tok_start => (
                        NodeSpan::from_bytes(src, tok_start, end),
                        format!("`{}`", src.get(tok_start..end).unwrap_or("")),
                    ),
                    _ => (
                        NodeSpan::from_bytes(src, tok_start, (tok_start + 1).min(src.len())),
                        "end of input".to_owned(),
                    ),
                };

                let repair = if cpct_repairs < MAX_CPCT_REPAIRS_PER_PARSE {
                    find_cpct_repair(rt, &state_stack, src, tok_start)
                } else {
                    None
                };
                if let Some(op) = repair {
                    cpct_repairs += 1;
                    match op {
                        CpctOp::Insert(tid) => {
                            let mut st = ArenaInsertStack {
                                state_stack: &mut state_stack,
                                child_stack: &mut child_stack,
                                extras: &mut extras,
                                reduce_buf: &mut reduce_buf,
                                arena: &mut arena,
                                at: tok_start,
                            };
                            if apply_insert(rt, &mut st, tid, CPCT_INSERT_REDUCE_BUDGET) {
                                diagnostics.push(GrammarParseDiagnostic {
                                    span: err_span,
                                    message: format!(
                                        "unexpected {found_desc}; expected one of {}",
                                        expected.join(", ")
                                    ),
                                    repair: format!(
                                        "insert {}",
                                        rt.table.cfg.terms[tid].display()
                                    ),
                                });
                                cached_la = None;
                                continue;
                            }
                        }
                        CpctOp::Delete => {
                            let del_end = delete_extent(rt, state, src, tok_start)
                                .unwrap_or(tok_start);
                            if del_end > tok_start {
                                let txt = src.get(tok_start..del_end).unwrap_or("");
                                diagnostics.push(GrammarParseDiagnostic {
                                    span: err_span,
                                    message: format!(
                                        "unexpected {found_desc}; expected one of {}",
                                        expected.join(", ")
                                    ),
                                    repair: format!("delete `{txt}`"),
                                });
                                let (after_gap, gap_non_ws) =
                                    rt.skip_trivia_fast_flagged(src, del_end);
                                let (trail_span, next_lead) = rt.push_roslyn_gap_arena(
                                    src,
                                    del_end,
                                    after_gap,
                                    gap_non_ws,
                                    &mut arena.trivia,
                                );
                                let err_tok = push_arena_token(
                                    &mut arena,
                                    GRAMMAR_ERROR_KIND,
                                    u16::MAX,
                                    ARENA_NO_LR_STATE,
                                    pending_leading,
                                    tok_start,
                                    del_end,
                                    trail_span,
                                );
                                let err_node = arena.push_node(
                                    GRAMMAR_ERROR_KIND,
                                    &[ArenaChild::token(err_tok)],
                                    tok_start,
                                    true,
                                );
                                extras.push((state_stack.len() - 1, ArenaChild::node(err_node)));
                                pending_leading = next_lead;
                                tok_start = after_gap;
                                cached_la = None;
                                lex_switched = false;
                                continue;
                            }
                        }
                    }
                }

                if let Some((sync_pos, unwind_depth)) =
                    find_sync_recovery(rt, &state_stack, src, tok_start)
                {
                    diagnostics.push(GrammarParseDiagnostic {
                        span: err_span,
                        message: format!(
                            "unexpected {found_desc}; expected one of {}",
                            expected.join(", ")
                        ),
                        repair: "resync at next declaration".to_owned(),
                    });
                    let keep_children = unwind_depth - 1;
                    let mut err_children = Vec::new();
                    if child_stack.len() > keep_children {
                        let pop_len = child_stack.len() - keep_children;
                        drain_arena_interleaved(
                            &mut child_stack,
                            &mut extras,
                            keep_children,
                            pop_len,
                            &mut err_children,
                        );
                    }
                    state_stack.truncate(unwind_depth);
                    if sync_pos > tok_start || pending_leading.len > 0 {
                        let empty_trail = ArenaTriviaSpan {
                            start: u32::try_from(arena.trivia.len()).unwrap_or(u32::MAX),
                            len: 0,
                            byte_start: u32::try_from(sync_pos).unwrap_or(u32::MAX),
                            byte_len: 0,
                            flags: 0,
                        };
                        let err_tok = push_arena_token(
                            &mut arena,
                            GRAMMAR_ERROR_KIND,
                            u16::MAX,
                            ARENA_NO_LR_STATE,
                            pending_leading,
                            tok_start,
                            sync_pos,
                            empty_trail,
                        );
                        err_children.push(ArenaChild::token(err_tok));
                    }
                    if !err_children.is_empty() {
                        let err_node =
                            arena.push_node(GRAMMAR_ERROR_KIND, &err_children, tok_start, true);
                        extras.push((state_stack.len() - 1, ArenaChild::node(err_node)));
                    }
                    let (cand_pos, cand_non_ws) = rt.skip_trivia_fast_flagged(src, sync_pos);
                    pending_leading = rt.push_leading_trivia_arena(
                        src,
                        sync_pos,
                        cand_pos,
                        cand_non_ws,
                        &mut arena.trivia,
                    );
                    tok_start = cand_pos;
                    cached_la = None;
                    lex_switched = false;
                    continue;
                }

                diagnostics.push(GrammarParseDiagnostic {
                    span: err_span,
                    message: format!(
                        "unexpected {found_desc}; expected one of {}",
                        expected.join(", ")
                    ),
                    repair: "skip remaining unparseable tokens".to_owned(),
                });
                break;
            }
        }
    }

    if steps >= max_steps {
        diagnostics.push(lr_driver_stop_diagnostic(
            src,
            tok_start,
            format!("parser step budget ({max_steps}) exhausted before accepting input"),
        ));
    }
    // Reaching here means the LR loop exited without `Accept` (e.g. `max_steps` exhaustion or
    // internal reduction exit): guarantee `is_ok()` is NEVER spuriously `true`.
    if diagnostics.is_empty() {
        diagnostics.push(GrammarParseDiagnostic {
            span: NodeSpan::from_bytes(src, tok_start, tok_start),
            message: "parser terminated before accepting input".to_owned(),
            repair: "wrap remaining source as error node".to_owned(),
        });
    }

    let mut root_children = flatten_arena_stack_with_extras(&mut child_stack, &mut extras);
    if tok_start < src.len() {
        let empty_trail = ArenaTriviaSpan {
            start: u32::try_from(arena.trivia.len()).unwrap_or(u32::MAX),
            len: 0,
            byte_start: u32::try_from(src.len()).unwrap_or(u32::MAX),
            byte_len: 0,
            flags: 0,
        };
        let tail_tok = push_arena_token(
            &mut arena,
            GRAMMAR_ERROR_KIND,
            u16::MAX,
            ARENA_NO_LR_STATE,
            pending_leading,
            tok_start,
            src.len(),
            empty_trail,
        );
        let err_node = arena.push_node(
            GRAMMAR_ERROR_KIND,
            &[ArenaChild::token(tail_tok)],
            tok_start,
            true,
        );
        root_children.push(ArenaChild::node(err_node));
    } else {
        append_eof_arena_token(&mut arena, pending_leading, tok_start, &mut root_children);
    }

    arena.finalize_root(GRAMMAR_ROOT_KIND, &root_children);
    GrammarCstResult {
        arena,
        ast: None,
        diagnostics,
        prod_meta,
    }
}

/// Packs an LR state index into [`ArenaToken::lr_state`] (states `>= u16::MAX` become the
/// [`ARENA_NO_LR_STATE`] sentinel, so consumers fall back to a state-independent check).
#[inline]
fn arena_lr_state(state: usize) -> u16 {
    u16::try_from(state).unwrap_or(ARENA_NO_LR_STATE)
}

/// LR state recorded on a shifted token: [`ARENA_NO_LR_STATE`] when its reduce chain switched
/// lex readings (`LEX_SWITCHED`, `FMT-32`), since no single state then reproduces its lexing
/// context and every consumer must take the state-independent path or a full reparse.
#[inline]
fn arena_shift_lr_state(state: usize, lex_switched: bool) -> u16 {
    if lex_switched {
        ARENA_NO_LR_STATE
    } else {
        arena_lr_state(state)
    }
}

/// Builds a parse diagnostic for an internal LR driver stop at `pos` that would otherwise leave
/// `ast == None` with an empty diagnostic list.
fn lr_driver_stop_diagnostic(src: &str, pos: usize, message: String) -> GrammarParseDiagnostic {
    let start = pos.min(src.len());
    let (line, col) = line_col_at(src, start);
    GrammarParseDiagnostic {
        message,
        span: NodeSpan {
            start,
            end: src.len(),
            line,
            col,
        },
        repair: String::new(),
    }
}

#[inline]
#[expect(clippy::too_many_arguments, reason = "flat arena token constructor")]
fn push_arena_token(
    arena: &mut SyntaxArena,
    kind: SyntaxKind,
    term_id: u16,
    lr_state: u16,
    lead: ArenaTriviaSpan,
    text_start: usize,
    text_end: usize,
    trail: ArenaTriviaSpan,
) -> crate::lang::syntax_tree::TokenId {
    let text_start_u32 = u32::try_from(text_start).unwrap_or(u32::MAX);
    let text_len_u32 = u32::try_from(text_end.saturating_sub(text_start)).unwrap_or(u32::MAX);
    let full_start = if lead.byte_len > 0 {
        lead.byte_start
    } else {
        text_start_u32
    };
    let full_len = lead.byte_len + text_len_u32 + trail.byte_len;
    let id = crate::lang::syntax_tree::TokenId(u32::try_from(arena.tokens.len()).unwrap_or(u32::MAX));
    arena.tokens.push(ArenaToken {
        kind,
        term_id,
        lr_state,
        flags: lead.flags | trail.flags,
        text_start: text_start_u32,
        text_len: text_len_u32,
        full_start,
        full_len,
        lead_start: lead.start,
        lead_len: lead.len,
        trail_len: trail.len,
        trail_start: trail.start,
    });
    id
}

fn append_eof_arena_token(
    arena: &mut SyntaxArena,
    pending_leading: ArenaTriviaSpan,
    eof_pos: usize,
    root_children: &mut Vec<ArenaChild>,
) {
    if pending_leading.len == 0 {
        return;
    }
    let eof_tok = push_eof_arena_token(arena, pending_leading, eof_pos);
    root_children.push(ArenaChild::token(eof_tok));
}

fn push_eof_arena_token(
    arena: &mut SyntaxArena,
    pending_leading: ArenaTriviaSpan,
    eof_pos: usize,
) -> TokenId {
    let empty_trail = ArenaTriviaSpan {
        start: u32::try_from(arena.trivia.len()).unwrap_or(u32::MAX),
        len: 0,
        byte_start: u32::try_from(eof_pos).unwrap_or(u32::MAX),
        byte_len: 0,
        flags: 0,
    };
    push_arena_token(
        arena,
        GRAMMAR_EOF_KIND,
        u16::MAX,
        ARENA_NO_LR_STATE,
        pending_leading,
        eof_pos,
        eof_pos,
        empty_trail,
    )
}

/// Rebuilds the CST of `formatted` from the error-free parse `before` without running the LR
/// driver, for outputs that differ from `before`'s source only inside trivia gaps.
///
/// Each token is re-scanned at its new offset in its recorded [`ArenaToken::lr_state`] and, when
/// that state's `chain_class` is wider, in the union class of every state on its pre-shift reduce
/// chain; both scans must reproduce the same terminal with the same extent. Since the scanner's
/// tie-break order is fixed, this proves every chain state lexes the output exactly as it lexed
/// the input, so the LR parse of `formatted` is action-for-action identical (`FMT-32`). Tokens
/// whose chain switched lex readings record no LR state and always force a reparse.
///
/// Each gap is re-skipped and re-partitioned by the parser's own trivia skipper and Roslyn
/// ownership rules, so token flags (`HAS_TRAIL_NL`, comment and blank-line bits), the optional EOF
/// token, and every node span and propagated flag are recomputed from the emitted gaps.
///
/// Returns `None`, and the caller must reparse, when `before` has diagnostics or error nodes, when
/// a token lacks a recorded LR state, when a synthetic token appears anywhere but the final EOF
/// slot, or when any token in `formatted` is missing, moved, merged, split, re-classified, or
/// preceded by an unterminated block comment.
pub(crate) fn rebuild_cst_for_trivia_rewrite(
    rt: &CompiledGrammarRuntime,
    before: &GrammarCstResult,
    formatted: &str,
) -> Option<GrammarCstResult> {
    let old = &before.arena;
    let root_idx = old.root.0 as usize;
    if !before.is_ok()
        || old.node(old.root).has_error()
        || root_idx + 1 != old.nodes.len()
        || old.node(old.root).child_start as usize + old.node(old.root).child_len as usize
            != old.children.len()
    {
        return None;
    }
    let n_toks = old.tokens.len();
    let had_eof = old
        .tokens
        .last()
        .is_some_and(|t| t.kind == GRAMMAR_EOF_KIND && t.text_len == 0);
    let real_toks = if had_eof { n_toks - 1 } else { n_toks };
    if had_eof
        && old.children.last().copied().and_then(ArenaChild::as_token)
            != Some(TokenId(u32::try_from(real_toks).ok()?))
    {
        return None;
    }

    let mut arena = SyntaxArena {
        src: Arc::from(formatted),
        root: old.root,
        nodes: old.nodes.clone(),
        tokens: Vec::with_capacity(n_toks + 1),
        children: old.children.clone(),
        trivia: Vec::with_capacity(old.trivia.len()),
        has_fmt_toggle: old.has_fmt_toggle || formatted.contains("kayo-fmt:"),
    };
    let (mut pos, lead_non_ws) = rt.skip_trivia_fast_flagged(formatted, 0);
    if rt.has_unterminated_block_comment_at(formatted, pos) {
        return None;
    }
    let mut pending =
        rt.push_leading_trivia_arena(formatted, 0, pos, lead_non_ws, &mut arena.trivia);
    for (i, bt) in old.tokens[..real_toks].iter().enumerate() {
        let state = usize::from(bt.lr_state);
        if bt.text_len == 0
            || bt.lr_state == ARENA_NO_LR_STATE
            || bt.term_id == u16::MAX
            || state >= rt.lex_class.len()
        {
            return None;
        }
        let text = old.token_text(TokenId(u32::try_from(i).ok()?));
        let end = pos + text.len();
        let expect = Some((usize::from(bt.term_id), end));
        if formatted.get(pos..end) != Some(text)
            || rt.scan_token_at(state, formatted, pos) != expect
            || (rt.chain_widens[state]
                && rt.scan_token_in_class(rt.chain_class[state], formatted, pos) != expect)
        {
            return None;
        }
        let (after_gap, gap_non_ws) = rt.skip_trivia_fast_flagged(formatted, end);
        if rt.has_unterminated_block_comment_at(formatted, after_gap) {
            return None;
        }
        let (trail, next_lead) =
            rt.push_roslyn_gap_arena(formatted, end, after_gap, gap_non_ws, &mut arena.trivia);
        push_arena_token(&mut arena, bt.kind, bt.term_id, bt.lr_state, pending, pos, end, trail);
        pending = next_lead;
        pos = after_gap;
    }
    if pos != formatted.len() {
        return None;
    }
    let needs_eof = pending.len > 0;
    if needs_eof {
        let eof_tok = push_eof_arena_token(&mut arena, pending, pos);
        if !had_eof {
            arena.children.push(ArenaChild::token(eof_tok));
            arena.nodes[root_idx].child_len += 1;
        }
    } else if had_eof {
        arena.children.pop();
        arena.nodes[root_idx].child_len -= 1;
    }
    refresh_rebuilt_arena_nodes(old, &mut arena, real_toks)?;
    let rebuilt = GrammarCstResult {
        arena,
        ast: None,
        diagnostics: Vec::new(),
        prod_meta: Arc::clone(&before.prod_meta),
    };
    debug_assert!(
        {
            let full = parse_grammar_cst_with_runtime(rt, formatted, false);
            full.is_ok() && full.arena == rebuilt.arena
        },
        "trivia-only CST rebuild diverged from a full reparse of:\n{formatted}"
    );
    Some(rebuilt)
}

/// Recomputes every node summary of `arena` (whose first `real_toks` tokens correspond one-to-one
/// with `old`'s) bottom-up in push order.
///
/// Empty non-root nodes take their offset from the parser's reduce-time lookahead position, which
/// is the text start of the next real token in `old` (or `old`'s end); that position is mapped to
/// the same token's new text start.
fn refresh_rebuilt_arena_nodes(
    old: &SyntaxArena,
    arena: &mut SyntaxArena,
    real_toks: usize,
) -> Option<()> {
    let root_idx = old.root.0 as usize;
    let old_len = old.source().len();
    let new_len = arena.source().len();
    let mut fallbacks = Vec::with_capacity(old.nodes.len());
    for (idx, n) in old.nodes.iter().enumerate() {
        let fallback = if idx == root_idx || n.first_tok != ARENA_NO_TOKEN {
            0
        } else if n.full_start as usize == old_len {
            new_len
        } else {
            let o = n.full_start;
            let k = old.tokens[..real_toks].partition_point(|t| t.text_start < o);
            if k >= real_toks || old.tokens[k].text_start != o {
                return None;
            }
            arena.tokens[k].text_start as usize
        };
        fallbacks.push(fallback);
    }
    for (idx, fallback) in fallbacks.into_iter().enumerate() {
        let id = NodeId(u32::try_from(idx).ok()?);
        if arena
            .node_children(id)
            .iter()
            .any(|c| c.as_node().is_some_and(|cid| cid.0 as usize >= idx))
        {
            return None;
        }
        arena.refresh_node(id, fallback);
    }
    Some(())
}

fn next_char_boundary(src: &str, byte_pos: usize) -> usize {
    if byte_pos >= src.len() {
        return src.len();
    }
    let mut next = byte_pos + 1;
    while next < src.len() && !src.is_char_boundary(next) {
        next += 1;
    }
    next
}

fn drain_arena_interleaved(
    child_stack: &mut Vec<ArenaChild>,
    extras: &mut Vec<(usize, ArenaChild)>,
    start_idx: usize,
    pop_n: usize,
    out: &mut Vec<ArenaChild>,
) {
    out.clear();
    if pop_n == 0 {
        return;
    }
    let end_depth = start_idx + pop_n;
    let mut popped_extras: Vec<(usize, ArenaChild)> = Vec::new();
    let mut kept = Vec::with_capacity(extras.len());
    for (depth, ch) in extras.drain(..) {
        if depth > start_idx && depth <= end_depth {
            popped_extras.push((depth, ch));
        } else {
            kept.push((depth, ch));
        }
    }
    *extras = kept;

    for (rel, ch) in child_stack.drain(start_idx..).enumerate() {
        out.push(ch);
        let slot_depth = start_idx + 1 + rel;
        for &(d, ex) in &popped_extras {
            if d == slot_depth {
                out.push(ex);
            }
        }
    }
}

fn flatten_arena_stack_with_extras(
    child_stack: &mut Vec<ArenaChild>,
    extras: &mut Vec<(usize, ArenaChild)>,
) -> Vec<ArenaChild> {
    if extras.is_empty() {
        return std::mem::take(child_stack);
    }
    let mut out = Vec::with_capacity(child_stack.len() + extras.len());
    for &(d, ex) in extras.iter() {
        if d == 0 {
            out.push(ex);
        }
    }
    for (idx, ch) in child_stack.drain(..).enumerate() {
        out.push(ch);
        let slot_depth = idx + 1;
        for &(d, ex) in extras.iter() {
            if d == slot_depth {
                out.push(ex);
            }
        }
    }
    extras.clear();
    out
}

fn find_sync_recovery(
    rt: &CompiledGrammarRuntime,
    state_stack: &[usize],
    src: &str,
    byte_pos: usize,
) -> Option<(usize, usize)> {
    if rt.sync_terms.is_empty() || byte_pos >= src.len() {
        return None;
    }
    let bytes = src.as_bytes();
    let mut scan = next_char_boundary(src, byte_pos);
    while scan < bytes.len() {
        if let Some(nl) = bytes[scan..].iter().position(|&b| b == b'\n') {
            let line_start = scan + nl + 1;
            let cand_pos = rt.skip_trivia_fast(src, line_start);
            if cand_pos >= bytes.len() {
                return None;
            }
            for depth in (1..=state_stack.len()).rev() {
                let st = state_stack[depth - 1];
                if let Some((tid, _)) = rt.scan_token_at(st, src, cand_pos)
                    && rt.sync_terms.contains(&tid)
                    && !matches!(rt.action(st, tid), PackedAction::Error)
                {
                    return Some((line_start, depth));
                }
            }
            scan = line_start;
        } else {
            break;
        }
    }
    None
}

/// Alias for [`GrammarParseDiagnostic`] exposed by host-side resilient CST views.
pub type CstDiagnostic = GrammarParseDiagnostic;

/// Contiguous byte range copied verbatim from original source into a CPCT+-repaired document.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RepairedSegment {
    /// Starting byte offset inside [`ResilientSourceView::repaired_source`].
    pub repaired_start: usize,
    /// Starting byte offset inside the original source text.
    pub original_start: usize,
    /// Number of bytes copied verbatim.
    pub len: usize,
}

/// Monotonic byte-offset mapping between a CPCT+-repaired source string and its original source.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RepairedOffsetMap {
    /// Sorted, non-overlapping verbatim-copied segments.
    pub segments: Vec<RepairedSegment>,
    /// Total byte length of the repaired source.
    pub repaired_len: usize,
    /// Total byte length of the original source.
    pub original_len: usize,
}

impl RepairedOffsetMap {
    /// Builds an identity mapping for an unmodified source of byte length `len`.
    #[must_use]
    pub fn identity(len: usize) -> Self {
        let segments = if len == 0 {
            Vec::new()
        } else {
            vec![RepairedSegment {
                repaired_start: 0,
                original_start: 0,
                len,
            }]
        };
        Self {
            segments,
            repaired_len: len,
            original_len: len,
        }
    }

    /// Returns `true` when every byte offset maps identically between repaired and original text.
    #[must_use]
    pub fn is_identity(&self) -> bool {
        self.repaired_len == self.original_len
            && (self.repaired_len == 0
                || self.segments.as_slice()
                    == [RepairedSegment {
                        repaired_start: 0,
                        original_start: 0,
                        len: self.repaired_len,
                    }])
    }

    fn push_copied(&mut self, repaired_start: usize, original_start: usize, len: usize) {
        if len == 0 {
            return;
        }
        if let Some(last) = self.segments.last_mut()
            && last.repaired_start + last.len == repaired_start
            && last.original_start + last.len == original_start
        {
            last.len += len;
            return;
        }
        self.segments.push(RepairedSegment {
            repaired_start,
            original_start,
            len,
        });
    }

    /// Maps a byte offset inside the repaired source back to its monotonic original byte offset.
    #[must_use]
    pub fn map_repaired_to_original(&self, rep_offset: usize) -> usize {
        let rep = rep_offset.min(self.repaired_len);
        let idx = self.segments.partition_point(|s| s.repaired_start <= rep);
        if idx == 0 {
            return 0;
        }
        let prev = self.segments[idx - 1];
        let delta = rep.saturating_sub(prev.repaired_start).min(prev.len);
        prev.original_start.saturating_add(delta).min(self.original_len)
    }

    fn map_repaired_end_to_original(&self, rep_end: usize) -> usize {
        let rep = rep_end.min(self.repaired_len);
        let idx = self.segments.partition_point(|s| s.repaired_start < rep);
        if idx == 0 {
            return 0;
        }
        let prev = self.segments[idx - 1];
        let delta = rep.saturating_sub(prev.repaired_start).min(prev.len);
        prev.original_start.saturating_add(delta).min(self.original_len)
    }

    /// Maps a half-open byte range `(rep_start, rep_end)` in the repaired source back to the
    /// corresponding monotonic byte range in the original source.
    #[must_use]
    pub fn map_repaired_range_to_original(
        &self,
        rep_start: usize,
        rep_end: usize,
    ) -> (usize, usize) {
        let orig_start = self.map_repaired_to_original(rep_start);
        if rep_end <= rep_start {
            return (orig_start, orig_start);
        }
        let orig_end = self.map_repaired_end_to_original(rep_end).max(orig_start);
        (orig_start, orig_end)
    }

    /// Maps a byte offset in the original source forward into the repaired source.
    #[must_use]
    pub fn map_original_to_repaired(&self, orig_offset: usize) -> usize {
        let orig = orig_offset.min(self.original_len);
        let idx = self.segments.partition_point(|s| s.original_start <= orig);
        if idx == 0 {
            return self.segments.first().map_or(0, |s| s.repaired_start);
        }
        let prev = self.segments[idx - 1];
        let delta = orig.saturating_sub(prev.original_start).min(prev.len);
        prev.repaired_start.saturating_add(delta).min(self.repaired_len)
    }
}

/// Host-side resilient source view produced by [`extract_resilient_source_view`].
///
/// Gives IDE engines a syntactically valid repaired document (when CPCT+ error recovery
/// synthesizes one accepted by `grammar`) and/or healthy non-error top-level CST slices with their
/// original `(start_byte, end_byte, text)` spans alongside all syntax diagnostics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResilientSourceView {
    /// Syntactically valid source accepted by `grammar`, either `src` verbatim on clean parses or
    /// a CPCT+-repaired reconstruction when recovery yields a valid document.
    pub repaired_source: Option<String>,
    /// Monotonic coordinate map between [`Self::repaired_source`] and the original source text.
    pub repaired_map: Option<RepairedOffsetMap>,
    /// Healthy (error-free) top-level CST slices as `(start_byte, end_byte, slice_text)`.
    pub healthy_slices: Vec<(usize, usize, String)>,
    /// All syntax diagnostics recorded during resilient parsing.
    pub parse_diagnostics: Vec<CstDiagnostic>,
}

impl ResilientSourceView {
    /// Maps a byte offset in [`Self::repaired_source`] back to the original source text.
    #[must_use]
    pub fn map_repaired_to_original(&self, rep_offset: usize) -> usize {
        self.repaired_map
            .as_ref()
            .map_or(rep_offset, |m| m.map_repaired_to_original(rep_offset))
    }

    /// Maps a byte range `(rep_start, rep_end)` in [`Self::repaired_source`] back to original
    /// source coordinates.
    #[must_use]
    pub fn map_repaired_range_to_original(
        &self,
        rep_start: usize,
        rep_end: usize,
    ) -> (usize, usize) {
        self.repaired_map.as_ref().map_or((rep_start, rep_end), |m| {
            m.map_repaired_range_to_original(rep_start, rep_end)
        })
    }

    /// Maps a byte offset in the original source text forward into [`Self::repaired_source`].
    #[must_use]
    pub fn map_original_to_repaired(&self, orig_offset: usize) -> usize {
        self.repaired_map
            .as_ref()
            .map_or(orig_offset, |m| m.map_original_to_repaired(orig_offset))
    }
}

/// Parses `src` with [`parse_grammar_cst_resilient`] and extracts a [`ResilientSourceView`].
///
/// On a clean parse, `repaired_source` is `Some(src.to_owned())` and `parse_diagnostics` is empty.
/// On broken inputs, `parse_diagnostics` records all CPCT+ / sync diagnostics, `repaired_source`
/// holds a grammar-validated repaired document when ghost-token synthesis and error-node omission
/// yield a valid parse, and `healthy_slices` lists error-free CST subtrees with original byte
/// offsets.
#[must_use]
pub fn extract_resilient_source_view(grammar: &CoreGrammar, src: &str) -> ResilientSourceView {
    let rt = grammar.runtime_cache.runtime(grammar);
    let parsed = parse_grammar_cst_with_runtime(&rt, src, false);
    extract_resilient_source_view_from_parsed(grammar, src, &parsed)
}

/// Extracts a [`ResilientSourceView`] from an already-parsed [`GrammarCstResult`], avoiding a
/// redundant resilient parse.
#[must_use]
pub fn extract_resilient_source_view_from_parsed(
    grammar: &CoreGrammar,
    src: &str,
    parsed: &GrammarCstResult,
) -> ResilientSourceView {
    if parsed.is_ok() {
        let healthy_slices = if src.is_empty() {
            Vec::new()
        } else {
            vec![(0, src.len(), src.to_owned())]
        };
        return ResilientSourceView {
            repaired_source: Some(src.to_owned()),
            repaired_map: Some(RepairedOffsetMap::identity(src.len())),
            healthy_slices,
            parse_diagnostics: Vec::new(),
        };
    }

    let rt = grammar.runtime_cache.runtime(grammar);
    let (repaired_source, repaired_map) = match reconstruct_repaired_source(grammar, &rt, parsed) {
        Some((src_out, map)) => (Some(src_out), Some(map)),
        None => (None, None),
    };
    let healthy_slices = collect_healthy_slices(&rt, &parsed.arena, src);
    ResilientSourceView {
        repaired_source,
        repaired_map,
        healthy_slices,
        parse_diagnostics: parsed.diagnostics.clone(),
    }
}

struct RepairEmitter<'a> {
    rt: &'a CompiledGrammarRuntime,
    arena: &'a SyntaxArena,
    forbidden_lits: &'a BTreeSet<String>,
    sep: &'a str,
    insert_tids: &'a mut VecDeque<usize>,
    out: String,
    offset_map: RepairedOffsetMap,
    last_tok: String,
    has_gap_since_last: bool,
    failed: bool,
}

impl RepairEmitter<'_> {
    fn emit_synthetic(&mut self, text: &str) {
        if !self.last_tok.is_empty()
            && !self.has_gap_since_last
            && !self.sep.is_empty()
            && self.rt.tokens_merge_under_lexer(&self.last_tok, text, None)
        {
            self.out.push_str(self.sep);
        }
        self.out.push_str(text);
        self.last_tok.clear();
        self.last_tok.push_str(text);
        self.has_gap_since_last = false;
    }

    fn emit_real_token(&mut self, tok_id: TokenId) {
        let t = self.arena.token(tok_id);
        if t.kind == GRAMMAR_EOF_KIND {
            let (full_start, full_end) = self.arena.token_full_range(tok_id);
            let full = self.arena.token_full_text(tok_id);
            if !full.is_empty() {
                let rep_start = self.out.len();
                self.out.push_str(full);
                self.offset_map.push_copied(
                    rep_start,
                    full_start,
                    full_end.saturating_sub(full_start),
                );
                self.has_gap_since_last = true;
            }
            return;
        }
        if t.kind == GRAMMAR_ERROR_KIND {
            return;
        }
        let text = self.arena.token_text(tok_id);
        let lead_has_bytes = t.lead_len > 0;
        let trail_has_bytes = t.trail_len > 0;
        let (full_start, full_end) = self.arena.token_full_range(tok_id);
        let text_start = t.text_start as usize;
        let text_end = text_start + t.text_len as usize;
        let lead_slice = self.arena.source().get(full_start..text_start).unwrap_or("");
        let trail_slice = self.arena.source().get(text_end..full_end).unwrap_or("");

        if !lead_has_bytes
            && !self.last_tok.is_empty()
            && !self.has_gap_since_last
            && !self.sep.is_empty()
            && self.rt.tokens_merge_under_lexer(&self.last_tok, text, None)
        {
            self.out.push_str(self.sep);
        }
        let rep_start = self.out.len();
        self.out.push_str(lead_slice);
        self.out.push_str(text);
        self.out.push_str(trail_slice);
        let copied_len = lead_slice.len() + text.len() + trail_slice.len();
        self.offset_map.push_copied(rep_start, full_start, copied_len);
        self.last_tok.clear();
        self.last_tok.push_str(text);
        self.has_gap_since_last = trail_has_bytes;
    }

    fn consume_ghosts_in_skipped_error(&mut self, node_id: NodeId) {
        let mut stack = vec![node_id];
        while let Some(nid) = stack.pop() {
            let n = self.arena.node(nid);
            if n.kind == GRAMMAR_ERROR_KIND && n.child_len == 0 {
                let _ = self.insert_tids.pop_front();
                continue;
            }
            for &ch in self.arena.node_children(nid).iter().rev() {
                if let Some(cid) = ch.as_node() {
                    stack.push(cid);
                }
            }
        }
    }

    fn emit_children(&mut self, roots: &[ArenaChild]) {
        let mut stack: Vec<ArenaChild> = roots.iter().rev().copied().collect();
        while let Some(child) = stack.pop() {
            if self.failed {
                return;
            }
            if let Some(tok_id) = child.as_token() {
                self.emit_real_token(tok_id);
                continue;
            }
            let Some(node_id) = child.as_node() else {
                continue;
            };
            let n = self.arena.node(node_id);
            if n.kind == GRAMMAR_ERROR_KIND {
                if n.child_len == 0 {
                    let Some(tid) = self.insert_tids.pop_front() else {
                        self.failed = true;
                        return;
                    };
                    let Some(text) = self.rt.synthesize_terminal_text(tid, self.forbidden_lits)
                    else {
                        self.failed = true;
                        return;
                    };
                    self.emit_synthetic(&text);
                } else {
                    self.consume_ghosts_in_skipped_error(node_id);
                }
                continue;
            }
            stack.extend(self.arena.node_children(node_id).iter().rev().copied());
        }
    }
}

fn reconstruct_repaired_source(
    grammar: &CoreGrammar,
    rt: &CompiledGrammarRuntime,
    parsed: &GrammarCstResult,
) -> Option<(String, RepairedOffsetMap)> {
    let mut display_to_tid: BTreeMap<String, usize> = BTreeMap::new();
    for (tid, term) in rt.table.cfg.terms.iter().enumerate() {
        display_to_tid.entry(term.display()).or_insert(tid);
    }
    let mut insert_tids: VecDeque<usize> = parsed
        .diagnostics
        .iter()
        .filter_map(|d| d.repair.strip_prefix("insert "))
        .filter_map(|disp| display_to_tid.get(disp).copied())
        .collect();

    let forbidden_lits = rt.all_grammar_literals();
    let sep = grammar_unparse_sep(grammar);
    let arena = &parsed.arena;

    let mut emitter = RepairEmitter {
        rt,
        arena,
        forbidden_lits: &forbidden_lits,
        sep,
        insert_tids: &mut insert_tids,
        out: String::with_capacity(arena.source().len() + 16),
        offset_map: RepairedOffsetMap {
            segments: Vec::new(),
            repaired_len: 0,
            original_len: arena.source().len(),
        },
        last_tok: String::new(),
        has_gap_since_last: true,
        failed: false,
    };
    emitter.emit_children(arena.node_children(arena.root));
    if emitter.failed {
        return None;
    }
    emitter.offset_map.repaired_len = emitter.out.len();
    accepts_grammar_str(rt, &emitter.out).then_some((emitter.out, emitter.offset_map))
}

fn collect_healthy_slices(
    rt: &CompiledGrammarRuntime,
    arena: &SyntaxArena,
    src: &str,
) -> Vec<(usize, usize, String)> {
    let mut maximal = Vec::new();
    let mut stack = vec![arena.root];
    while let Some(node_id) = stack.pop() {
        for &ch in arena.node_children(node_id).iter().rev() {
            let Some(cid) = ch.as_node() else {
                continue;
            };
            let n = arena.node(cid);
            if n.kind == GRAMMAR_ERROR_KIND {
                continue;
            }
            if n.has_error() {
                stack.push(cid);
            } else {
                let (start, end) = arena.node_trimmed_range(cid);
                if end > start
                    && let Some(slice) = src.get(start..end)
                {
                    maximal.push((start, end, slice.to_owned()));
                }
            }
        }
    }

    let mut accepted: Vec<(usize, usize, String)> = maximal
        .iter()
        .filter(|(_, _, slice)| accepts_grammar_str(rt, slice))
        .cloned()
        .collect();
    if !accepted.is_empty() {
        accepted.sort_by_key(|(s, e, _)| (*s, *e));
        accepted.dedup();
        return accepted;
    }
    maximal.sort_by_key(|(s, e, _)| (*s, *e));
    maximal.dedup();
    maximal
}

/// Single LR-state-valid completion candidate returned by [`expected_terminals_at`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CompletionCandidate {
    /// Human-readable completion label (literal text or lexical token class name).
    pub label: String,
    /// Candidate classification (`"keyword"`, `"operator"`, `"punctuation"`, or `"token"`).
    pub kind: String,
    /// Text to insert when accepting this candidate.
    pub insert_text: String,
}

/// Returns all LR-state-valid completion candidates at `byte_offset` in `src` for `grammar`.
///
/// Replays the context-aware LR(1) prefix up to `byte_offset` (stopping before any partial token
/// straddling `byte_offset` and applying CPCT+/sync recovery for earlier syntax errors), then
/// inspects every terminal in `0..num_terms` and keeps only those that validly `Shift` directly or
/// via simulated `Reduce -> Goto -> ... -> Shift` on a cloned stack, stripping `Eof` and internal
/// `__` tokens and deduplicating deterministically.
#[must_use]
pub fn expected_terminals_at(
    grammar: &CoreGrammar,
    src: &str,
    byte_offset: usize,
) -> Vec<CompletionCandidate> {
    let rt = grammar.runtime_cache.runtime(grammar);
    if rt.unsupported_dfa_error.is_some() {
        return Vec::new();
    }
    let state_stack = replay_lr_prefix_to_offset(&rt, src, byte_offset);
    let valid_tids = rt.valid_next_terminals(&state_stack);
    let mut by_label: BTreeMap<String, CompletionCandidate> = BTreeMap::new();
    for tid in valid_tids {
        match &rt.table.cfg.terms[tid] {
            CfgTerm::Eof => {}
            CfgTerm::Lit(lit) => {
                let kind = classify_grammar_literal(lit).to_owned();
                by_label.insert(
                    lit.clone(),
                    CompletionCandidate {
                        label: lit.clone(),
                        kind,
                        insert_text: lit.clone(),
                    },
                );
            }
            CfgTerm::Tok(name) => {
                by_label
                    .entry(name.clone())
                    .or_insert_with(|| CompletionCandidate {
                        label: name.clone(),
                        kind: "token".to_owned(),
                        insert_text: name.clone(),
                    });
            }
        }
    }
    by_label.into_values().collect()
}

/// Overload of [`expected_terminals_at`] accepting a parsed lossless [`CstTree`].
#[must_use]
pub fn expected_terminals_at_cst(
    grammar: &CoreGrammar,
    cst: &CstTree,
    byte_offset: usize,
) -> Vec<CompletionCandidate> {
    let src = unparse_cst(cst);
    expected_terminals_at(grammar, &src, byte_offset)
}

struct VecLrStack<'a>(&'a mut Vec<usize>);

impl LrStack for VecLrStack<'_> {
    fn top(&self) -> usize {
        *self.0.last().unwrap_or(&0)
    }

    fn state_below(&self, n: usize) -> Option<usize> {
        let len = self.0.len();
        (len > n).then(|| self.0[len - 1 - n])
    }

    fn reduce(&mut self, _prod_idx: usize, pop_n: usize, goto_state: usize) {
        self.0.truncate(self.0.len() - pop_n);
        self.0.push(goto_state);
    }

    fn shift(&mut self, state: usize) {
        self.0.push(state);
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "context-aware LR(1) prefix replay with mid-token stop and CPCT+/sync recovery"
)]
fn replay_lr_prefix_to_offset(
    rt: &CompiledGrammarRuntime,
    src: &str,
    byte_offset: usize,
) -> Vec<usize> {
    const MAX_PREFIX_REPAIRS: usize = 16;
    let mut cursor = byte_offset.min(src.len());
    while cursor > 0 && !src.is_char_boundary(cursor) {
        cursor -= 1;
    }

    let mut state_stack: Vec<usize> = Vec::with_capacity(64);
    state_stack.push(0);
    let mut tok_start = rt.skip_trivia_fast(src, 0);
    if tok_start >= cursor || rt.has_unterminated_block_comment_at(src, tok_start) {
        return state_stack;
    }

    let mut cached_la: Option<(u32, Option<(usize, usize)>)> = None;
    let mut repairs = 0usize;
    let mut steps = 0usize;
    let max_steps = lr_step_budget(rt, cursor);

    while tok_start < cursor && steps < max_steps {
        steps += 1;
        let state = *state_stack.last().unwrap_or(&0);
        let cur_cls = rt.lex_class[state];
        let tok_res = match cached_la {
            Some((cls, res)) if cls == cur_cls => res,
            _ => {
                let res = rt.scan_token_at(state, src, tok_start);
                cached_la = Some((cur_cls, res));
                res
            }
        };

        // Cursor lies strictly inside the scanned token: stop before shifting it so completions
        // reflect the position where this token begins.
        if let Some((_, tok_end)) = tok_res
            && tok_end > cursor
        {
            break;
        }

        let action = tok_res.map_or(PackedAction::Error, |(tid, _)| rt.action(state, tid));
        match (tok_res, action) {
            (Some((tid, next_pos)), PackedAction::Shift(next_state)) => {
                let text = src.get(tok_start..next_pos).unwrap_or("");
                if !rt.token_val_is_valid(tid, text) {
                    break;
                }
                state_stack.push(next_state as usize);
                tok_start = rt.skip_trivia_fast(src, next_pos);
                cached_la = None;
                if tok_start >= cursor || rt.has_unterminated_block_comment_at(src, tok_start) {
                    break;
                }
            }
            (_, PackedAction::Reduce(prod_idx_u32)) => {
                let prod = &rt.table.cfg.prods[prod_idx_u32 as usize];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || matches!(prod.action, CfgAction::Accept) {
                    break;
                }
                state_stack.truncate(state_stack.len() - pop_n);
                let top = *state_stack.last().unwrap_or(&0);
                let Some(next_state) = rt.goto(top, prod.lhs) else {
                    break;
                };
                state_stack.push(next_state);
            }
            (_, PackedAction::Accept) => break,
            (scanned_opt, _) => {
                let is_partial_at_cursor = match scanned_opt {
                    Some((_, end)) => end >= cursor,
                    None => !src
                        .get(tok_start..cursor)
                        .unwrap_or("")
                        .as_bytes()
                        .iter()
                        .any(u8::is_ascii_whitespace),
                };
                if is_partial_at_cursor || repairs >= MAX_PREFIX_REPAIRS {
                    break;
                }
                repairs += 1;
                if let Some(op) = find_cpct_repair(rt, &state_stack, src, tok_start) {
                    match op {
                        CpctOp::Insert(tid) => {
                            let mut st = VecLrStack(&mut state_stack);
                            if apply_insert(rt, &mut st, tid, CPCT_INSERT_REDUCE_BUDGET) {
                                cached_la = None;
                                continue;
                            }
                        }
                        CpctOp::Delete => {
                            if let Some(del_end) = delete_extent(rt, state, src, tok_start)
                                && del_end > tok_start
                            {
                                tok_start = rt.skip_trivia_fast(src, del_end);
                                cached_la = None;
                                continue;
                            }
                        }
                    }
                }
                if let Some((sync_pos, unwind_depth)) =
                    find_sync_recovery(rt, &state_stack, src, tok_start)
                    && sync_pos < cursor
                {
                    state_stack.truncate(unwind_depth);
                    tok_start = rt.skip_trivia_fast(src, sync_pos);
                    cached_la = None;
                    continue;
                }
                break;
            }
        }
    }

    state_stack
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;

    fn sample_arith_grammar() -> CoreGrammar {
        let spec = r#"
enum Expr { Lit(Int), Add(Expr, Expr), Mul(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    #[skip] BlockComment = "/\\*([^*]|\\*+[^*/])*\\*+/",
    Num: Int = "[0-9]+",
}
grammar Arith: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
    a "*" b <-> Expr::Mul(a, b);
    "(" e ")" <-> e;
    precedence {
        left Expr::Mul;
        left Expr::Add;
    }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate arith grammar");
        core.into_data()
            .grammars
            .into_iter()
            .next()
            .expect("Arith grammar")
    }

    #[test]
    fn grammar_resilient_cst_is_lossless_recovers_with_cpct_and_formats_generically() {
        let g = sample_arith_grammar();
        // 1. Valid input with comments & messy spacing: lossless CST + generic formatting!
        let messy = "/* header */ 1   +  (2  *   3) // trailing\n";
        let ok = parse_grammar_cst_resilient(&g, messy);
        assert!(ok.is_ok(), "diagnostics: {:?}", ok.diagnostics);
        assert_eq!(ok.arena.full_text(), messy, "valid CST must be 100% lossless");

        let formatted = format_grammar_source(&g, messy).expect("generic format");
        assert!(formatted.contains("1 + (2 * 3)"), "got: {formatted}");
        assert!(formatted.contains("/* header */"), "got: {formatted}");
        assert!(formatted.contains("// trailing"), "got: {formatted}");

        // 2. Broken input (`1 + + 2`): CPCT+ recovers cleanly and preserves every byte losslessly!
        let broken = "1 + + 2\n";
        let rec = parse_grammar_cst_resilient(&g, broken);
        assert!(!rec.is_ok(), "broken input must emit CPCT+ diagnostic");
        assert_eq!(
            rec.arena.full_text(),
            broken,
            "error-recovered CST must preserve 100% of original bytes"
        );
        assert!(
            rec.diagnostics.iter().any(|d| d.repair.contains("delete") || d.repair.contains("insert")),
            "expected CPCT+ repair: {:?}",
            rec.diagnostics
        );
    }

    const DIFF_KORE_SPEC: &str = r#"
enum KoreDef { Def(Str, List<KoreSentence>) }
enum KoreSentence { Import(Str), Sort(Str), Axiom(Str, List<Str>, List<Str>) }
tokens KoreLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
    StrLit: Str = "\"[^\"]*\"",
}
grammar Kore: KoreLex <-> KoreDef {
    KoreDef {
        "module" Ident(name) sentences:KoreSentence* "endmodule" <-> KoreDef::Def(name, sentences);
    }
    KoreSentence {
        "import" Ident(m) <-> KoreSentence::Import(m);
        "sort" Ident(s) <-> KoreSentence::Sort(s);
        "axiom" "{" Ident(r) "}" "(" args:{Ident ","}* ")" "[" attrs:{StrLit ","}* "]" <-> KoreSentence::Axiom(r, args, attrs);
    }
}
"#;

    const DIFF_ML_SPEC: &str = r##"
enum MlMod { Mod(List<MlDecl>) }
enum MlDecl { Val(Str, MlExpr) }
enum MlExpr { Var(Str), Int(Int), Add(MlExpr, MlExpr), Let(Str, MlExpr, MlExpr) }
tokens MlLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] HashComment = "#[^\n]*",
    Num: Int = "[0-9]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
grammar MiniML: MlLex <-> MlMod {
    MlMod {
        decls:MlDecl* <-> MlMod::Mod(decls);
    }
    MlDecl {
        "val" Ident(n) "=" body:MlExpr ";" <-> MlDecl::Val(n, body);
    }
    MlExpr {
        Num(n) <-> MlExpr::Int(n);
        Ident(x) <-> MlExpr::Var(x);
        a "+" b <-> MlExpr::Add(a, b);
        "let" Ident(x) "=" val:MlExpr "in" body:MlExpr <-> MlExpr::Let(x, val, body);
        precedence {
            left MlExpr::Add;
            right MlExpr::Let;
        }
    }
}
"##;

    const FMT32_SPEC: &str = r#"
enum Ty { Name(Str), App(Str, Ty), Shr(Str, Str) }
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Ident: Str = "[A-Za-z]+", }
grammar G: Lex <-> Ty {
    Ident(n) <-> Ty::Name(n);
    Ident(n) "<" t ">" <-> Ty::App(n, t);
    Ident(a) ">>" Ident(b) <-> Ty::Shr(a, b);
}
"#;

    #[test]
    fn fmt32_chain_class_covers_reduce_chain_predecessors() {
        let g = first_grammar(FMT32_SPEC);
        let rt = g.runtime_cache.runtime(&g);
        assert!(rt.chain_widens.iter().any(|&w| w), "S_close must inherit S_id's class");
        let src = "A<B<C> >\n";
        let parsed = parse_grammar_cst_with_runtime(&rt, src, false);
        assert!(parsed.is_ok(), "{:?}", parsed.diagnostics);
        let mut closers = 0;
        for (i, t) in parsed.arena.tokens.iter().enumerate() {
            let id = TokenId(u32::try_from(i).expect("token index"));
            if parsed.arena.token_text(id) != ">" {
                continue;
            }
            closers += 1;
            assert_ne!(t.lr_state, ARENA_NO_LR_STATE);
            let st = usize::from(t.lr_state);
            assert_eq!(rt.scan_token_at(st, ">>", 0), Some((usize::from(t.term_id), 1)));
            assert!(
                rt.tokens_merge_in_chain(t.lr_state, t.term_id, ">", ">", None),
                "chain class of the `>`-shifting state must contain `>>`"
            );
        }
        assert_eq!(closers, 2);
    }

    #[test]
    fn fmt32_formatter_keeps_space_between_closing_angles_and_output_reparses() {
        let g = first_grammar(FMT32_SPEC);
        let rt = g.runtime_cache.runtime(&g);
        let out = format_grammar_source(&g, "A<B<C> >\n").expect("format");
        assert!(out.contains("> >"), "closing angles must stay split: {out:?}");
        assert!(parse_grammar_cst_with_runtime(&rt, &out, false).is_ok(), "{out:?}");
    }

    #[test]
    fn fmt32_trivia_rebuild_refuses_glued_closing_angles() {
        let g = first_grammar(FMT32_SPEC);
        let rt = g.runtime_cache.runtime(&g);
        let before = parse_grammar_cst_with_runtime(&rt, "A<B<C> >\n", false);
        assert!(before.is_ok());
        assert!(rebuild_cst_for_trivia_rewrite(&rt, &before, "A<B<C>>\n").is_none());
        assert!(!parse_grammar_cst_with_runtime(&rt, "A<B<C>>\n", false).is_ok());
        let respaced = rebuild_cst_for_trivia_rewrite(&rt, &before, "A < B < C > >\n")
            .expect("pure trivia rewrite keeps every chain scan");
        assert_eq!(
            respaced.arena,
            parse_grammar_cst_with_runtime(&rt, "A < B < C > >\n", false).arena
        );
    }

    #[test]
    fn cactus_stack_shares_base_and_pops_through_it() {
        let base = [0usize, 4, 7];
        let mut c = Cactus {
            base: &base,
            nodes: Vec::new(),
        };
        let root = CactusRef {
            base_len: 3,
            top: CACTUS_NIL,
        };
        assert_eq!(c.top(root), Some(7));
        let a = c.push(root, 9);
        let b = c.push(a, 11);
        assert_eq!(c.top(b), Some(11));
        assert_eq!(c.top(a), Some(9));
        let popped = c.pop(b, 3).expect("pop into base");
        assert_eq!(c.top(popped), Some(4));
        assert!(c.pop(b, 6).is_none());
        let sibling = c.push(popped, 5);
        assert_eq!(c.top(sibling), Some(5));
        assert_eq!(c.top(b), Some(11), "sibling push never mutates an existing stack");
    }

    #[test]
    fn cpct_insert_repairs_always_shift_a_ghost_token() {
        let g = sample_arith_grammar();
        for src in ["(1 + 2\n", "1 +\n", "(1 * (2 + 3)\n"] {
            let rec = parse_grammar_cst_resilient(&g, src);
            assert_eq!(rec.arena.full_text(), src);
            let inserts = rec
                .diagnostics
                .iter()
                .filter(|d| d.repair.starts_with("insert "))
                .count();
            let ghosts = rec
                .arena
                .nodes
                .iter()
                .filter(|n| n.kind == GRAMMAR_ERROR_KIND && n.child_len == 0)
                .count();
            assert!(ghosts >= inserts, "{src:?}: {inserts} inserts but {ghosts} ghosts");
        }
    }

    #[test]
    fn cpct_deletes_unscannable_bytes() {
        let g = sample_arith_grammar();
        let rec = parse_grammar_cst_resilient(&g, "1 + @ 2\n");
        assert_eq!(rec.arena.full_text(), "1 + @ 2\n");
        assert!(
            rec.diagnostics.iter().any(|d| d.repair == "delete `@`"),
            "{:?}",
            rec.diagnostics
        );
        let rt = g.runtime_cache.runtime(&g);
        assert_eq!(delete_extent(&rt, 0, "@ 2", 0), Some(1));
        assert_eq!(delete_extent(&rt, 0, "  ", 0), None);
    }

    #[test]
    fn lex_switched_token_records_no_lr_state() {
        assert_eq!(arena_shift_lr_state(7, false), 7);
        assert_eq!(arena_shift_lr_state(7, true), ARENA_NO_LR_STATE);
        assert_eq!(arena_shift_lr_state(usize::from(u16::MAX) + 1, false), ARENA_NO_LR_STATE);
    }

    #[test]
    fn universal_class_catches_partial_overlap_merges() {
        let g = first_grammar(
            r#"
enum E { Lt(Int, Int), Cmp(Int, Int), Ge(Int, Int) }
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Num: Int = "[0-9]+", }
grammar G: Lex <-> E {
    Num(a) "<" Num(b) <-> E::Lt(a, b);
    Num(a) "<=>" Num(b) <-> E::Cmp(a, b);
    Num(a) "=>=" Num(b) <-> E::Ge(a, b);
}
"#,
        );
        let rt = g.runtime_cache.runtime(&g);
        assert!(rt.tokens_merge_under_lexer("<", "=>=", None), "`<=>=` scans `<=>`");
        assert!(!rt.tokens_merge_under_lexer("<", "1", None));
        assert!(rt.tokens_merge_under_lexer("1", "2", None));
        assert_eq!(rt.scan_token_in_class(rt.universal_class, "<=>=", 0).map(|(_, e)| e), Some(3));
    }

    fn first_grammar(spec: &str) -> CoreGrammar {
        elaborate_spec(spec)
            .expect("elaborate differential grammar")
            .into_data()
            .grammars
            .into_iter()
            .next()
            .expect("one grammar")
    }

    fn assert_green_matches_lr(g: &CoreGrammar, src: &str) {
        let reference = parse_cst_lr(g, src);
        let green = cst_tree_from_green(g, src);
        assert_eq!(
            green.is_some(),
            reference.is_some(),
            "acceptance differs on {src:?}"
        );
        let (Some(reference), Some(green)) = (reference, green) else {
            return;
        };
        assert_eq!(green.tokens, reference.tokens, "tokens/trivia differ on {src:?}");
        assert_eq!(green.trailing_trivia, reference.trailing_trivia, "trailing trivia on {src:?}");
        assert_eq!(green.ast, reference.ast, "AST differs on {src:?}");
        let multiset = |v: &[String]| {
            let mut m: BTreeMap<String, usize> = BTreeMap::new();
            for k in v {
                *m.entry(k.clone()).or_default() += 1;
            }
            m
        };
        assert_eq!(
            multiset(&green.fired_productions),
            multiset(&reference.fired_productions),
            "fired production multiset differs on {src:?}"
        );
        assert_eq!(green.root_span, reference.root_span, "root span on {src:?}");
        assert_eq!(green.nodes, reference.nodes, "node spans differ on {src:?}");
        assert_eq!(green, reference, "CstTree differs on {src:?}");
        assert_eq!(unparse_cst(&green), src);
    }

    #[test]
    fn green_cst_adapter_is_zero_diff_against_parse_cst_lr() {
        let arith = sample_arith_grammar();
        for src in [
            "1",
            "  7  ",
            "1+2*3",
            "/* header */ 1   +  (2  *   3) // trailing\n",
            "((1))",
            "1 * 2 + 3 * 4 + 5",
            "1 /* a */ + /* b */ 2 // c",
            "\n\n 42 \n",
        ] {
            assert_green_matches_lr(&arith, src);
        }

        let kore = first_grammar(DIFF_KORE_SPEC);
        for src in [
            "module M endmodule",
            "module  M  import  A  import  B  sort  S  axiom { R } ( x , y ) [ \"a\" , \"b\" ]  endmodule\n",
            "module M axiom{R}()[] endmodule",
            "module M axiom{R}(x)[\"only\"] sort T endmodule",
        ] {
            assert_green_matches_lr(&kore, src);
        }

        let ml = first_grammar(DIFF_ML_SPEC);
        for src in [
            "",
            "   \n",
            "# only a comment\n",
            "val f = let x = 1 in x + y + 2 ; # tail\n",
            "val a = 1; val b = a + a; val c = let q = b in q;",
        ] {
            assert_green_matches_lr(&ml, src);
        }
        let mut long = String::new();
        for i in 0..2_000 {
            let _ = std::fmt::Write::write_fmt(&mut long, format_args!("val v{i} = {i} + v{i};\n"));
        }
        assert_green_matches_lr(&ml, &long);
    }

    #[test]
    fn green_cst_adapter_refuses_exactly_where_parse_cst_lr_refuses() {
        let arith = sample_arith_grammar();
        for src in ["1 + + 2", "1 + /* unterminated", "(1", "1 2", "", "+"] {
            assert_green_matches_lr(&arith, src);
            assert!(cst_tree_from_green(&arith, src).is_none(), "{src:?} must be refused");
        }
        let ml = first_grammar(DIFF_ML_SPEC);
        for src in ["val = 1;", "val x = 1", "val x = let in 2;"] {
            assert_green_matches_lr(&ml, src);
            assert!(cst_tree_from_green(&ml, src).is_none(), "{src:?} must be refused");
        }
    }

    #[test]
    fn format_block_validates_kore_grammar_and_isolates_world1_digest() {
        let base_spec = r#"
enum KoreDef { Def(Str, List<KoreSentence>) }
enum KoreSentence {
    Import(Str),
    Sort(Str),
    Axiom(Str, List<Str>, List<Str>),
}
tokens KoreLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
    StrLit: Str = "\"[^\"]*\"",
}
grammar Kore: KoreLex <-> KoreDef {
    KoreDef {
        "module" Ident(name) sentences:KoreSentence* "endmodule" <-> KoreDef::Def(name, sentences);
    }
    KoreSentence {
        "import" Ident(m) <-> KoreSentence::Import(m);
        "sort" Ident(s) <-> KoreSentence::Sort(s);
        "axiom" "{" Ident(r) "}" "(" args:{Ident ","}* ")" "[" attrs:{StrLit ","}* "]" <-> KoreSentence::Axiom(r, args, attrs);
    }
"#;
        let without_fmt = format!("{base_spec}}}\n");
        let with_fmt = format!(
            "{base_spec}
    format {{
        blank_line KoreDef::Def.sentences;
        group KoreSentence::Import;
        group KoreSentence::Sort;
        tight_before \",\", \"{{\", \"(\";
        tight_inside \"{{\" \"}}\";
        tight_inside \"[\" \"]\";
    }}
}}
"
        );

        let core_no_fmt = elaborate_spec(&without_fmt).expect("elaborate without format");
        let core_with_fmt = elaborate_spec(&with_fmt).expect("elaborate with format");
        let g_no_fmt = &core_no_fmt.grammars[0];
        let g_with_fmt = &core_with_fmt.grammars[0];

        // World-1 isolation: `format { ... }` MUST NOT change `canon_core_grammar` or `world1_digest`!
        assert_eq!(
            crate::lang::core_hash::canon_core_grammar(g_no_fmt),
            crate::lang::core_hash::canon_core_grammar(g_with_fmt),
            "format block must be strictly World-2 isolated from canon_core_grammar"
        );
        assert_eq!(
            crate::lang::core_hash::canon_core_world1(&core_no_fmt),
            crate::lang::core_hash::canon_core_world1(&core_with_fmt),
            "format block must not perturb world1_digest"
        );
        assert_ne!(
            g_no_fmt.fmt_policy_blake3(),
            g_with_fmt.fmt_policy_blake3(),
            "World-2 fmt_policy_blake3 must change when format block changes"
        );

        let messy = "module  M  import  A  import  B  sort  S  axiom { R } ( x , y ) [ \"a\" , \"b\" ]  endmodule\n";
        let det = format_grammar_source_detailed(g_with_fmt, messy).expect("format KORE");
        assert!(det.formatted.contains("import A\nimport B\n\nsort S\n"), "{}", det.formatted);
        assert!(det.formatted.contains("axiom{R}(x, y) [\"a\", \"b\"]"), "{}", det.formatted);
        let axiom_key = grammar_production_labels(g_with_fmt)
            .into_iter()
            .find(|k| k.contains("\"axiom\"") && k.ends_with("=> Axiom"))
            .expect("per-production coverage key for the `axiom` rule");
        assert!(
            det.coverage.prods_hit.contains(&axiom_key),
            "{axiom_key:?} not in {:?}",
            det.coverage.prods_hit
        );

        // Static validation: invalid constructor / field in `format { ... }` must be refused!
        let bad_fmt = format!(
            "{base_spec}
    format {{
        blank_line KoreDef::DoesNotExist.sentences;
    }}
}}
"
        );
        let err = elaborate_spec(&bad_fmt).expect_err("unknown format target must fail");
        assert!(
            err.to_string().contains("invalid-format-target")
                || err.to_string().contains("unknown constructor"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn format_block_validates_brace_free_ml_grammar() {
        let ml_spec = r#"
enum MlMod { Mod(List<MlDecl>) }
enum MlDecl { Val(Str, MlExpr) }
enum MlExpr {
    Var(Str),
    Int(Int),
    Add(MlExpr, MlExpr),
    Let(Str, MlExpr, MlExpr),
    If(MlExpr, MlExpr, MlExpr),
}
tokens MlLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
grammar MiniML: MlLex <-> MlMod {
    MlMod {
        decls:MlDecl* <-> MlMod::Mod(decls);
    }
    MlDecl {
        "val" Ident(n) "=" body:MlExpr ";" <-> MlDecl::Val(n, body);
    }
    MlExpr {
        Num(n) <-> MlExpr::Int(n);
        Ident(x) <-> MlExpr::Var(x);
        a "+" b <-> MlExpr::Add(a, b);
        "let" Ident(x) "=" val:MlExpr "in" body:MlExpr <-> MlExpr::Let(x, val, body);
        "if" c:MlExpr "then" then_br:MlExpr "else" else_br:MlExpr <-> MlExpr::If(c, then_br, else_br);
        precedence {
            left MlExpr::Add;
            right MlExpr::Let, MlExpr::If;
        }
    }
    format {
        blank_line MlMod::Mod.decls;
        indent MlExpr::Let.body, MlExpr::If.then_br, MlExpr::If.else_br;
        tight_before ";";
    }
}
"#;
        let core = elaborate_spec(ml_spec).expect("elaborate MiniML");
        let g = &core.grammars[0];
        let messy = "val  f  =  let  x  =  1  in  if  x  then  x  +  1  else  2 ;  val  g  =  3 ;\n";
        let out = format_grammar_source(g, messy).expect("format MiniML");
        assert!(
            out.contains("let x = 1 in\n    if x then\n        x + 1\n    else\n        2"),
            "expected indented brace-free ML layout, got:\n{out}"
        );
        assert!(out.contains(";\n\nval g = 3;\n"), "expected blank line between decls:\n{out}");
        assert!(
            !reachable_terminal_pairs(g).is_empty(),
            "LR(1) reachable terminal pairs must be populated"
        );
    }

    #[test]
    fn non_c_style_hash_and_dash_comments_are_never_silently_dropped() {
        let hash_spec = r##"
enum Stmt { Let(Str, Int) }
enum Mod { Prog(List<Stmt>) }
tokens PyLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] #[highlight(comment)] HashComment = "#[^\n]*",
    Ident : Str = "[a-zA-Z_][a-zA-Z0-9_]*",
    Num : Int = "[0-9]+",
}
grammar PyLang : PyLex <-> Mod {
    Mod {
        stmts:Stmt* <-> Mod::Prog(stmts);
    }
    Stmt {
        "val" Ident(n) "=" Num(v) ";" <-> Stmt::Let(n, v);
    }
    format {
        line Mod::Prog.stmts;
        tight_before ";";
    }
}
"##;
        let core = elaborate_spec(hash_spec).expect("elaborate PyLang");
        let g = &core.grammars[0];
        let src = "# important invariant\nval   x  =  1 ; # trailing note\nval y = 2;\n";
        let out = format_grammar_source(g, src).expect("format PyLang");
        assert!(
            out.contains("# important invariant") && out.contains("# trailing note"),
            "hash comments must be preserved verbatim, got:\n{out}"
        );
        assert_eq!(
            out,
            "# important invariant\nval x = 1; # trailing note\nval y = 2;\n"
        );
    }

    #[test]
    fn cpct_delete_preserves_lr_stack_lockstep_and_valid_tree() {
        let g = sample_arith_grammar();
        let rec = parse_grammar_cst_resilient(&g, "1 + + 2\n");
        assert_eq!(rec.arena.full_text(), "1 + + 2\n");
        assert!(!rec.diagnostics.is_empty());
        let non_eof: Vec<_> = rec
            .arena
            .node_children(rec.arena.root)
            .iter()
            .filter(|el| {
                el.as_token()
                    .is_none_or(|tid| rec.arena.token(tid).kind != GRAMMAR_EOF_KIND)
            })
            .collect();
        assert_eq!(
            non_eof.len(),
            1,
            "expected single top-level Expr::Add node without orphaned Lit(1), got {} children",
            non_eof.len()
        );
    }

    #[test]
    fn dfa_guided_hex_unparse_handles_fixed_widths_uppercase_signed_and_even_bytes() {
        let src = r#"
enum H {
    Len3(U32),
    Len8(U32),
    Len40(U256),
    Up(U32),
    Signed(Int),
    Even(U32),
}
tokens HexLex {
    #[skip] Ws = "[ \t\r\n]+",
    Hex3: U32 = "0x[0-9a-f]{3}",
    Hex8: U32 = "0x[0-9a-f]{8}",
    Hex40: U256 = "0x[0-9a-f]{40}",
    HexUp: U32 = "0x[0-9A-F]+",
    HexSigned: Int = "-?0x[0-9a-f]+",
    HexEven: U32 = "0x([0-9a-f]{2})+",
}
grammar HexG: HexLex <-> H {
    "a" Hex3(v) <-> H::Len3(v);
    "b" Hex8(v) <-> H::Len8(v);
    "c" Hex40(v) <-> H::Len40(v);
    "d" HexUp(v) <-> H::Up(v);
    "e" HexSigned(v) <-> H::Signed(v);
    "f" HexEven(v) <-> H::Even(v);
}
"#;
        let g = first_grammar(src);
        assert_eq!(
            unparse_token_val(&g, "Hex3", &Val::Int(crate::lang::core_ir::IntWidth::U32, 1)),
            Some("0x001".to_owned())
        );
        assert_eq!(
            unparse_token_val(&g, "Hex8", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0xff)),
            Some("0x000000ff".to_owned())
        );
        assert_eq!(
            unparse_token_val(
                &g,
                "Hex40",
                &Val::U256(crate::lang::u256::KayoU256::from_u64(0xab)),
            ),
            Some(format!("0x{}ab", "0".repeat(38)))
        );
        assert_eq!(
            unparse_token_val(&g, "HexUp", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0xbeef)),
            Some("0xBEEF".to_owned())
        );
        assert_eq!(
            unparse_token_val(&g, "HexSigned", &Val::Z((-15).into())),
            Some("-0xf".to_owned())
        );
        assert_eq!(
            unparse_token_val(&g, "HexEven", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0x123)),
            Some("0x0123".to_owned())
        );
    }

    #[test]
    fn dfa_native_hex_unparse_handles_alternation_mixed_case_neg_only_and_mod4() {
        // DFA-native hex edge cases: alternation, mixed-case digit classes, negative-only, and mod-4 groups.
        let edge_src = r#"
enum HEdge {
    Alt(U32),
    Mixed(U32),
    NegOnly(Int),
    Mod4(U32),
}
tokens HexEdgeLex {
    #[skip] Ws = "[ \t\r\n]+",
    HexAlt: U32 = "0x0|0x[1-9a-f][0-9a-f]{3}",
    HexMixed: U32 = "0x[0-9][0-9A-F]{3}",
    HexNegOnly: Int = "-0x[0-9a-f]+",
    HexMod4: U32 = "0x([0-9a-f]{4})+",
}
grammar HexEdgeG: HexEdgeLex <-> HEdge {
    "a" HexAlt(v) <-> HEdge::Alt(v);
    "b" HexMixed(v) <-> HEdge::Mixed(v);
    "c" HexNegOnly(v) <-> HEdge::NegOnly(v);
    "d" HexMod4(v) <-> HEdge::Mod4(v);
}
"#;
        let ge = first_grammar(edge_src);
        assert_eq!(
            unparse_token_val(&ge, "HexAlt", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0)),
            Some("0x0".to_owned())
        );
        assert_eq!(
            unparse_token_val(&ge, "HexAlt", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0x1234)),
            Some("0x1234".to_owned())
        );
        assert_eq!(
            unparse_token_val(&ge, "HexMixed", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0x1ab)),
            Some("0x01AB".to_owned())
        );
        assert_eq!(
            unparse_token_val(&ge, "HexNegOnly", &Val::Z((-0x2a).into())),
            Some("-0x2a".to_owned())
        );
        assert_eq!(
            unparse_token_val(&ge, "HexMod4", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0x12)),
            Some("0x0012".to_owned())
        );
        assert_eq!(
            unparse_token_val(&ge, "HexMod4", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0x12345)),
            Some("0x00012345".to_owned())
        );

        // Multi-candidate prefix/sign-case + decimal fallback edge cases.
        let multi_src = r#"
enum HMulti {
    Mix(U32),
    SignPrefix(Int),
    SignCase(Int),
    HexOrNegDec(Int),
}
tokens HexMultiLex {
    #[skip] Ws = "[ \t\r\n]+",
    HexMix: U32 = "0x0|0X[1-9a-f][0-9a-f]*",
    HexSignPrefix: Int = "0x[0-9a-f]+|-0X[0-9A-F]+",
    HexSignCase: Int = "0x[0-9A-F]+|-0x[0-9a-f]+",
    HexOrNegDec: Int = "0x[0-9a-f]+|-[0-9]+",
}
grammar HexMultiG: HexMultiLex <-> HMulti {
    "a" HexMix(v) <-> HMulti::Mix(v);
    "b" HexSignPrefix(v) <-> HMulti::SignPrefix(v);
    "c" HexSignCase(v) <-> HMulti::SignCase(v);
    "d" HexOrNegDec(v) <-> HMulti::HexOrNegDec(v);
}
"#;
        let gm = first_grammar(multi_src);
        assert_eq!(
            unparse_token_val(&gm, "HexMix", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0)),
            Some("0x0".to_owned())
        );
        assert_eq!(
            unparse_token_val(&gm, "HexMix", &Val::Int(crate::lang::core_ir::IntWidth::U32, 0x1a)),
            Some("0X1a".to_owned())
        );
        assert_eq!(
            unparse_token_val(&gm, "HexSignPrefix", &Val::Z((-10).into())),
            Some("-0XA".to_owned())
        );
        assert_eq!(
            unparse_token_val(&gm, "HexSignCase", &Val::Z(10.into())),
            Some("0xA".to_owned())
        );
        assert_eq!(
            unparse_token_val(&gm, "HexSignCase", &Val::Z((-10).into())),
            Some("-0xa".to_owned())
        );
        assert_eq!(
            unparse_token_val(&gm, "HexOrNegDec", &Val::Z(10.into())),
            Some("0xa".to_owned())
        );
        assert_eq!(
            unparse_token_val(&gm, "HexOrNegDec", &Val::Z((-5).into())),
            Some("-5".to_owned())
        );
    }

    #[test]
    fn ws_superset_skip_handles_form_feed_and_vertical_tab_with_fast_path() {
        let src = r#"
enum PairAst { Pair(Str, Str) }
tokens FfLex {
    #[skip] Ws = "[ \t\r\n\x0b\x0c]+",
    Id: Str = "[a-z]+",
}
grammar FfG: FfLex <-> PairAst {
    Id(a) Id(b) <-> PairAst::Pair(a, b);
}
"#;
        let g = first_grammar(src);
        assert!(
            grammar_accepts_str(&g, "a\x0cb"),
            "superset ws skip [ \\t\\r\\n\\x0b\\x0c]+ must still skip \\x0c when has_ws_skip is true"
        );
        assert!(
            grammar_accepts_str(&g, "a\x0bb"),
            "superset ws skip [ \\t\\r\\n\\x0b\\x0c]+ must still skip \\x0b when has_ws_skip is true"
        );
        let cst = parse_grammar_cst_resilient(&g, "a\x0cb\x0c");
        assert!(cst.diagnostics.is_empty(), "diagnostics={:?}", cst.diagnostics);
        assert_eq!(cst.arena.full_text(), "a\x0cb\x0c");
    }

    #[test]
    fn stray_slash_is_not_misclassified_as_block_comment_prefix() {
        let src = r#"
enum Expr {
    Num(Int),
    Div(Expr, Expr),
}
tokens SlashLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Block = "/\\*([^*]|\\*+[^*/])*\\*+/",
    Num: Int = "[0-9]+",
}
grammar SlashG: SlashLex <-> Expr {
    Num(n) <-> Expr::Num(n);
    a "/" b <-> Expr::Div(a, b);
    precedence {
        left Expr::Div;
    }
}
"#;
        let g = first_grammar(src);
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&g, 0, "/ 1"),
            Vec::<String>::new(),
            "stray single `/` must NOT be misclassified as unterminated `/*` block comment"
        );
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&g, 0, "/* unclosed"),
            vec!["comment_0".to_owned()],
            "actual `/*` opener MUST still classify as `comment_0`"
        );
    }

    #[test]
    fn ebnf_sep_helper_states_attribute_lr_errors_to_enclosing_user_nt() {
        let src = r#"
enum Root { Wrap(Inner) }
enum Inner { Items(List<Str>) }
tokens SepLex {
    #[skip] Ws = "[ \t\r\n]+",
    Id: Str = "[a-z]+",
}
grammar SepG: SepLex <-> Root {
    Root {
        "wrap" x:Inner <-> Root::Wrap(x);
    }
    Inner {
        "[" xs:{Id ","}+ "]" <-> Inner::Items(xs);
    }
}
"#;
        let g = first_grammar(src);
        let rt = g.runtime_cache.runtime(&g);
        let classes = rt.reachable_lr_error_nt_classes();
        assert!(
            classes.iter().any(|nt| nt == "Inner"),
            "EBNF sep1 helper states inside `Inner` must attribute `lr_error` to `Inner`, got {classes:?}"
        );
    }

    #[test]
    fn unparse_keeps_parentheses_when_a_nested_nonterminal_is_narrower() {
        let src = |narrow: &str| {
            format!(
                r#"
enum Tail {{ Call(Str), Lit(Str) }}
enum Ex {{ Var(Str), App(Str, Tail), And(Ex, Ex), Or(Ex, Ex) }}
tokens NLex {{
    #[skip] Ws = "[ \t\r\n]+",
    Id: Str = "[a-z]+",
}}
grammar NG: NLex <-> Ex {{
    Cond -> Ex {{
        "(" e:Full ")" <-> e;
        Id(x) <-> Ex::Var(x);
        Id(f) "::" t:NarrowTail <-> Ex::App(f, t);
        a "&&" b <-> Ex::And(a, b);
        a "||" b <-> Ex::Or(a, b);
        precedence {{ left Ex::And; left Ex::Or; }}
    }}
    Full -> Ex {{
        "(" e ")" <-> e;
        Id(x) <-> Ex::Var(x);
        Id(f) "::" t:FullTail <-> Ex::App(f, t);
        a "&&" b <-> Ex::And(a, b);
        a "||" b <-> Ex::Or(a, b);
        precedence {{ left Ex::And; left Ex::Or; }}
    }}
    NarrowTail -> Tail {{ {narrow} }}
    FullTail -> Tail {{
        "(" Id(x) ")" <-> Tail::Call(x);
        "[" Id(x) "]" <-> Tail::Lit(x);
    }}
}}
"#
            )
        };
        let g = first_grammar(&src(r#""(" Id(x) ")" <-> Tail::Call(x);"#));
        let ast = parse_cst_lr(&g, "a && (b || c)").expect("parses").ast;
        let text = unparse_ast(&g, &ast).expect("unparses");
        assert_eq!(parse_cst_lr(&g, &text).expect("reparses").ast, ast, "{text}");

        let wider = first_grammar(&src(r#""<" Id(x) ">" <-> Tail::Call(x);"#));
        assert_eq!(find_bracket_delims(&wider, &wider.nonterms[0]), None);
    }

    #[test]
    fn nt_structurally_subsumes_rejects_permuted_args_and_handles_diamonds() {
        let src_perm = r#"
enum Pair { Mk(Str, Str) }
tokens PLex {
    #[skip] Ws = "[ \t\r\n]+",
    Id: Str = "[a-z]+",
}
grammar PG: PLex <-> Pair {
    Sup -> Pair {
        Id(a) "," Id(b) <-> Pair::Mk(a, b);
    }
    Sub -> Pair {
        Id(a) "," Id(b) <-> Pair::Mk(b, a);
    }
}
"#;
        let gp = first_grammar(src_perm);
        let mut active = BTreeSet::new();
        let mut memo = BTreeMap::new();
        assert!(
            !nt_structurally_subsumes(&gp, &gp.nonterms[0], &gp.nonterms[1], &mut active, &mut memo),
            "permuted constructor args (a, b) vs (b, a) must NOT be treated as subsumed"
        );

        let src_diamond = r#"
enum Leaf { One(Str) }
tokens DLex {
    #[skip] Ws = "[ \t\r\n]+",
    Id: Str = "[a-z]+",
}
grammar DG: DLex <-> Leaf {
    Sup -> Leaf {
        Id(a) <-> Leaf::One(a);
    }
    Sub -> Leaf {
        m1:Mid1 <-> m1;
        m2:Mid2 <-> m2;
    }
    Mid1 -> Leaf {
        x:Base <-> x;
    }
    Mid2 -> Leaf {
        x:Base <-> x;
    }
    Base -> Leaf {
        Id(a) <-> Leaf::One(a);
    }
}
"#;
        let gd = first_grammar(src_diamond);
        let mut active2 = BTreeSet::new();
        let mut memo2 = BTreeMap::new();
        assert!(
            nt_structurally_subsumes(&gd, &gd.nonterms[0], &gd.nonterms[1], &mut active2, &mut memo2),
            "diamond pass-through Sub -> Mid1|Mid2 -> Base must succeed with memoized DFS"
        );

        // Round-5 P1 regression: `r_sub.level == 0` must NOT match a `r_sup.level > 0`
        // (e.g. `non_assoc`) rule in `sup`, because `Sup` can reject forms `Sub` accepts!
        let src_non_assoc = r#"
enum E { Num(Int), Neg(E) }
tokens NLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar NG: NLex <-> E {
    Sup -> E {
        Num(n) <-> E::Num(n);
        "-" a:Sup <-> E::Neg(a);
        precedence {
            non_assoc E::Neg;
        }
    }
    Sub -> E {
        Num(n) <-> E::Num(n);
        "-" a:Sub <-> E::Neg(a);
    }
}
"#;
        let gn = first_grammar(src_non_assoc);
        let mut active3 = BTreeSet::new();
        let mut memo3 = BTreeMap::new();
        assert!(
            !nt_structurally_subsumes(&gn, &gn.nonterms[0], &gn.nonterms[1], &mut active3, &mut memo3),
            "level-0 rule in Sub must NOT be subsumed by non_assoc level>0 rule in Sup"
        );
    }

    #[test]
    fn shared_ebnf_helper_attributes_errors_per_enclosing_user_nt_and_ws_overlap_requires_ws() {
        let src = r#"
enum Root { A(A), B(B), C(Str), D }
enum A { Mk(List<Str>) }
enum B { Mk(List<Str>) }
tokens SharedLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Line = "[ \t]*//[^\n]*",
    Id: Str = "[a-z]+",
    BangIdent: Str = "![a-z]+",
}
grammar SharedG: SharedLex <-> Root {
    Root {
        "a" x:A <-> Root::A(x);
        "b" y:B <-> Root::B(y);
        "c" BangIdent(s) <-> Root::C(s);
        "d" "!" <-> Root::D;
    }
    A { "(" xs:{Id ","}+ ")" <-> A::Mk(xs); }
    B { "[" xs:{Id ","}+ "]" <-> B::Mk(xs); }
}
"#;
        let g = first_grammar(src);
        let rt = g.runtime_cache.runtime(&g);
        let classes = rt.reachable_lr_error_nt_classes();
        assert!(
            classes.iter().any(|nt| nt == "A") && classes.iter().any(|nt| nt == "B"),
            "shared EBNF helper must attribute states to both A and B, got {classes:?}"
        );
        // No leading whitespace -> best_ws == 0 -> must NOT falsely mark ws_comment_overlap!
        assert!(
            crate::lang::cst_runtime::grammar_detect_ws_comment_overlaps(&g, "// no leading ws")
                .is_empty(),
            "comment without leading whitespace must NOT trigger ws_comment_overlap"
        );
        assert!(
            !crate::lang::cst_runtime::grammar_detect_ws_comment_overlaps(&g, "  // with ws")
                .is_empty(),
            "comment overlapping leading whitespace MUST trigger ws_comment_overlap"
        );
        // State after `"c"` expects `BangIdent` (not `"!"`), so `"!"` MUST classify as `BangIdent`!
        let c_tid = rt.table.cfg.lit_to_term["c"];
        let crate::lang::cst_runtime::PackedAction::Shift(after_c) = rt.action(0, c_tid) else {
            panic!("expected shift on `c`");
        };
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&g, after_c as usize, "!"),
            vec!["BangIdent".to_owned()],
            "state-active 1-byte token prefix must not be suppressed by a literal active only in another state"
        );
    }

    #[test]
    fn round3_prefix_longest_walk_ocaml_comment_rhs0_helper_and_pure_ws_guard() {
        let src = r#"
enum Root { B(B), H(Str), N(Str), P }
enum B { Mk(List<Str>) }
tokens R3Lex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Line = "//[^\n]*",
    #[skip] Block = "/\*([^*]|\*+[^*/])*\*/",
    #[skip] Ocaml = "\(\*([^*]|\*+[^*)])*\*\)",
    #[skip] WsOrHash = "[ \t]+(#[^\n]*)?",
    Id: Str = "[a-z]+",
    Bin: Str = "0b[01]+",
    Hex: Str = "0x[0-9a-f]+",
}
grammar R3G: R3Lex <-> Root {
    Root {
        "b" y:B <-> Root::B(y);
        "h" Bin(s) <-> Root::H(s);
        "h" Hex(s) <-> Root::N(s);
        "(" ")" <-> Root::P;
    }
    B { xs:{Id ","}+ ":" <-> B::Mk(xs); }
}
"#;
        let g = first_grammar(src);
        let rt = g.runtime_cache.runtime(&g);
        // 1. RHS-position-0 EBNF helper inside `B` must attribute states to `B`, not `Root`.
        let classes = rt.reachable_lr_error_nt_classes();
        assert!(
            classes.iter().any(|nt| nt == "B"),
            "RHS-pos-0 EBNF helper inside B must attribute states to B, got {classes:?}"
        );
        // 2. Longest-walked tie-breaking: on `"/* unclosed"`, Block (comment_1, len 11) beats Line (comment_0, len 1).
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&g, 0, "/* unclosed"),
            vec!["comment_1".to_owned()]
        );
        // 3. Generalized multi-byte comment prefix: OCaml `(* unclosed` is admitted even though `(` is a literal!
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&g, 0, "(* unclosed"),
            vec!["comment_2".to_owned()]
        );
        // 4. Longest-walked token tie-breaking: after `"h"`, on `"0x"`, Hex (walked=2) beats Bin (walked=1).
        let h_tid = rt.table.cfg.lit_to_term["h"];
        let crate::lang::cst_runtime::PackedAction::Shift(after_h) = rt.action(0, h_tid) else {
            panic!("expected shift on `h`");
        };
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&g, after_h as usize, "0x"),
            vec!["Hex".to_owned()]
        );
        // 5. Pure whitespace matched by combined ws/comment skip DFA must NOT mark ws_comment_overlap!
        assert!(
            crate::lang::cst_runtime::grammar_detect_ws_comment_overlaps(&g, "   ").is_empty(),
            "pure whitespace matched by combined ws/comment skip DFA must not mark ws_comment_overlap"
        );
        assert!(
            !crate::lang::cst_runtime::grammar_detect_ws_comment_overlaps(&g, "  # hi").is_empty(),
            "actual comment overlapping leading whitespace must still mark ws_comment_overlap"
        );
    }

    #[test]
    fn parser_multi_arg_option_result_and_none_call_refuse_as_type_mismatch() {
        for bad in [
            "test t { 1 |> Option::Some(2, 3) }",
            "test t { Option::Some(1, 2) }",
            "test t { 1 |> Option::None() }",
            "test t { Option::None() }",
            "test t { 1 |> Result::Ok(2, 3) }",
            "test t { 1 |> Result::Err(2, 3) }",
            "test t { [1] |> List::fold }",
            "test t { List::fold }",
            "test t { [1] |> List::fold([2], 0, |a, b| a + b) }",
            "test t { List::fold([1], 0, 42) }",
        ] {
            let err = elaborate_spec(bad).expect_err(bad);
            assert!(
                matches!(err, crate::lang::span::LangError::Refusal { .. }),
                "expected static type-mismatch refusal (not parse-error) on {bad:?}, got {err:?}"
            );
        }
    }

    #[test]
    fn multi_opener_comment_scans_all_non_ws_lead_bytes_for_unshadowed_prefix() {
        let src = r#"
enum E { Num(Int), Div(E, E) }
tokens MLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Line = "//[^\n]*|--[^\n]*",
    Num: Int = "[0-9]+",
}
grammar MG: MLex <-> E {
    Num(n) <-> E::Num(n);
    a "/" b <-> E::Div(a, b);
}
"#;
        let g = first_grammar(src);
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&g, 0, "-"),
            vec!["comment_0".to_owned()],
            "unshadowed `-` opener in `//|--` must admit `comment_0` even though `/` is a literal"
        );

        // Round-6 P1-2: non-ASCII token & comment lead bytes (`«...»` / `※...`) are admitted.
        let non_ascii_src = r#"
enum Q { Str(Str) }
tokens QLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Note = "※[^\n]*",
    Quoted: Str = "«[^»]*»",
}
grammar QG: QLex <-> Q {
    Quoted(s) <-> Q::Str(s);
}
"#;
        let qg = first_grammar(non_ascii_src);
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&qg, 0, "«unclosed"),
            vec!["Quoted".to_owned()],
            "non-ASCII token opener must be admitted in non_accepting_prefix_allowed"
        );
        // Round-7 P1-2: unrelated non-ASCII char sharing leading UTF-8 byte `0xC2` (`§` = `[0xC2, 0xA7]`)
        // must NOT match mid-UTF-8 byte of `«` (`[0xC2, 0xAB]`).
        assert_eq!(
            crate::lang::cst_runtime::grammar_classify_lex_prefix(&qg, 0, "§"),
            Vec::<String>::new(),
            "mid-UTF-8 partial byte walk must NOT falsely classify unrelated Unicode char"
        );

        // Round-7 P1-1: nested EBNF helper `{Id ","}*` (`__sep0 -> __sep1`) at RHS pos 0 of `B`
        // must attribute states to `B`, NOT get locked out by outer `Root = 0`!
        let sep0_src = r#"
enum Root { B(B) }
enum B { Mk(List<Str>) }
tokens SLex {
    #[skip] Ws = "[ \t\r\n]+",
    Id: Str = "[a-z]+",
}
grammar SG: SLex <-> Root {
    Root { "b" y:B <-> Root::B(y); }
    B { xs:{Id ","}* ":" <-> B::Mk(xs); }
}
"#;
        let sg = first_grammar(sep0_src);
        let srt = sg.runtime_cache.runtime(&sg);
        let sclasses = srt.reachable_lr_error_nt_classes();
        assert!(
            sclasses.iter().any(|nt| nt == "B"),
            "nested `{{Id \",\"}}*` inside B must attribute states to B, got {sclasses:?}"
        );
    }

    #[test]
    fn cst_span_node_fields_populate_named_children_and_match_between_drivers() {
        let ml = first_grammar(DIFF_ML_SPEC);
        let src = "val f = let x = 1 in x + 2;";
        let green = cst_tree_from_green(&ml, src).expect("green CST parse");
        let lr = parse_cst_lr(&ml, src).expect("LR CST parse");
        assert_eq!(green, lr, "green and LR CST drivers must produce identical fields");

        let root = green.nodes.get(&green.root_id).expect("root node");
        let decls_id = *root.fields.get("decls").expect("MlMod::Mod.decls field");
        assert_eq!(root.child_slice(), &[decls_id]);

        let list_node = green.nodes.get(&decls_id).expect("decls list node");
        assert_eq!(list_node.child_slice().len(), 1);
        let first_decl = green
            .nodes
            .get(&list_node.child_slice()[0])
            .expect("MlDecl::Val node");
        let n_id = *first_decl.fields.get("n").expect("MlDecl::Val.n field");
        let body_id = *first_decl.fields.get("body").expect("MlDecl::Val.body field");
        assert_eq!(first_decl.child_slice(), &[n_id, body_id]);
        let n_span = green.nodes.get(&n_id).expect("n node").span;
        assert_eq!(&src[n_span.start..n_span.end], "f");

        let let_node = green.nodes.get(&body_id).expect("MlExpr::Let node");
        let x_id = *let_node.fields.get("x").expect("MlExpr::Let.x field");
        let val_id = *let_node.fields.get("val").expect("MlExpr::Let.val field");
        let let_body_id = *let_node.fields.get("body").expect("MlExpr::Let.body field");
        assert_eq!(let_node.child_slice(), &[x_id, val_id, let_body_id]);
        let x_span = green.nodes.get(&x_id).expect("x node").span;
        assert_eq!(&src[x_span.start..x_span.end], "x");

        // Grouping parentheses via `BracketVar` preserve inner constructor field bindings.
        let arith = sample_arith_grammar();
        let paren_src = "(10 + 20)";
        let paren_cst = cst_tree_from_green(&arith, paren_src).expect("paren CST");
        let paren_root = paren_cst.nodes.get(&paren_cst.root_id).expect("paren root");
        let a_id = *paren_root.fields.get("a").expect("Expr::Add.a preserved through parens");
        let b_id = *paren_root.fields.get("b").expect("Expr::Add.b preserved through parens");
        let a_span = paren_cst.nodes.get(&a_id).expect("a node").span;
        let b_span = paren_cst.nodes.get(&b_id).expect("b node").span;
        assert_eq!(&paren_src[a_span.start..a_span.end], "10");
        assert_eq!(&paren_src[b_span.start..b_span.end], "20");
    }

    #[test]
    fn cpct_ranked_recovery_prefers_longer_horizon_insert_over_delete_and_canonical_tid() {
        // 1. Longer shift-validation horizon beats smaller `tid` at the same minimal repair cost:
        //    `"aaa"` has smaller `tid` than `"bbb"` (declared first), yet inserting `"bbb"`
        //    shifts 6 real tokens cleanly (`1 2 3 4 5 6`) whereas `"aaa"` fails after 3 (`1 2 3`).
        let horizon_spec = r#"
enum Doc { A(Int, Int, Int, Str), B(Int, Int, Int, Int, Int, Int) }
tokens HLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Id: Str = "[a-z]+",
}
grammar HG: HLex <-> Doc {
    "aaa" Num(a) Num(b) Num(c) Id(x) <-> Doc::A(a, b, c, x);
    "bbb" Num(a) Num(b) Num(c) Num(d) Num(e) Num(f) <-> Doc::B(a, b, c, d, e, f);
}
"#;
        let hg = first_grammar(horizon_spec);
        let hrt = hg.runtime_cache.runtime(&hg);
        let aaa_tid = hrt.table.cfg.lit_to_term["aaa"];
        let bbb_tid = hrt.table.cfg.lit_to_term["bbb"];
        assert!(aaa_tid < bbb_tid, "test requires aaa_tid < bbb_tid");
        let chosen = find_cpct_repair(&hrt, &[0], "1 2 3 4 5 6", 0);
        assert_eq!(
            chosen,
            Some(CpctOp::Insert(bbb_tid)),
            "ranked CPCT+ must pick longer shift horizon (`bbb`) over smaller tid (`aaa`)"
        );

        // 2. Canonical `tid` tie-break when cost and horizon are identical (`aaa` vs `bbb` both Accept):
        let tie_spec = r#"
enum Tie { A(Int, Int, Int), B(Int, Int, Int) }
tokens TLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar TG: TLex <-> Tie {
    "aaa" Num(a) Num(b) Num(c) <-> Tie::A(a, b, c);
    "bbb" Num(a) Num(b) Num(c) <-> Tie::B(a, b, c);
}
"#;
        let tg = first_grammar(tie_spec);
        let trt = tg.runtime_cache.runtime(&tg);
        let t_aaa = trt.table.cfg.lit_to_term["aaa"];
        let t_bbb = trt.table.cfg.lit_to_term["bbb"];
        assert!(t_aaa < t_bbb);
        assert_eq!(
            find_cpct_repair(&trt, &[0], "1 2 3", 0),
            Some(CpctOp::Insert(t_aaa)),
            "equal cost and horizon must break ties by canonical tid order"
        );

        // 3. `Insert` preferred over `Delete` when both have cost 1 and identical Accept horizon
        //    (on `"1 + + 2\n"`, both `Insert(Num)` and `Delete('+')` accept cleanly at cost 1):
        let arith = sample_arith_grammar();
        let rec = parse_grammar_cst_resilient(&arith, "1 + + 2\n");
        assert_eq!(rec.arena.full_text(), "1 + + 2\n");
        assert!(
            rec.diagnostics.iter().any(|d| d.repair == "insert Num"),
            "expected Insert(Num) to beat Delete('+') at equal cost & horizon, got {:?}",
            rec.diagnostics
        );
    }

    #[test]
    fn resilient_source_view_handles_clean_repaired_and_healthy_slices() {
        let arith = sample_arith_grammar();
        let clean_src = "1 + (2 * 3)\n";
        let clean = extract_resilient_source_view(&arith, clean_src);
        assert_eq!(clean.repaired_source.as_deref(), Some(clean_src));
        assert!(clean.parse_diagnostics.is_empty());
        assert_eq!(
            clean.healthy_slices,
            vec![(0, clean_src.len(), clean_src.to_owned())]
        );

        // Broken input recoverable via CPCT+ ghost insertion (`"(1 + 2\n"` missing `")"`):
        let missing_paren = "(1 + 2\n";
        let repaired = extract_resilient_source_view(&arith, missing_paren);
        assert!(!repaired.parse_diagnostics.is_empty());
        let rep_src = repaired
            .repaired_source
            .as_deref()
            .expect("expected syntactically valid repaired_source for missing `)`");
        assert!(
            cst_tree_from_green(&arith, rep_src).is_some(),
            "repaired_source must parse cleanly with G_parse_cst: {rep_src:?}"
        );

        // Broken input recoverable via CPCT+ delete (`"1 + @ 2\n"`):
        let stray_char = "1 + @ 2\n";
        let del_view = extract_resilient_source_view(&arith, stray_char);
        assert!(!del_view.parse_diagnostics.is_empty());
        let del_rep = del_view
            .repaired_source
            .as_deref()
            .expect("expected valid repaired_source after deleting `@`");
        assert!(
            cst_tree_from_green(&arith, del_rep).is_some(),
            "repaired_source must parse cleanly: {del_rep:?}"
        );

        // Multi-declaration DSL with a broken middle declaration: healthy slices preserve original
        // byte offsets and parse cleanly with `cst_tree_from_green`!
        let ml = first_grammar(DIFF_ML_SPEC);
        let ml_src = "val a = 1;\nval b = @ @ @ @;\nval c = 3;\n";
        let ml_view = extract_resilient_source_view(&ml, ml_src);
        assert!(!ml_view.parse_diagnostics.is_empty());
        assert!(
            !ml_view.healthy_slices.is_empty(),
            "expected healthy non-error top-level slices for {ml_src:?}"
        );
        for (start, end, slice) in &ml_view.healthy_slices {
            assert_eq!(&ml_src[*start..*end], slice.as_str());
            assert!(
                cst_tree_from_green(&ml, slice).is_some(),
                "each healthy slice must parse cleanly: {slice:?}"
            );
        }
        assert!(
            ml_view.healthy_slices.iter().any(|(_, _, s)| s.contains("val a = 1;")),
            "expected healthy slice for `val a = 1;`: {:?}",
            ml_view.healthy_slices
        );
        assert!(
            ml_view.healthy_slices.iter().any(|(_, _, s)| s.contains("val c = 3;")),
            "expected healthy slice for `val c = 3;`: {:?}",
            ml_view.healthy_slices
        );
    }

    #[test]
    fn completion_expected_terminals_at_validates_lr_stack_and_strips_internal_tokens() {
        fn labels(cs: &[CompletionCandidate]) -> Vec<&str> {
            cs.iter().map(|c| c.label.as_str()).collect()
        }
        let arith = sample_arith_grammar();

        // Start of input: only `"("` and `Num` can shift.
        let at_start = expected_terminals_at(&arith, "", 0);
        assert_eq!(labels(&at_start), vec!["(", "Num"]);
        assert_eq!(at_start[0].kind, "punctuation");
        assert_eq!(at_start[1].kind, "token");

        // After `"1 + 2 "` WITHOUT an open `"("`: `")"` must be REJECTED by cloned-stack
        // reduction simulation even though `")"` is in LALR(1) FOLLOW(Expr)!
        let no_paren = expected_terminals_at(&arith, "1 + 2 ", 6);
        assert_eq!(labels(&no_paren), vec!["*", "+"]);

        // Inside `"(1 + 2 "` WITH an open `"("`: `")"` MUST be accepted!
        let with_paren = expected_terminals_at(&arith, "(1 + 2 ", 7);
        assert_eq!(labels(&with_paren), vec![")", "*", "+"]);

        // Overload accepting `&CstTree` matches `expected_terminals_at` on the same source.
        let tree = cst_tree_from_green(&arith, "(1 + 2)").expect("valid CST");
        assert_eq!(
            expected_terminals_at_cst(&arith, &tree, 6),
            expected_terminals_at(&arith, "(1 + 2)", 6)
        );

        // Multi-nonterminal grammar with EBNF (`__many0_*`) and partial keyword at cursor:
        let kore = first_grammar(DIFF_KORE_SPEC);
        let partial = "module M\n  imp";
        let at_partial = expected_terminals_at(&kore, partial, partial.len());
        let kore_labels = labels(&at_partial);
        assert_eq!(kore_labels, vec!["axiom", "endmodule", "import", "sort"]);
        assert!(
            at_partial.iter().all(|c| !c.label.starts_with("__") && c.label != "$"),
            "internal `__` tokens and EOF must be stripped: {at_partial:?}"
        );
        assert!(
            at_partial.iter().all(|c| c.kind == "keyword"),
            "all Kore sentence starters are keywords: {at_partial:?}"
        );

        // Cursor strictly inside a token (`"val x = 1; va|l y = 2;"`): completes `"val"`!
        let ml = first_grammar(DIFF_ML_SPEC);
        let mid_tok = "val x = 1; val y = 2;";
        let at_mid = expected_terminals_at(&ml, mid_tok, 13);
        assert_eq!(labels(&at_mid), vec!["val"]);

        // Completion after an earlier syntax error in the same file still recovers via CPCT+!
        let with_prior_err = "val a = @; val b = ";
        let after_err = expected_terminals_at(&ml, with_prior_err, with_prior_err.len());
        assert_eq!(labels(&after_err), vec!["Ident", "Num", "let"]);
    }

    #[test]
    fn resilient_source_view_maps_repaired_coordinates_and_handles_deep_lists_iteratively() {
        let arith = sample_arith_grammar();
        // Deletion shifts tokens right of `@ ` left by 2 bytes in repaired source.
        let orig = "1 + @ 2\n";
        let view = extract_resilient_source_view(&arith, orig);
        let rep = view
            .repaired_source
            .as_deref()
            .expect("expected repaired_source for stray `@`");
        let rep_two = rep.find('2').expect("repaired source contains `2`");
        let orig_two = orig.find('2').expect("original source contains `2`");
        assert_ne!(rep_two, orig_two, "CPCT+ deletion must shift byte offsets");
        assert_eq!(
            view.map_repaired_range_to_original(rep_two, rep_two + 1),
            (orig_two, orig_two + 1),
            "repaired range for `2` must map back to original `2`"
        );
        assert_eq!(
            view.map_original_to_repaired(orig_two),
            rep_two,
            "original offset for `2` must map forward into repaired `2`"
        );

        // Deeply nested left-recursive list (2,000+ items with an error) must not overflow the
        // stack in either `RepairEmitter::emit_children` or `collect_healthy_slices`.
        let mut deep_broken = String::from("1");
        for _ in 0..2_000 {
            deep_broken.push_str(" + 1");
        }
        deep_broken.push_str(" + @ 2\n");
        let deep_view = extract_resilient_source_view(&arith, &deep_broken);
        assert!(!deep_view.parse_diagnostics.is_empty());
        assert!(
            deep_view.repaired_source.is_some() || !deep_view.healthy_slices.is_empty(),
            "iterative repair/healthy-slice extraction must succeed on 2,000-element expression"
        );
        if let Some(deep_rep) = deep_view.repaired_source.as_deref() {
            let deep_rep_two = deep_rep.rfind('2').expect("repaired contains trailing 2");
            let deep_orig_two = deep_broken.rfind('2').expect("original contains trailing 2");
            assert_eq!(
                deep_view.map_repaired_range_to_original(deep_rep_two, deep_rep_two + 1),
                (deep_orig_two, deep_orig_two + 1)
            );
        }
    }

    #[test]
    fn lr_step_budget_scales_with_grammar_size_across_all_three_paths() {
        use std::fmt::Write as _;
        let n_opts = 18;
        let mut enum_decls = String::new();
        let mut opt_decls = String::new();
        let mut item_lhs = String::new();
        let mut item_fields = String::new();
        let mut item_args = String::new();
        for i in 0..n_opts {
            let _ = writeln!(enum_decls, "enum O{i} {{ T }}");
            let _ = writeln!(opt_decls, "    O{i} {{ \"b{i}\" <-> O{i}::T; }}");
            let _ = write!(item_lhs, "o{i}:O{i}? ");
            if i > 0 {
                item_fields.push_str(", ");
                item_args.push_str(", ");
            }
            let _ = write!(item_fields, "Option<O{i}>");
            let _ = write!(item_args, "o{i}");
        }
        let spec = format!(
            "{enum_decls}enum Item {{ A({item_fields}) }}
enum Doc {{ Items(List<Item>) }}
tokens Lex {{
    #[skip] Ws = \"[ \\t\\r\\n]+\",
}}
grammar BigOpt: Lex <-> Doc {{
    Doc {{
        xs:Item* \"end\" \"!\" <-> Doc::Items(xs);
    }}
    Item {{
        {item_lhs}\";\" <-> Item::A({item_args});
    }}
{opt_decls}}}"
        );
        let g = first_grammar(&spec);
        let full_input = format!("{}end!", ";".repeat(40));

        assert!(
            grammar_accepts_str(&g, &full_input),
            "accepts_grammar_str should accept valid input requiring >16 LR steps per byte"
        );
        let res = parse_grammar_cst_resilient(&g, &full_input);
        assert!(
            res.diagnostics.is_empty(),
            "parse_grammar_cst should parse cleanly without step budget exhaustion: {:?}",
            res.diagnostics
        );
        let prefix = format!("{}end", ";".repeat(40));
        let completions = expected_terminals_at(&g, &prefix, prefix.len());
        let labels: Vec<&str> = completions.iter().map(|c| c.label.as_str()).collect();
        assert_eq!(
            labels,
            vec!["!"],
            "completion prefix replay must reach `end` without exhausting step budget"
        );
    }
}
