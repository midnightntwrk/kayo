#![forbid(unsafe_code)]
//! Pass 1 CST-to-IR lowering (`lower.rs`, `FMT-30c`): traverses a flat [`SyntaxArena`] using
//! Pass-0 [`ProdLayoutPlan`]s and emits a flat 8-byte `Copy` [`FmtOp`] stream (`LoweredStream`).
//!
//! All scope-dependent spacing (`in:S` `space_*`/`tight_*`, `tight_inside`/`space_inside`, and
//! `PF_TIGHT`) is resolved statically onto each token's 1-byte [`TokenEdges`] during lowering so
//! Pass 2 (`print.rs`) is a pure, linear, scope-free interpreter.

use super::coverage::GenericFmtMutantKind;
use super::ir::{EdgeSpacing, FmtOp, ListSpanMeta, OpSink, TokenEdges};
use super::policy::{
    BracePlanKind, ChildBindingAction, CompiledFormatPolicy, DelimSteerablePlan, NO_SCOPE,
    PF_CHAIN, PF_EBNF_SEP, PF_EBNF_SEP_TRAILING, PF_INLINE, PF_LINE_NT, PF_MAYBE_STEERABLE,
    PF_RECURSIVE_LIST, PF_SOFT_LINE, PF_STEERABLE, PF_STEERABLE_NO_TRAIL, PF_TIGHT, PF_VERBATIM,
    ProdFormatInfo, TF_SPACE_AFTER, TF_SPACE_BEFORE, TF_SPACE_INSIDE_OPEN, TF_TIGHT_AFTER,
    TF_TIGHT_BEFORE, TF_TIGHT_INSIDE_OPEN,
};
use kayo_lang_core::lang::cst::{GRAMMAR_EOF_KIND, GRAMMAR_ERROR_KIND, GRAMMAR_NT_BASE, GrammarCstResult};
use crate::lint::{
    SMASHED_LINE_MAX_CHARS, SMASHED_LIST_MIN_ITEMS, arena_token_leading_fmt_toggle,
    child_contains_fmt_on_toggle, update_fmt_off_from_arena_child,
};
use kayo_lang_core::lang::syntax_tree::{
    ARENA_NO_TOKEN, ArenaChild, NodeId, SyntaxArena, SyntaxKind, TokenId,
};
use kayo_lang_core::lang::trivia::TriviaKind;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LowerListMode {
    Steerable,
    ForceMultilineBlock,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct ActiveBrace {
    open_idx: usize,
    close_idx: usize,
    collapse_empty: bool,
}

struct ActiveBraces {
    inline: [ActiveBrace; 4],
    inline_len: usize,
    overflow: Vec<ActiveBrace>,
}

impl ActiveBraces {
    const fn empty() -> Self {
        Self {
            inline: [ActiveBrace {
                open_idx: 0,
                close_idx: 0,
                collapse_empty: false,
            }; 4],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.inline_len == 0 && self.overflow.is_empty()
    }

    #[inline]
    fn push(&mut self, b: ActiveBrace) {
        if self.inline_len < self.inline.len() {
            self.inline[self.inline_len] = b;
            self.inline_len += 1;
        } else {
            self.overflow.push(b);
        }
    }

    #[inline]
    fn find_open(&self, idx: usize) -> Option<ActiveBrace> {
        for b in self.inline.iter().take(self.inline_len) {
            if b.open_idx == idx {
                return Some(*b);
            }
        }
        self.overflow.iter().copied().find(|b| b.open_idx == idx)
    }

    #[inline]
    fn find_close(&self, idx: usize) -> Option<ActiveBrace> {
        for b in self.inline.iter().take(self.inline_len) {
            if b.close_idx == idx {
                return Some(*b);
            }
        }
        self.overflow.iter().copied().find(|b| b.close_idx == idx)
    }
}

/// Active `tight_inside` / `space_inside` pair tracked during lowering so opener/closer tokens
/// receive exact `InsideTight` / `InsideSpace` / `ForceNoSpace` edges.
#[derive(Clone, Copy)]
struct ActiveInside<'a> {
    depth: u32,
    close: &'a str,
    is_tight: bool,
    open_op_idx: usize,
}

/// Pass-1 CST -> [`OpSink`] streaming lowerer (`FMT-31`).
#[expect(clippy::struct_excessive_bools, reason = "internal Pass-1 lowering flags")]
pub(super) struct Lowerer<'a, O: OpSink> {
    cst: &'a GrammarCstResult,
    arena: &'a SyntaxArena,
    policy: &'a CompiledFormatPolicy,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
    pub(super) sink: O,
    current_node_scopes: [u16; 2],
    current_node_tight: bool,
    in_inline_single_line: bool,
    node_depth: u32,
    inside_stack: Vec<ActiveInside<'a>>,
    /// Reusable stack-pooled scratch buffers for steerable items/seps (safe across recursion!).
    items_pool: Vec<ArenaChild>,
    seps_pool: Vec<TokenId>,
    /// Lightweight `fmt: off` mirror used ONLY for `group` run reset, blank-line suppression
    /// before `fmt: off` block children, and the `DropFmtOffInSteerable` mutant hook.
    /// Authoritative verbatim gating always lives in Pass 2 (`print.rs`)!
    hint_fmt_off: bool,
}

impl<'a, O: OpSink> Lowerer<'a, O> {
    pub(super) fn new(
        cst: &'a GrammarCstResult,
        policy: &'a CompiledFormatPolicy,
        mutant: Option<GenericFmtMutantKind>,
        collect_coverage: bool,
        sink: O,
    ) -> Self {
        Self {
            cst,
            arena: &cst.arena,
            policy,
            mutant,
            collect_coverage,
            sink,
            current_node_scopes: [NO_SCOPE, NO_SCOPE],
            current_node_tight: false,
            in_inline_single_line: false,
            node_depth: 0,
            inside_stack: Vec::new(),
            items_pool: Vec::new(),
            seps_pool: Vec::new(),
            hint_fmt_off: false,
        }
    }

    #[inline]
    pub(super) fn set_hint_fmt_off(&mut self, off: bool) {
        self.hint_fmt_off = off;
    }

    fn record_directive(&mut self, prefix: Option<&str>, kind: &str, arg: &str) {
        if !self.collect_coverage {
            return;
        }
        let key = match prefix {
            Some(s) => format!("in:{s}:{kind}:{arg}"),
            None => format!("{kind}:{arg}"),
        };
        self.sink.coverage_mut().directives_hit.insert(key);
    }

    fn record_pair_directive(&mut self, prefix: Option<&str>, kind: &str, a: &str, b: &str) {
        if !self.collect_coverage {
            return;
        }
        let key = match prefix {
            Some(s) => format!("in:{s}:{kind}:{a}:{b}"),
            None => format!("{kind}:{a}:{b}"),
        };
        self.sink.coverage_mut().directives_hit.insert(key);
    }

    fn record_list_wrapper_prods(&mut self, el: ArenaChild) {
        let Some(nid) = el.as_node() else {
            return;
        };
        let kind = self.arena.node(nid).kind;
        if let Some((prod_idx, pf)) = self.policy.prod_info_for(kind)
            && (pf.flags & (PF_RECURSIVE_LIST | PF_EBNF_SEP)) != 0
        {
            if let Some(key) = self.policy.prod_cov_keys.get(prod_idx) {
                self.sink.coverage_mut().prods_hit.insert(key.clone());
            }
            let n = *self.arena.node(nid);
            let s = n.child_start as usize;
            let e = s + n.child_len as usize;
            for i in s..e {
                let ch = self.arena.children[i];
                self.record_list_wrapper_prods(ch);
            }
        }
    }

    #[inline]
    fn lookup_steerable_prod(
        &self,
        prod_idx: usize,
        pf: &ProdFormatInfo,
    ) -> Option<(Option<&'a str>, bool)> {
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE
                && let Some(Some(table)) = self.policy.scoped_steerable.get(usize::from(sid))
                && let Some(Some(no_trail)) = table.get(prod_idx)
            {
                let sk = self.policy.scopes[usize::from(sid)].key.as_deref();
                return Some((sk, *no_trail));
            }
        }
        if (pf.flags & PF_STEERABLE) != 0 {
            Some((None, (pf.flags & PF_STEERABLE_NO_TRAIL) != 0))
        } else {
            None
        }
    }

    fn match_inside_opener(
        &self,
        tid: u16,
        text: &str,
        flag: u8,
        tight: bool,
    ) -> Option<(Option<&'a str>, &'a str)> {
        let tid_idx = usize::from(tid);
        let check_scope = |sc: &'a super::policy::CompiledSpaceScope,
                           key: Option<&'a str>|
         -> Option<(Option<&'a str>, &'a str)> {
            let may_match = sc.term_flags.get(tid_idx).is_none_or(|&f| (f & flag) != 0);
            if !may_match {
                return None;
            }
            let pairs = if tight {
                &sc.raw.tight_inside
            } else {
                &sc.raw.space_inside
            };
            pairs
                .iter()
                .find(|(open, _)| open == text)
                .map(|(_, close)| (key, close.as_str()))
        };
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE {
                let sc = &self.policy.scopes[usize::from(sid)];
                if let Some(found) = check_scope(sc, sc.key.as_deref()) {
                    return Some(found);
                }
            }
        }
        check_scope(&self.policy.scopes[0], None)
    }

    /// Resolves named-scope `before` / `after` edges for a direct token in `current_node_scopes`.
    fn compute_scope_edges(
        &mut self,
        tid: u16,
        text: &str,
        at_first_child: bool,
        has_more_siblings: bool,
    ) -> (EdgeSpacing, EdgeSpacing) {
        let mut left = EdgeSpacing::Default;
        let mut right = EdgeSpacing::Default;

        for sid in self.current_node_scopes {
            if sid == NO_SCOPE {
                continue;
            }
            let sc = &self.policy.scopes[usize::from(sid)];
            let sk = sc.key.as_deref();
            if left == EdgeSpacing::Default {
                if let Some(&tf) = sc.term_flags.get(usize::from(tid)) {
                    if (tf & TF_SPACE_BEFORE) != 0 {
                        self.record_directive(sk, "space_before", text);
                        left = EdgeSpacing::ScopeSpace;
                    } else if (tf & TF_TIGHT_BEFORE) != 0 {
                        self.record_directive(sk, "tight_before", text);
                        self.record_directive(sk, "tight_around", text);
                        left = EdgeSpacing::ScopeTight;
                    }
                } else if sc.raw.space_before.contains(text) {
                    self.record_directive(sk, "space_before", text);
                    left = EdgeSpacing::ScopeSpace;
                } else if sc.raw.tight_before.contains(text) {
                    self.record_directive(sk, "tight_before", text);
                    self.record_directive(sk, "tight_around", text);
                    left = EdgeSpacing::ScopeTight;
                }
            }
            if right == EdgeSpacing::Default {
                if let Some(&tf) = sc.term_flags.get(usize::from(tid)) {
                    if (tf & TF_SPACE_AFTER) != 0 {
                        self.record_directive(sk, "space_after", text);
                        right = EdgeSpacing::ScopeSpace;
                    } else if (tf & TF_TIGHT_AFTER) != 0 {
                        self.record_directive(sk, "tight_after", text);
                        self.record_directive(sk, "tight_around", text);
                        right = EdgeSpacing::ScopeTight;
                    }
                } else if sc.raw.space_after.contains(text) {
                    self.record_directive(sk, "space_after", text);
                    right = EdgeSpacing::ScopeSpace;
                } else if sc.raw.tight_after.contains(text) {
                    self.record_directive(sk, "tight_after", text);
                    self.record_directive(sk, "tight_around", text);
                    right = EdgeSpacing::ScopeTight;
                }
            }
        }

        if self.current_node_tight {
            if !at_first_child && left == EdgeSpacing::Default {
                left = EdgeSpacing::ShallowTight;
            }
            if has_more_siblings && right == EdgeSpacing::Default {
                right = EdgeSpacing::ShallowTight;
            }
        }
        (left, right)
    }

    /// Patches the last emitted token of a preceding child subtree when the current node's named
    /// scope declares `space_after`/`tight_after` for that token before a direct sibling token
    /// `next_tok` (matching `engine.rs`'s `check_compiled_scope_space` 1:1).
    fn maybe_patch_prev_child_after_edge(&mut self, next_left: EdgeSpacing) {
        if self.current_node_scopes == [NO_SCOPE, NO_SCOPE]
            || next_left == EdgeSpacing::ScopeSpace
        {
            return;
        }
        // Only patch if the immediately preceding op is a `Token` or `BlockClose` (no intervening newline).
        let Some(
            FmtOp::Token {
                id: prev_tok,
                edges: prev_edges,
            }
            | FmtOp::BlockClose {
                id: prev_tok,
                edges: prev_edges,
            },
        ) = self.sink.last_op()
        else {
            return;
        };
        if prev_edges.right() != EdgeSpacing::Default {
            return;
        }
        let prev_tid = self.arena.token(prev_tok).term_id;
        let prev_text = self.arena.token_text(prev_tok);
        let mut patched = EdgeSpacing::Default;
        for sid in self.current_node_scopes {
            if sid == NO_SCOPE {
                continue;
            }
            let sc = &self.policy.scopes[usize::from(sid)];
            let sk = sc.key.as_deref();
            if let Some(&tf) = sc.term_flags.get(usize::from(prev_tid)) {
                if (tf & TF_SPACE_AFTER) != 0 {
                    self.record_directive(sk, "space_after", prev_text);
                    patched = EdgeSpacing::ScopeSpace;
                    break;
                }
                if next_left != EdgeSpacing::ScopeTight && (tf & TF_TIGHT_AFTER) != 0 {
                    self.record_directive(sk, "tight_after", prev_text);
                    self.record_directive(sk, "tight_around", prev_text);
                    patched = EdgeSpacing::ScopeTight;
                    break;
                }
            } else {
                if sc.raw.space_after.contains(prev_text) {
                    self.record_directive(sk, "space_after", prev_text);
                    patched = EdgeSpacing::ScopeSpace;
                    break;
                }
                if next_left != EdgeSpacing::ScopeTight && sc.raw.tight_after.contains(prev_text) {
                    self.record_directive(sk, "tight_after", prev_text);
                    self.record_directive(sk, "tight_around", prev_text);
                    patched = EdgeSpacing::ScopeTight;
                    break;
                }
            }
        }
        if patched != EdgeSpacing::Default
            && let Some(FmtOp::Token { edges, .. } | FmtOp::BlockClose { edges, .. }) =
                self.sink.last_op_mut()
        {
            *edges = edges.with_right(patched);
        }
    }

    #[inline]
    fn update_hint_from_token(&mut self, tok: TokenId) {
        let t = self.arena.token(tok);
        if t.has_leading_comment()
            && let Some(b) = arena_token_leading_fmt_toggle(self.arena, tok)
        {
            self.hint_fmt_off = b;
        }
        if t.has_trailing_comment()
            && let Some(b) =
                crate::lint::arena_token_trailing_fmt_toggle(self.arena, tok)
        {
            self.hint_fmt_off = b;
        }
    }

    #[inline]
    fn emit_token(&mut self, tok: TokenId) {
        self.emit_token_impl(tok, false, false, true, false);
    }

    #[inline]
    fn emit_token_in_node(
        &mut self,
        tok: TokenId,
        at_first_child: bool,
        has_more_siblings: bool,
        prev_was_node_child: bool,
    ) {
        self.emit_token_impl(tok, at_first_child, has_more_siblings, true, prev_was_node_child);
    }

    #[expect(clippy::fn_params_excessive_bools, reason = "internal token-edge lowering helper")]
    fn emit_token_impl(
        &mut self,
        tok: TokenId,
        at_first_child: bool,
        has_more_siblings: bool,
        track_inside: bool,
        prev_was_node_child: bool,
    ) {
        self.update_hint_from_token(tok);
        let t = *self.arena.token(tok);
        if t.kind == GRAMMAR_EOF_KIND {
            self.sink.push_op(FmtOp::Token {
                id: tok,
                edges: TokenEdges::DEFAULT,
            });
            return;
        }

        let text = self.arena.token_text(tok);
        let (mut left, mut right) = if track_inside {
            self.compute_scope_edges(t.term_id, text, at_first_child, has_more_siblings)
        } else {
            (EdgeSpacing::Default, EdgeSpacing::Default)
        };

        if prev_was_node_child {
            self.maybe_patch_prev_child_after_edge(left);
        }

        if track_inside {
            let matching_close = self
                .inside_stack
                .last()
                .is_some_and(|ins| ins.depth == self.node_depth && ins.close == text);
            if matching_close {
                let ins = self.inside_stack.pop().expect("checked last");
                let is_empty_inside = ins.open_op_idx + 1 == self.sink.op_count();
                if ins.is_tight {
                    left = EdgeSpacing::InsideTight;
                } else if is_empty_inside {
                    // Empty `space_inside "{" "}"` (including `new Foo { /* c */ }`):
                    // opener is still in the 1-op peephole slot — patch unconditionally!
                    if let Some(FmtOp::Token { edges, .. }) = self.sink.last_op_mut() {
                        *edges = edges.with_right(EdgeSpacing::ForceNoSpace);
                    }
                    left = EdgeSpacing::ForceNoSpace;
                } else {
                    left = EdgeSpacing::InsideSpace;
                }
            } else if let Some((sk, close)) =
                self.match_inside_opener(t.term_id, text, TF_TIGHT_INSIDE_OPEN, true)
            {
                self.record_pair_directive(sk, "tight_inside", text, close);
                right = EdgeSpacing::InsideTight;
                let op_idx = self.sink.op_count();
                self.inside_stack.push(ActiveInside {
                    depth: self.node_depth,
                    close,
                    is_tight: true,
                    open_op_idx: op_idx,
                });
            } else if let Some((sk, close)) =
                self.match_inside_opener(t.term_id, text, TF_SPACE_INSIDE_OPEN, false)
            {
                self.record_pair_directive(sk, "space_inside", text, close);
                right = EdgeSpacing::InsideSpace;
                let op_idx = self.sink.op_count();
                self.inside_stack.push(ActiveInside {
                    depth: self.node_depth,
                    close,
                    is_tight: false,
                    open_op_idx: op_idx,
                });
            }
        }

        self.sink.push_op(FmtOp::Token {
            id: tok,
            edges: TokenEdges::new(left, right),
        });
    }

    pub(super) fn lower_node(&mut self, node: NodeId, list_mode: LowerListMode) {
        if self.sink.aborted() {
            return;
        }
        let saved_depth = self.node_depth;
        self.node_depth += 1;
        let my_depth = self.node_depth;
        self.lower_node_inner(node, list_mode);
        while self
            .inside_stack
            .last()
            .is_some_and(|ins| ins.depth >= my_depth)
        {
            self.inside_stack.pop();
        }
        self.node_depth = saved_depth;
    }

    fn lower_node_inner(&mut self, node: NodeId, list_mode: LowerListMode) {
        let n = *self.arena.node(node);
        if n.kind == GRAMMAR_ERROR_KIND {
            self.hint_fmt_off =
                update_fmt_off_from_arena_child(self.arena, ArenaChild::node(node), self.hint_fmt_off);
            self.sink.push_op(FmtOp::ErrorNode { id: node });
            return;
        }

        let pinfo = self.policy.prod_info_for(n.kind);
        if let Some((prod_idx, pf)) = pinfo {
            if self.collect_coverage
                && let Some(key) = self.policy.prod_cov_keys.get(prod_idx)
            {
                self.sink.coverage_mut().prods_hit.insert(key.clone());
            }
            if self.try_lower_verbatim_or_steerable(node, prod_idx, pf, list_mode) {
                return;
            }
        }

        let saved_scopes = self.current_node_scopes;
        let saved_tight = self.current_node_tight;
        let saved_inline_single = self.in_inline_single_line;
        let (is_inline_node, is_line_nt) = self.enter_node_policy(pinfo);

        if let Some((prod_idx, pf)) = pinfo
            && (pf.flags & PF_CHAIN) != 0
            && self.try_lower_chain(node, prod_idx)
        {
            self.current_node_scopes = saved_scopes;
            self.current_node_tight = saved_tight;
            self.in_inline_single_line = saved_inline_single;
            return;
        }

        let has_brace_plans = pinfo
            .and_then(|(pi, _)| self.policy.layout_plan(pi))
            .is_some_and(|pl| !pl.brace_plans.is_empty());
        let active_braces = if has_brace_plans {
            self.resolve_active_braces(node, pinfo)
        } else {
            ActiveBraces::empty()
        };
        if is_inline_node && active_braces.is_empty() {
            self.in_inline_single_line = true;
        } else if !active_braces.is_empty() {
            self.in_inline_single_line = false;
        }

        self.lower_node_children(node, n.kind, pinfo, &active_braces, is_line_nt);

        if let Some((_, pf)) = pinfo
            && (pf.flags & PF_SOFT_LINE) != 0
        {
            if self.collect_coverage
                && let Some(key) = pf.soft_line_cov_key.as_deref()
            {
                self.record_directive(None, "soft_line", key);
            }
            if self
                .arena
                .last_token(node)
                .is_some_and(|t| self.arena.token(t).has_trailing_newline())
            {
                self.sink.push_op(FmtOp::Newline);
            }
        }

        self.current_node_scopes = saved_scopes;
        self.current_node_tight = saved_tight;
        self.in_inline_single_line = saved_inline_single;
    }

    #[inline]
    fn enter_node_policy(&mut self, pinfo: Option<(usize, &'a ProdFormatInfo)>) -> (bool, bool) {
        let Some((prod_idx, pf)) = pinfo else {
            self.current_node_scopes = [NO_SCOPE, NO_SCOPE];
            self.current_node_tight = false;
            return (false, false);
        };
        let flags = pf.flags;
        let is_tight = (flags & PF_TIGHT) != 0;
        let is_inline = (flags & PF_INLINE) != 0;
        let is_line_nt = (flags & PF_LINE_NT) != 0;

        if self.collect_coverage {
            if let Some(k) = pf.tight_cov_key.as_deref() {
                self.record_directive(None, "tight", k);
            }
            if let Some(k) = pf.block_cov_key.as_deref() {
                self.record_directive(None, "block", k);
            }
            if let Some(k) = pf.inline_cov_key.as_deref() {
                self.record_directive(None, "inline", k);
            }
            if is_line_nt && let Some(m) = self.cst.prod_meta.get(prod_idx) {
                self.record_directive(None, "line", &m.nonterm);
            }
        }

        self.current_node_scopes = pf.scope_ids;
        self.current_node_tight = is_tight;
        (is_inline, is_line_nt)
    }

    /// Evaluates Pass-0 [`ProdLayoutPlan::brace_plans`] on `node`'s concrete children in `O(k)`
    /// (`k` = number of `{}` pairs in RHS, zero token scanning!).
    fn resolve_active_braces(
        &self,
        node: NodeId,
        pinfo: Option<(usize, &'a ProdFormatInfo)>,
    ) -> ActiveBraces {
        let mut out = ActiveBraces::empty();
        let Some((prod_idx, _)) = pinfo else {
            return out;
        };
        let Some(plan) = self.policy.layout_plan(prod_idx) else {
            return out;
        };
        if plan.brace_plans.is_empty() {
            return out;
        }
        let children = self.arena.node_children(node);
        for bp in &plan.brace_plans {
            let oi = usize::from(bp.open_idx);
            let ci = usize::from(bp.close_idx);
            if ci >= children.len() {
                continue;
            }
            let as_block = match bp.kind {
                BracePlanKind::AlwaysBlock => true,
                BracePlanKind::InlineOnly => false,
                BracePlanKind::BlockUnlessFollowedByBrace => !children[ci + 1..].iter().any(|&el| {
                    arena_child_first_token(self.arena, el)
                        .is_some_and(|t| self.arena.token_text(t) == "{")
                }),
                BracePlanKind::SteeredBrace => {
                    let open_nl = children[oi]
                        .as_token()
                        .is_some_and(|t| self.arena.token(t).has_trailing_newline());
                    let close_nl = children[ci].as_token().is_some_and(|t| {
                        self.arena.token(t).has_any_newline()
                            && self
                                .arena
                                .token_leading(t)
                                .iter()
                                .any(|tr| tr.is_newline())
                    });
                    open_nl || close_nl
                }
            };
            if !as_block {
                continue;
            }
            let inner_empty = children[oi + 1..ci].iter().all(|&el| {
                if let Some(t) = el.as_token() {
                    let tk = self.arena.token(t);
                    tk.full_len == 0 && !tk.has_comments()
                } else if let Some(n) = el.as_node() {
                    let nd = self.arena.node(n);
                    nd.full_len == 0 && !nd.has_comments()
                } else {
                    true
                }
            });
            let close_has_comments = children[ci]
                .as_token()
                .is_some_and(|t| self.arena.token(t).has_leading_comment());
            let collapse_empty = inner_empty
                && !close_has_comments
                && self.mutant != Some(GenericFmtMutantKind::DropEmptyBraceCollapse);
            out.push(ActiveBrace {
                open_idx: oi,
                close_idx: ci,
                collapse_empty,
            });
        }
        out
    }

    #[expect(clippy::too_many_lines, reason = "unified Pass-1 child lowering across Pass-0 brace/steerable/binding plans")]
    fn lower_node_children(
        &mut self,
        node: NodeId,
        node_kind: SyntaxKind,
        pinfo: Option<(usize, &'a ProdFormatInfo)>,
        active_braces: &ActiveBraces,
        is_line_nt: bool,
    ) {
        let child_start = self.arena.node(node).child_start as usize;
        let child_len = self.arena.node(node).child_len as usize;
        let delim_steerables = pinfo
            .and_then(|(pi, _)| self.policy.layout_plan(pi))
            .map_or(&[][..], |pl| pl.delim_steerables.as_slice());

        let mut block_brace_depth: u32 = 0;
        let mut paren_depth: u32 = 0;
        let mut prev_was_nonempty_blank_list = false;
        let mut prev_was_node_child = false;
        let mut idx = 0usize;

        while idx < child_len {
            if self.sink.aborted() {
                return;
            }
            let el = self.arena.children[child_start + idx];

            // Static Pass-0 `DelimSteerablePlan` dispatch at `open_idx`:
            // - Always eligible for `(`/`[` spans (even inside `PF_BLOCK` nodes like `KFnDecl::Fn`).
            // - Eligible for `{` spans whenever THIS specific brace pair is not an active block
            //   brace (fixes 2-brace productions where one pair is steerable and the other is a block).
            if let Some(dp) = delim_steerables
                .iter()
                .find(|dp| usize::from(dp.open_idx) == idx)
                && (!dp.is_brace || active_braces.find_open(idx).is_none())
                && self.try_lower_delim_steerable(
                    node,
                    dp,
                    idx + 1 < child_len,
                    prev_was_node_child,
                )
            {
                idx = usize::from(dp.close_idx) + 1;
                prev_was_node_child = false;
                continue;
            }

            if self.try_lower_child_binding(
                node_kind,
                idx,
                el,
                &mut prev_was_nonempty_blank_list,
            ) {
                idx += 1;
                prev_was_node_child = true;
                continue;
            }

            let inside_block_braces = block_brace_depth > 0;
            let child_list_mode = if inside_block_braces {
                LowerListMode::ForceMultilineBlock
            } else {
                LowerListMode::Steerable
            };

            if let Some(child) = el.as_node() {
                if (inside_block_braces || is_line_nt)
                    && self
                        .arena
                        .first_token(child)
                        .is_some_and(|t| self.arena.token(t).has_leading_blank_line())
                    && !self.hint_fmt_off
                    && self.sink.last_op().is_some_and(|op| {
                        matches!(
                            op,
                            FmtOp::Newline
                                | FmtOp::BlankLine
                                | FmtOp::BlockOpenNewline
                                | FmtOp::Indent
                        )
                    })
                {
                    self.sink.push_op(FmtOp::BlankLine);
                }
                self.lower_node(child, child_list_mode);
                let next_el = self.arena.children.get(child_start + idx + 1).copied();
                let next_is_terminator = next_el.and_then(ArenaChild::as_token).is_some_and(|t| {
                    let s = self.arena.token_text(t);
                    matches!(s, ";" | "," | ".")
                        || (s.len() == 1
                            && !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            && !matches!(s, "{" | "}" | "(" | ")" | "[" | "]"))
                });
                if is_line_nt
                    && !self.in_inline_single_line
                    && child_len == 2
                    && !next_is_terminator
                    && idx + 1 < child_len
                {
                    let child_nt = self
                        .policy
                        .prod_info_for(self.arena.node(child).kind)
                        .map(|(_, cpf)| cpf.lhs_nt);
                    let my_nt = pinfo.map(|(_, pf)| pf.lhs_nt);
                    let next_is_nonempty = next_el.is_some_and(|nel| {
                        nel.as_token().is_some()
                            || nel
                                .as_node()
                                .is_some_and(|nid| self.arena.node(nid).full_len > 0)
                    });
                    if child_nt != my_nt
                        || (self.arena.node(child).full_len > 0 && next_is_nonempty)
                    {
                        self.sink.push_op(FmtOp::Newline);
                    }
                }
                prev_was_node_child = true;
            } else if let Some(tok) = el.as_token() {
                if let Some(ab) = active_braces.find_open(idx) {
                    if ab.collapse_empty {
                        self.emit_token_in_node(tok, idx == 0, idx + 1 < child_len, prev_was_node_child);
                        if let Some(FmtOp::Token { edges, .. }) = self.sink.last_op_mut() {
                            *edges = edges.with_right(EdgeSpacing::ForceNoSpace);
                        }
                    } else {
                        self.emit_token_in_node(tok, idx == 0, idx + 1 < child_len, prev_was_node_child);
                        self.sink.push_op(FmtOp::BlockOpenNewline);
                        self.sink.push_op(FmtOp::Indent);
                        block_brace_depth += 1;
                    }
                } else if let Some(ab) = active_braces.find_close(idx) {
                    if ab.collapse_empty {
                        self.emit_token_in_node(tok, idx == 0, idx + 1 < child_len, prev_was_node_child);
                        if let Some(FmtOp::Token { edges, .. }) = self.sink.last_op_mut() {
                            *edges = edges.with_left(EdgeSpacing::ForceNoSpace);
                        }
                    } else {
                        block_brace_depth = block_brace_depth.saturating_sub(1);
                        let ct = *self.arena.token(tok);
                        let close_text = self.arena.token_text(tok);
                        let (_, close_right) =
                            self.compute_scope_edges(ct.term_id, close_text, false, idx + 1 < child_len);
                        self.update_hint_from_token(tok);
                        self.sink.push_op(FmtOp::BlockClose {
                            id: tok,
                            edges: TokenEdges::new(EdgeSpacing::Default, close_right),
                        });
                    }
                } else {
                    let has_more = idx + 1 < child_len;
                    let tok_text = self.arena.token_text(tok);
                    if matches!(tok_text, "(" | "[") {
                        paren_depth += 1;
                    } else if matches!(tok_text, ")" | "]") {
                        paren_depth = paren_depth.saturating_sub(1);
                    }
                    self.emit_token_in_node(tok, idx == 0, has_more, prev_was_node_child);
                    if (inside_block_braces || (is_line_nt && !self.in_inline_single_line))
                        && paren_depth == 0
                        && tok_text == ";"
                    {
                        self.sink.push_op(FmtOp::Newline);
                    }
                }
                prev_was_node_child = false;
            }
            idx += 1;
        }
    }

    #[expect(clippy::too_many_lines, reason = "Pass-1 delimited steerable lowering preserving head-tail items and trailing sep")]
    fn try_lower_delim_steerable(
        &mut self,
        node: NodeId,
        dp: &'a DelimSteerablePlan,
        close_has_more_siblings: bool,
        prev_was_node_child: bool,
    ) -> bool {
        let open_idx = usize::from(dp.open_idx);
        let close_idx = usize::from(dp.close_idx);
        let children = self.arena.node_children(node);
        if close_idx >= children.len() || close_idx <= open_idx + 1 {
            return false;
        }
        let Some(open_tok) = children[open_idx].as_token() else {
            return false;
        };
        let Some(close_tok) = children[close_idx].as_token() else {
            return false;
        };

        if !dp.is_ebnf_sep && self.collect_coverage {
            self.record_directive(dp.scope_cov_key.as_deref(), "steerable", &dp.list_nonterm);
        }

        // O(1) fast-reject for single-line spans with no trailing sep / newline / line comment!
        let nd = self.arena.node(node);
        let sep_str = dp.sep_str.as_str();
        if !nd.has_any_newline() && !nd.has_line_comment() {
            let prev_before_close = close_tok
                .0
                .checked_sub(1)
                .map(|i| self.arena.token_text(TokenId(i)));
            if prev_before_close != Some(sep_str) {
                return false;
            }
        }

        let items_base = self.items_pool.len();
        let seps_base = self.seps_pool.len();
        if dp.is_head_tail && open_idx + 3 <= close_idx {
            // In head-tail tuples (`"(" Head "," List ")"`), the head is ALWAYS a single item
            // (never flatten a `PF_MAYBE_STEERABLE` head expression into the outer list!).
            self.items_pool.push(children[open_idx + 1]);
            if let Some(sep_tok) = children[open_idx + 2].as_token() {
                self.seps_pool.push(sep_tok);
            }
            for &el in &children[open_idx + 3..close_idx] {
                if self.collect_coverage {
                    self.record_list_wrapper_prods(el);
                }
                collect_inner_steerable_elements(
                    self.arena,
                    self.policy,
                    el,
                    sep_str,
                    &mut self.items_pool,
                    &mut self.seps_pool,
                );
            }
        } else {
            for &el in &children[open_idx + 1..close_idx] {
                if self.collect_coverage {
                    self.record_list_wrapper_prods(el);
                }
                collect_inner_steerable_elements(
                    self.arena,
                    self.policy,
                    el,
                    sep_str,
                    &mut self.items_pool,
                    &mut self.seps_pool,
                );
            }
        }
        let items_end = self.items_pool.len();
        let seps_end = self.seps_pool.len();
        let items_len = items_end - items_base;
        if items_len == 0 {
            self.items_pool.truncate(items_base);
            self.seps_pool.truncate(seps_base);
            return false;
        }
        let (has_newline, has_line_comment) = shallow_steerable_trivia(
            self.arena,
            Some(open_tok),
            Some(close_tok),
            &self.items_pool[items_base..items_end],
            &self.seps_pool[seps_base..seps_end],
        );
        let has_trailing_sep = (seps_end - seps_base) >= items_len;
        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        if collapse || !(has_trailing_sep || has_newline || has_line_comment) {
            self.items_pool.truncate(items_base);
            self.seps_pool.truncate(seps_base);
            return false;
        }

        // Emit open_tok using current node's `before` scope (e.g. `tight_before "("` on `Call`!),
        // WITHOUT pushing `space_inside`/`tight_inside` because this span is multiline!
        let ot = *self.arena.token(open_tok);
        let open_text = self.arena.token_text(open_tok);
        let (open_left, _) = self.compute_scope_edges(ot.term_id, open_text, open_idx == 0, true);
        if prev_was_node_child {
            self.maybe_patch_prev_child_after_edge(open_left);
        }
        self.update_hint_from_token(open_tok);
        self.sink.push_op(FmtOp::Token {
            id: open_tok,
            edges: TokenEdges::new(open_left, EdgeSpacing::Default),
        });
        self.sink.push_op(FmtOp::BlockOpenNewline);
        self.sink.push_op(FmtOp::Indent);
        self.lower_steerable_multiline_items_pooled(
            items_base,
            items_len,
            seps_base,
            seps_end - seps_base,
            dp.sep_id,
            dp.no_trailing_sep,
        );
        self.items_pool.truncate(items_base);
        self.seps_pool.truncate(seps_base);
        let ct = *self.arena.token(close_tok);
        let close_text = self.arena.token_text(close_tok);
        let (_, close_right) = self.compute_scope_edges(
            ct.term_id,
            close_text,
            false,
            close_has_more_siblings && usize::from(dp.close_idx) + 1 < children.len(),
        );
        self.update_hint_from_token(close_tok);
        self.sink.push_op(FmtOp::BlockClose {
            id: close_tok,
            edges: TokenEdges::new(EdgeSpacing::Default, close_right),
        });
        true
    }

    fn try_lower_child_binding(
        &mut self,
        parent_kind: SyntaxKind,
        idx: usize,
        el: ArenaChild,
        prev_was_nonempty_blank_list: &mut bool,
    ) -> bool {
        if parent_kind.0 < GRAMMAR_NT_BASE {
            return false;
        }
        let prod_idx = usize::from(parent_kind.0 - GRAMMAR_NT_BASE);
        let Some((action, key_opt)) = self
            .policy
            .prod_child_actions
            .get(prod_idx)
            .and_then(|row| row.get(idx))
        else {
            return false;
        };
        if *action == ChildBindingAction::None {
            return false;
        }
        let Some(child_node) = el.as_node() else {
            return false;
        };
        let bk = key_opt.as_deref().unwrap_or("");
        match action {
            ChildBindingAction::BlankLine => {
                self.record_directive(None, "blank_line", bk);
                if *prev_was_nonempty_blank_list && self.arena.node(child_node).full_len > 0 {
                    self.sink.push_op(FmtOp::BlankLine);
                }
                let emitted = self.lower_vertical_list(child_node, true);
                if emitted > 0 {
                    *prev_was_nonempty_blank_list = true;
                }
                true
            }
            ChildBindingAction::Line => {
                self.record_directive(None, "line", bk);
                self.lower_vertical_list(child_node, false);
                true
            }
            ChildBindingAction::Indent => {
                self.record_directive(None, "indent", bk);
                self.sink.push_op(FmtOp::Newline);
                self.sink.push_op(FmtOp::Indent);
                self.lower_node(child_node, LowerListMode::Steerable);
                self.sink.push_op(FmtOp::Dedent);
                self.sink.push_op(FmtOp::Newline);
                true
            }
            ChildBindingAction::None => false,
        }
    }

    fn lower_vertical_list(&mut self, node: NodeId, blank_lines: bool) -> usize {
        let mut items: Vec<NodeId> = Vec::new();
        if self.collect_coverage {
            self.record_list_wrapper_prods(ArenaChild::node(node));
        }
        collect_repeated_items(self.arena, self.policy, node, &mut items);
        let count = items.len();
        if count > 0 {
            self.sink.push_op(FmtOp::Newline);
        }
        let mut prev_group_info: Option<&'a ProdFormatInfo> = None;
        for (idx, item) in items.into_iter().enumerate() {
            if self.sink.aborted() {
                break;
            }
            let item_has_comments = self.arena.node(item).has_comments();
            let leading_toggle = if item_has_comments || self.hint_fmt_off {
                self.arena
                    .first_token(item)
                    .and_then(|t| arena_token_leading_fmt_toggle(self.arena, t))
            } else {
                None
            };
            if leading_toggle == Some(false) {
                self.hint_fmt_off = false;
            }
            let item_is_fmt_off = self.hint_fmt_off || leading_toggle == Some(true);
            if item_is_fmt_off {
                let was_off = self.hint_fmt_off;
                if idx > 0 && !was_off && blank_lines {
                    self.sink.push_op(FmtOp::BlankLine);
                }
                // Lower normally: Pass 2's single-door `verbatim_off` emits every token verbatim
                // (preserving exact raw bytes and handling any mid-decl `kayo-fmt: on` cleanly!).
                self.lower_node(item, LowerListMode::Steerable);
                self.sink.push_op(FmtOp::Newline);
                if !child_contains_fmt_on_toggle(self.arena, ArenaChild::node(item)) {
                    self.hint_fmt_off =
                        update_fmt_off_from_arena_child(self.arena, ArenaChild::node(item), true);
                }
                prev_group_info = item_group_info(self.arena, self.policy, item);
                continue;
            }

            let cur_info = item_group_info(self.arena, self.policy, item);
            if idx > 0 {
                let grouped = cur_info.is_some_and(|ci| {
                    prev_group_info.is_some_and(|pi| self.policy.same_group_family(pi, ci))
                });
                let author_blank = self
                    .arena
                    .first_token(item)
                    .is_some_and(|t| self.arena.token(t).has_leading_blank_line());
                let split_blank = author_blank
                    && self.mutant != Some(GenericFmtMutantKind::DropGroupBlankLineSplit);
                if grouped && !split_blank {
                    if self.collect_coverage
                        && let Some(gk) = cur_info.and_then(|ci| ci.group_key.as_deref())
                    {
                        self.record_directive(None, "group", gk);
                    }
                    self.sink.push_op(FmtOp::Newline);
                } else if blank_lines || author_blank {
                    self.sink.push_op(FmtOp::BlankLine);
                } else {
                    self.sink.push_op(FmtOp::Newline);
                }
            }
            self.lower_node(item, LowerListMode::Steerable);
            self.sink.push_op(FmtOp::Newline);
            prev_group_info = cur_info;
        }
        count
    }

    fn try_lower_verbatim_or_steerable(
        &mut self,
        node: NodeId,
        prod_idx: usize,
        pf: &'a ProdFormatInfo,
        list_mode: LowerListMode,
    ) -> bool {
        if (pf.flags & PF_VERBATIM) != 0 {
            if self.collect_coverage
                && let Some(key) = pf.verbatim_cov_key.as_deref()
            {
                self.record_directive(None, "verbatim", key);
            }
            self.hint_fmt_off =
                update_fmt_off_from_arena_child(self.arena, ArenaChild::node(node), self.hint_fmt_off);
            self.sink.push_op(FmtOp::VerbatimNode {
                id: node,
                edges: TokenEdges::DEFAULT,
            });
            return true;
        }
        if let Some((sk, no_trailing_sep)) = self.lookup_steerable_prod(prod_idx, pf) {
            if self.collect_coverage
                && let Some(m) = self.cst.prod_meta.get(prod_idx)
            {
                self.record_directive(sk, "steerable", &m.nonterm);
            }
            let sep: &'a str = pf.sep_str.as_deref().unwrap_or(",");
            if self.try_lower_steerable_list(
                node,
                Some((prod_idx, pf)),
                sep,
                pf.sep_id,
                no_trailing_sep || !pf.can_trailing_sep,
                list_mode,
            ) {
                return true;
            }
        } else if (pf.flags & PF_EBNF_SEP) != 0 {
            let sep: &'a str = pf.sep_str.as_deref().unwrap_or(",");
            let no_trailing_sep = (pf.flags & PF_EBNF_SEP_TRAILING) == 0 || !pf.can_trailing_sep;
            if self.try_lower_steerable_list(
                node,
                Some((prod_idx, pf)),
                sep,
                pf.sep_id,
                no_trailing_sep,
                list_mode,
            ) {
                return true;
            }
        }
        false
    }

    #[expect(
        clippy::too_many_lines,
        reason = "handles steerable list fast-reject, policy scope entry, multiline/single-line lowering, and smashed-line span tracking"
    )]
    fn try_lower_steerable_list(
        &mut self,
        node: NodeId,
        pinfo: Option<(usize, &'a ProdFormatInfo)>,
        sep: &'a str,
        sep_id: u16,
        no_trailing_sep: bool,
        list_mode: LowerListMode,
    ) -> bool {
        let nd = self.arena.node(node);
        if list_mode != LowerListMode::ForceMultilineBlock
            && !nd.has_any_newline()
            && !nd.has_line_comment()
            && single_line_max_rendered_width(nd) <= SMASHED_LINE_MAX_CHARS
            && self
                .arena
                .last_token(node)
                .is_none_or(|t| self.arena.token_text(t) != sep)
        {
            return false;
        }
        let items_base = self.items_pool.len();
        let seps_base = self.seps_pool.len();
        if self.collect_coverage {
            self.record_list_wrapper_prods(ArenaChild::node(node));
        }
        collect_separated_items_fast(
            self.arena,
            self.policy,
            node,
            sep,
            &mut self.items_pool,
            &mut self.seps_pool,
        );
        let items_end = self.items_pool.len();
        let seps_end = self.seps_pool.len();
        let items_len = items_end - items_base;
        let seps_len = seps_end - seps_base;
        if items_len == 0 {
            self.items_pool.truncate(items_base);
            self.seps_pool.truncate(seps_base);
            return false;
        }
        let saved_scopes = self.current_node_scopes;
        let saved_tight = self.current_node_tight;
        let _ = self.enter_node_policy(pinfo);
        let has_trailing_sep = seps_len >= items_len;
        let (has_newline, has_line_comment) = shallow_steerable_trivia(
            self.arena,
            None,
            None,
            &self.items_pool[items_base..items_end],
            &self.seps_pool[seps_base..seps_end],
        );

        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        let force_block = list_mode == LowerListMode::ForceMultilineBlock;
        let is_multiline =
            !collapse && (force_block || has_trailing_sep || has_newline || has_line_comment);

        if is_multiline {
            self.sink.push_op(FmtOp::Newline);
            self.lower_steerable_multiline_items_pooled(
                items_base,
                items_len,
                seps_base,
                seps_len,
                sep_id,
                no_trailing_sep,
            );
        } else {
            let track_span = items_len >= SMASHED_LIST_MIN_ITEMS;
            if track_span {
                let second_item_off = (items_len >= 2)
                    .then(|| self.items_pool[items_base + 1])
                    .and_then(|el| arena_child_first_token(self.arena, el))
                    .map(|t| self.arena.token_full_range(t).0);
                let meta_idx = self.sink.push_list_span(ListSpanMeta {
                    node,
                    item_count: u32::try_from(items_len).unwrap_or(u32::MAX),
                    sep_id,
                    second_item_off: second_item_off
                        .and_then(|p| u32::try_from(p).ok())
                        .unwrap_or(0),
                    has_second_item_off: second_item_off.is_some(),
                });
                self.sink.push_op(FmtOp::ListSpanStart { meta_idx });
            }
            for idx in 0..items_len {
                if self.sink.aborted() {
                    break;
                }
                let item = self.items_pool[items_base + idx];
                if let Some(n) = item.as_node() {
                    self.lower_node(n, LowerListMode::Steerable);
                } else if let Some(t) = item.as_token() {
                    self.emit_token(t);
                }
                if idx + 1 < items_len {
                    if idx < seps_len {
                        let sep_tok = self.seps_pool[seps_base + idx];
                        self.emit_token(sep_tok);
                    } else {
                        self.sink.push_op(FmtOp::SynthSep { sep_id });
                    }
                }
            }
            if track_span {
                self.sink.push_op(FmtOp::ListSpanEnd);
            }
        }
        self.current_node_scopes = saved_scopes;
        self.current_node_tight = saved_tight;
        self.items_pool.truncate(items_base);
        self.seps_pool.truncate(seps_base);
        true
    }

    fn lower_steerable_multiline_items_pooled(
        &mut self,
        items_base: usize,
        items_len: usize,
        seps_base: usize,
        seps_len: usize,
        sep_id: u16,
        no_trailing_sep: bool,
    ) {
        let synthesize_trailing = !no_trailing_sep
            && self.mutant != Some(GenericFmtMutantKind::DropSteerableTrailingSep);
        for idx in 0..items_len {
            if self.sink.aborted() {
                break;
            }
            let item = self.items_pool[items_base + idx];
            let first_tok = arena_child_first_token(self.arena, item);
            let lead_toggle = first_tok.and_then(|t| arena_token_leading_fmt_toggle(self.arena, t));
            let item_starts_fmt_off =
                (self.hint_fmt_off && lead_toggle != Some(false)) || lead_toggle == Some(true);
            if !item_starts_fmt_off
                && first_tok.is_some_and(|t| self.arena.token(t).has_leading_blank_line())
            {
                self.sink.push_op(FmtOp::BlankLine);
            }
            if let Some(n) = item.as_node() {
                self.lower_node(n, LowerListMode::Steerable);
            } else if let Some(t) = item.as_token() {
                self.emit_token(t);
            }

            if item_starts_fmt_off
                && self.mutant == Some(GenericFmtMutantKind::DropFmtOffInSteerable)
            {
                self.sink.push_op(FmtOp::Newline);
                continue;
            }

            let is_last = idx + 1 == items_len;
            if !is_last || synthesize_trailing {
                if idx < seps_len {
                    let sep_tok = self.seps_pool[seps_base + idx];
                    self.emit_token(sep_tok);
                } else {
                    self.sink.push_op(FmtOp::SynthSep { sep_id });
                }
            } else if idx < seps_len {
                let sep_tok = self.seps_pool[seps_base + idx];
                self.emit_token(sep_tok);
            }
            self.sink.push_op(FmtOp::Newline);
        }
    }

    fn try_lower_chain(&mut self, node: NodeId, prod_idx: usize) -> bool {
        let children = self.arena.node_children(node);
        if children.len() != 3 || !self.arena.node(node).has_any_newline() {
            return false;
        }
        let mut head: Option<ArenaChild> = None;
        let mut links: Vec<(TokenId, ArenaChild)> = Vec::new();
        self.flatten_chain(node, &mut head, &mut links);
        let Some(head_el) = head else {
            return false;
        };
        if links.is_empty() {
            return false;
        }

        let mut any_break = false;
        let mut step_breaks: Vec<(bool, bool)> = Vec::with_capacity(links.len());
        let mut prev_el = head_el;
        for &(op_tok, rhs_el) in &links {
            let op_t = self.arena.token(op_tok);
            let op_lead_nl = op_t.has_any_newline()
                && self
                    .arena
                    .token_leading(op_tok)
                    .iter()
                    .any(|tr| tr.is_newline());
            let prev_trail_nl = arena_child_last_token(self.arena, prev_el)
                .is_some_and(|t| self.arena.token(t).has_trailing_newline());
            let break_before = op_lead_nl || prev_trail_nl;

            let rhs_lead_nl = arena_child_first_token(self.arena, rhs_el).is_some_and(|t| {
                self.arena.token(t).has_any_newline()
                    && self.arena.token_leading(t).iter().any(|tr| tr.is_newline())
            });
            let break_after = op_t.has_trailing_newline() || rhs_lead_nl;
            if break_before || break_after {
                any_break = true;
            }
            step_breaks.push((break_before, break_after));
            prev_el = rhs_el;
        }
        if !any_break {
            return false;
        }

        if self.collect_coverage
            && let Some(ctor) = self
                .cst
                .prod_meta
                .get(prod_idx)
                .and_then(|m| m.ctor.as_deref())
        {
            self.record_directive(None, "chain", ctor);
        }
        if let Some(nid) = head_el.as_node() {
            self.lower_node(nid, LowerListMode::Steerable);
        } else if let Some(tid) = head_el.as_token() {
            self.emit_token(tid);
        }
        for ((op_tok, rhs_el), (break_before, break_after)) in links.into_iter().zip(step_breaks) {
            if break_before {
                self.sink.push_op(FmtOp::Indent);
                self.sink.push_op(FmtOp::Newline);
                self.emit_token(op_tok);
                self.sink.push_op(FmtOp::Dedent);
            } else {
                self.emit_token(op_tok);
                if break_after {
                    self.sink.push_op(FmtOp::Newline);
                }
            }
            if let Some(nid) = rhs_el.as_node() {
                self.lower_node(nid, LowerListMode::Steerable);
            } else if let Some(tid) = rhs_el.as_token() {
                self.emit_token(tid);
            }
        }
        true
    }

    fn flatten_chain(
        &self,
        node: NodeId,
        head: &mut Option<ArenaChild>,
        links: &mut Vec<(TokenId, ArenaChild)>,
    ) {
        let children = self.arena.node_children(node);
        if children.len() == 3
            && let Some(op_tok) = children[1].as_token()
            && self
                .policy
                .prod_info_for(self.arena.node(node).kind)
                .is_some_and(|(_, pf)| (pf.flags & PF_CHAIN) != 0)
        {
            let lhs = children[0];
            let rhs = children[2];
            if let Some(lhs_node) = lhs.as_node()
                && self.arena.node(lhs_node).child_len == 3
                && self.arena.node_children(lhs_node)[1].as_token().is_some()
                && self
                    .policy
                    .prod_info_for(self.arena.node(lhs_node).kind)
                    .is_some_and(|(_, pf)| (pf.flags & PF_CHAIN) != 0)
            {
                self.flatten_chain(lhs_node, head, links);
            } else {
                *head = Some(lhs);
            }
            if let Some(rhs_node) = rhs.as_node()
                && self.arena.node(rhs_node).child_len == 3
                && self.arena.node_children(rhs_node)[1].as_token().is_some()
                && self
                    .policy
                    .prod_info_for(self.arena.node(rhs_node).kind)
                    .is_some_and(|(_, pf)| (pf.flags & PF_CHAIN) != 0)
            {
                let slot = links.len();
                links.push((op_tok, rhs));
                let mut rhs_head = None;
                self.flatten_chain(rhs_node, &mut rhs_head, links);
                if let Some(rh_el) = rhs_head {
                    links[slot].1 = rh_el;
                }
                return;
            }
            links.push((op_tok, rhs));
        }
    }
}

// ---------------------------------------------------------------------------
// Shared arena traversal helpers (consumed by lower.rs, print.rs, and pipeline.rs)
// ---------------------------------------------------------------------------

/// Exact sound upper bound on single-line rendered char width of `n`:
/// formatting inserts at most 1 space per inter-token gap (`last_tok - first_tok`), plus at most
/// 1 space per comment gap when `n.has_comments()`.
#[inline]
pub(super) fn single_line_max_rendered_width(n: &kayo_lang_core::lang::syntax_tree::ArenaNode) -> usize {
    let gaps = if n.first_tok == ARENA_NO_TOKEN || n.last_tok == ARENA_NO_TOKEN {
        0
    } else {
        (n.last_tok.saturating_sub(n.first_tok)) as usize
    };
    let comment_slack = if n.has_comments() {
        gaps.saturating_add((n.full_len as usize) / 2).saturating_add(4)
    } else {
        0
    };
    (n.full_len as usize)
        .saturating_add(gaps)
        .saturating_add(comment_slack)
}

/// Shared steerable-spine descent predicate used by `scan_steerable_spine_shallow`,
/// `steerable_spine_children_may_be_smashed`, and `collect_separated_items_for_lhs` so lint
/// pruning and formatter lowering can never drift.
#[inline]
fn next_steerable_spine_child(
    policy: &CompiledFormatPolicy,
    child_kind: SyntaxKind,
    is_unit_wrapper: bool,
    my_lhs: u16,
    parent_is_ebnf_sep: bool,
    sep: &str,
) -> Option<(u16, bool)> {
    let (_, pf) = policy.prod_info_for(child_kind)?;
    let same_nt_or_ebnf = (my_lhs != u16::MAX && pf.lhs_nt == my_lhs)
        || (parent_is_ebnf_sep
            && (pf.flags & PF_EBNF_SEP) != 0
            && pf.sep_str.as_deref().unwrap_or(",") == sep);
    let unit_steerable_delegate = is_unit_wrapper
        && (pf.flags & PF_MAYBE_STEERABLE) != 0
        && pf.sep_str.as_deref().unwrap_or(",") == sep;
    if same_nt_or_ebnf || unit_steerable_delegate {
        let next_lhs = if unit_steerable_delegate {
            pf.lhs_nt
        } else {
            my_lhs
        };
        let next_ebnf = if unit_steerable_delegate {
            (pf.flags & PF_EBNF_SEP) != 0
        } else {
            parent_is_ebnf_sep
        };
        Some((next_lhs, next_ebnf))
    } else {
        None
    }
}

#[derive(Default)]
struct ShallowSpineScan {
    items: usize,
    seps: usize,
    shallow_multiline: bool,
    prev_item_trailing_ml: bool,
}

/// Zero-allocation shallow steerable-spine scanner mirroring `collect_separated_items_for_lhs`
/// and `shallow_steerable_trivia`: determines whether THIS steerable list can possibly remain
/// single-line with `>= SMASHED_LIST_MIN_ITEMS` items, avoiding Pass-1/2 lowering on every
/// already-multiline `KStmtList` / `KFieldList` without leaking external leading/trailing trivia
/// from undelimited lists.
fn scan_steerable_spine_shallow(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    my_lhs: u16,
    parent_is_ebnf_sep: bool,
    sep: &str,
    scan: &mut ShallowSpineScan,
) {
    let children = arena.node_children(node);
    let is_unit_wrapper = children.len() == 1;
    for &el in children {
        if let Some(t) = el.as_token() {
            let tk = arena.token(t);
            if arena.token_text(t) == sep {
                scan.seps += 1;
                if tk.has_any_newline() || tk.has_line_comment() {
                    scan.shallow_multiline = true;
                }
            } else if tk.full_len > 0 {
                if scan.prev_item_trailing_ml {
                    scan.shallow_multiline = true;
                }
                let is_first = scan.items == 0;
                scan.items += 1;
                if !is_first
                    && !scan.shallow_multiline
                    && ((tk.has_any_newline()
                        && arena.token_leading(t).iter().any(|tr| tr.is_newline()))
                        || (tk.has_leading_comment()
                            && arena
                                .token_leading(t)
                                .iter()
                                .any(|tr| tr.kind == TriviaKind::LineComment)))
                {
                    scan.shallow_multiline = true;
                }
                scan.prev_item_trailing_ml = tk.has_trailing_newline()
                    || (tk.has_trailing_comment()
                        && arena
                            .token_trailing(t)
                            .iter()
                            .any(|tr| tr.kind == TriviaKind::LineComment));
            }
        } else if let Some(n) = el.as_node() {
            let nd = arena.node(n);
            if let Some((next_lhs, next_ebnf)) = next_steerable_spine_child(
                policy,
                nd.kind,
                is_unit_wrapper,
                my_lhs,
                parent_is_ebnf_sep,
                sep,
            ) {
                scan_steerable_spine_shallow(arena, policy, n, next_lhs, next_ebnf, sep, scan);
                continue;
            }
            if nd.full_len > 0 {
                if scan.prev_item_trailing_ml {
                    scan.shallow_multiline = true;
                }
                let is_first = scan.items == 0;
                scan.items += 1;
                if !is_first
                    && !scan.shallow_multiline
                    && let Some(ft) = arena.first_token(n)
                {
                    let t = arena.token(ft);
                    if (t.has_any_newline()
                        && arena.token_leading(ft).iter().any(|tr| tr.is_newline()))
                        || (t.has_leading_comment()
                            && arena
                                .token_leading(ft)
                                .iter()
                                .any(|tr| tr.kind == TriviaKind::LineComment))
                    {
                        scan.shallow_multiline = true;
                    }
                }
                scan.prev_item_trailing_ml = arena.last_token(n).is_some_and(|lt| {
                    let t = arena.token(lt);
                    t.has_trailing_newline()
                        || (t.has_trailing_comment()
                            && arena
                                .token_trailing(lt)
                                .iter()
                                .any(|tr| tr.kind == TriviaKind::LineComment))
                });
            }
        }
    }
}

/// Checks whether any non-spine item subtree inside an already-multiline or short steerable list
/// may contain an inner smashed list.
fn steerable_spine_children_may_be_smashed(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    my_lhs: u16,
    parent_is_ebnf_sep: bool,
    sep: &str,
) -> bool {
    let children = arena.node_children(node);
    let is_unit_wrapper = children.len() == 1;
    for &el in children {
        let Some(n) = el.as_node() else {
            continue;
        };
        let nd = arena.node(n);
        if let Some((next_lhs, next_ebnf)) = next_steerable_spine_child(
            policy,
            nd.kind,
            is_unit_wrapper,
            my_lhs,
            parent_is_ebnf_sep,
            sep,
        ) {
            if steerable_spine_children_may_be_smashed(
                arena, policy, n, next_lhs, next_ebnf, sep,
            ) {
                return true;
            }
            continue;
        }
        if subtree_may_contain_smashed_list(arena, policy, n) {
            return true;
        }
    }
    false
}

/// Sound monotone over-approximation for fast `lint_arena_smashed_lines` skipping:
/// returns `false` ONLY when NO steerable list inside `node` can possibly exceed
/// `SMASHED_LINE_MAX_CHARS` (prunes already-multiline or `< 4`-item steerable spines in zero
/// allocations while recursing into their item subtrees!).
pub(super) fn subtree_may_contain_smashed_list(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
) -> bool {
    let n = *arena.node(node);
    if single_line_max_rendered_width(&n) <= SMASHED_LINE_MAX_CHARS {
        return false;
    }
    if n.kind == GRAMMAR_ERROR_KIND {
        return false;
    }
    if let Some((_, pf)) = policy.prod_info_for(n.kind) {
        if (pf.flags & PF_VERBATIM) != 0 {
            return false;
        }
        if (pf.flags & PF_MAYBE_STEERABLE) != 0 {
            let sep = pf.sep_str.as_deref().unwrap_or(",");
            let is_ebnf = (pf.flags & PF_EBNF_SEP) != 0;
            let mut scan = ShallowSpineScan::default();
            scan_steerable_spine_shallow(arena, policy, node, pf.lhs_nt, is_ebnf, sep, &mut scan);
            if scan.items >= SMASHED_LIST_MIN_ITEMS
                && !scan.shallow_multiline
                && scan.seps < scan.items
            {
                return true;
            }
            return steerable_spine_children_may_be_smashed(
                arena, policy, node, pf.lhs_nt, is_ebnf, sep,
            );
        }
    }
    for &ch in arena.node_children(node) {
        if let Some(cid) = ch.as_node()
            && subtree_may_contain_smashed_list(arena, policy, cid)
        {
            return true;
        }
    }
    false
}

/// Resolves group family info for `group` matching, unwrapping left-factored wrapper productions.
#[inline]
pub(super) fn item_group_info<'a>(
    arena: &SyntaxArena,
    policy: &'a CompiledFormatPolicy,
    item: NodeId,
) -> Option<&'a ProdFormatInfo> {
    let outer = policy
        .prod_info_for(arena.node(item).kind)
        .map(|(_, pf)| pf);
    if let Some(pf) = outer
        && pf.group_key.is_some()
    {
        return Some(pf);
    }
    for &el in arena.node_children(item) {
        if let Some(nid) = el.as_node()
            && let Some((_, pf)) = policy.prod_info_for(arena.node(nid).kind)
            && pf.group_key.is_some()
        {
            return Some(pf);
        }
    }
    outer
}

#[inline]
pub(super) fn items_in_same_group_family(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    a: NodeId,
    b: NodeId,
) -> bool {
    let Some(pa) = item_group_info(arena, policy, a) else {
        return false;
    };
    let Some(pb) = item_group_info(arena, policy, b) else {
        return false;
    };
    policy.same_group_family(pa, pb)
}

#[inline]
pub(super) fn arena_child_first_token(arena: &SyntaxArena, el: ArenaChild) -> Option<TokenId> {
    if let Some(tid) = el.as_token() {
        Some(tid)
    } else if let Some(nid) = el.as_node() {
        arena.first_token(nid)
    } else {
        None
    }
}

#[inline]
pub(super) fn arena_child_last_token(arena: &SyntaxArena, el: ArenaChild) -> Option<TokenId> {
    if let Some(tid) = el.as_token() {
        Some(tid)
    } else if let Some(nid) = el.as_node() {
        arena.last_token(nid)
    } else {
        None
    }
}

fn shallow_steerable_trivia(
    arena: &SyntaxArena,
    open_tok: Option<TokenId>,
    close_tok: Option<TokenId>,
    items: &[ArenaChild],
    seps: &[TokenId],
) -> (bool, bool) {
    let mut has_newline = false;
    let mut has_line_comment = false;

    if let Some(ot) = open_tok {
        let t = arena.token(ot);
        if t.has_trailing_newline() {
            has_newline = true;
        }
        if t.has_trailing_comment()
            && arena
                .token_trailing(ot)
                .iter()
                .any(|tr| tr.kind == TriviaKind::LineComment)
        {
            has_line_comment = true;
        }
    }
    if let Some(ct) = close_tok {
        let t = arena.token(ct);
        if t.has_any_newline()
            && arena.token_leading(ct).iter().any(|tr| tr.is_newline())
        {
            has_newline = true;
        }
        if t.has_leading_comment()
            && arena
                .token_leading(ct)
                .iter()
                .any(|tr| tr.kind == TriviaKind::LineComment)
        {
            has_line_comment = true;
        }
    }
    for &st in seps {
        let t = arena.token(st);
        if t.has_any_newline() {
            has_newline = true;
        }
        if t.has_line_comment() {
            has_line_comment = true;
        }
    }
    for (idx, &item) in items.iter().enumerate() {
        if (idx > 0 || open_tok.is_some())
            && let Some(ft) = arena_child_first_token(arena, item)
        {
            let t = arena.token(ft);
            if t.has_any_newline()
                && arena.token_leading(ft).iter().any(|tr| tr.is_newline())
            {
                has_newline = true;
            }
            if t.has_leading_comment()
                && arena
                    .token_leading(ft)
                    .iter()
                    .any(|tr| tr.kind == TriviaKind::LineComment)
            {
                has_line_comment = true;
            }
        }
        if (idx + 1 < items.len() || close_tok.is_some())
            && let Some(lt) = arena_child_last_token(arena, item)
        {
            let t = arena.token(lt);
            if t.has_trailing_newline() {
                has_newline = true;
            }
            if t.has_trailing_comment()
                && arena
                    .token_trailing(lt)
                    .iter()
                    .any(|tr| tr.kind == TriviaKind::LineComment)
            {
                has_line_comment = true;
            }
        }
    }
    (has_newline, has_line_comment)
}

fn collect_repeated_items(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    out: &mut Vec<NodeId>,
) {
    let n = arena.node(node);
    let is_list_wrapper = policy
        .prod_info_for(n.kind)
        .is_some_and(|(_, pf)| (pf.flags & PF_RECURSIVE_LIST) != 0);
    if is_list_wrapper {
        for &el in arena.node_children(node) {
            if let Some(child) = el.as_node() {
                collect_repeated_items(arena, policy, child, out);
            }
        }
    } else if n.child_len > 0 {
        out.push(node);
    }
}

fn collect_inner_steerable_elements(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    el: ArenaChild,
    sep: &str,
    items: &mut Vec<ArenaChild>,
    seps: &mut Vec<TokenId>,
) {
    if let Some(t) = el.as_token() {
        if arena.token_text(t) == sep {
            seps.push(t);
        } else if arena.token(t).full_len > 0 {
            items.push(el);
        }
    } else if let Some(n) = el.as_node() {
        let nd = arena.node(n);
        if policy.prod_info_for(nd.kind).is_some_and(|(_, pf)| {
            (pf.flags & PF_MAYBE_STEERABLE) != 0 && pf.sep_str.as_deref().unwrap_or(",") == sep
        }) {
            collect_separated_items_fast(arena, policy, n, sep, items, seps);
        } else if nd.full_len > 0 {
            items.push(el);
        }
    }
}

pub(super) fn collect_separated_items_fast(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    sep: &str,
    items: &mut Vec<ArenaChild>,
    seps: &mut Vec<TokenId>,
) {
    let (my_lhs, parent_is_ebnf_sep) = policy
        .prod_info_for(arena.node(node).kind)
        .map_or((u16::MAX, false), |(_, pf)| {
            (pf.lhs_nt, (pf.flags & PF_EBNF_SEP) != 0)
        });
    collect_separated_items_for_lhs(
        arena,
        policy,
        node,
        my_lhs,
        parent_is_ebnf_sep,
        sep,
        items,
        seps,
    );
}

#[expect(clippy::too_many_arguments, reason = "zero-alloc recursive steerable spine collector")]
fn collect_separated_items_for_lhs(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    my_lhs: u16,
    parent_is_ebnf_sep: bool,
    sep: &str,
    items: &mut Vec<ArenaChild>,
    seps: &mut Vec<TokenId>,
) {
    let children = arena.node_children(node);
    let is_unit_wrapper = children.len() == 1;
    for &el in children {
        if let Some(t) = el.as_token() {
            if arena.token_text(t) == sep {
                seps.push(t);
            } else if arena.token(t).full_len > 0 {
                items.push(el);
            }
        } else if let Some(n) = el.as_node() {
            let nd = arena.node(n);
            if let Some((next_lhs, next_ebnf)) = next_steerable_spine_child(
                policy,
                nd.kind,
                is_unit_wrapper,
                my_lhs,
                parent_is_ebnf_sep,
                sep,
            ) {
                collect_separated_items_for_lhs(
                    arena, policy, n, next_lhs, next_ebnf, sep, items, seps,
                );
                continue;
            }
            if nd.full_len > 0 {
                items.push(el);
            }
        }
    }
}
