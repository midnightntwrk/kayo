#![forbid(unsafe_code)]
//! Flat-arena single-pass generic CST formatting engine (`GenericCstFormatter`).

use super::coverage::{GenericFmtCoverage, GenericFmtMutantKind, collect_arena_2d_coverage};
use super::policy::{
    ChildBindingAction, CompiledFormatPolicy, NO_SCOPE, PF_BLOCK, PF_CHAIN, PF_EBNF_SEP,
    PF_HAS_BRACE, PF_HAS_DELIM_PAIR, PF_INLINE, PF_LINE_NT, PF_MAYBE_STEERABLE, PF_RECURSIVE_LIST,
    PF_SOFT_LINE, PF_STEERABLE, PF_STEERABLE_NO_TRAIL, PF_TIGHT, PF_VERBATIM, ProdFormatInfo,
    TF_DEFAULT_NO_SPACE_AFTER, TF_DEFAULT_NO_SPACE_BEFORE, TF_SPACE_AFTER, TF_SPACE_BEFORE,
    TF_SPACE_INSIDE_OPEN, TF_TIGHT_AFTER, TF_TIGHT_BEFORE, TF_TIGHT_INSIDE_OPEN,
};
use crate::lang::cst::{GRAMMAR_EOF_KIND, GRAMMAR_ERROR_KIND, GRAMMAR_NT_BASE, GrammarCstResult};
use crate::lang::cst_runtime::CompiledGrammarRuntime;
use crate::lang::fmt::lint::{
    GIANT_ATOM_MIN_LEN, LintTextEdit, SMASHED_LINE_MAX_CHARS, SMASHED_LIST_MIN_ITEMS,
    SmashedLineLint, arena_token_leading_fmt_toggle, arena_token_trailing_fmt_toggle,
    child_contains_fmt_on_toggle, collect_fmt_off_byte_ranges_arena,
    update_fmt_off_from_arena_child,
};
use crate::lang::fmt::trivia_emit::FmtBuffer;
use crate::lang::syntax_tree::{
    ARENA_NO_TOKEN, ArenaChild, NodeId, SyntaxArena, SyntaxKind, TokenId, offset_to_line_col,
};
use crate::lang::trivia::TriviaKind;

#[derive(Clone, Copy, PartialEq, Eq)]
enum GenericFmtToggle {
    Active,
    VerbatimOff,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DelimListMode {
    Steerable,
    ForceMultilineBlock,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TightMode {
    Normal,
    ShallowTight,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OpenedInside {
    Tight,
    Space,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SpaceOverride {
    Tight,
    Space,
}

pub(crate) fn format_grammar_cst_once<'a>(
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> (String, GenericFmtCoverage, Vec<SmashedLineLint>) {
    let off_ranges = collect_fmt_off_byte_ranges_arena(&cst.arena);
    let mut f = GenericCstFormatter::new(rt, cst, policy, src, mutant, collect_coverage, &off_ranges);
    f.fmt_node(cst.arena.root, DelimListMode::Steerable);
    if f.fmt_toggle != GenericFmtToggle::VerbatimOff
        && !f.buf.is_empty()
        && !f.buf.ends_with_byte(b'\n')
    {
        f.buf.push_byte(b'\n');
    }
    if collect_coverage {
        collect_arena_2d_coverage(&cst.arena, policy, &mut f.coverage);
    }
    (f.buf.out, f.coverage, f.lints)
}

/// Zero-allocation Pass-2 idempotence verifier (`FMT-27`): verifies that formatting `cst` produces
/// the exact bytes of `expected` without allocating a second output `String`, failing fast on the
/// first differing byte. On exact match returns `Ok(lints)`. On mismatch returns `Err(diff_line)`.
pub(crate) fn verify_grammar_cst_idempotent<'a>(
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    expected: &'a str,
    mutant: Option<GenericFmtMutantKind>,
) -> Result<Vec<SmashedLineLint>, String> {
    let off_ranges = collect_fmt_off_byte_ranges_arena(&cst.arena);
    let mut f = GenericCstFormatter::<true>::new_verify(rt, cst, policy, expected, mutant, &off_ranges);
    f.fmt_node(cst.arena.root, DelimListMode::Steerable);
    if !f.buf.verify_failed
        && f.fmt_toggle != GenericFmtToggle::VerbatimOff
        && !f.buf.is_empty()
        && !f.buf.ends_with_byte(b'\n')
    {
        f.buf.push_byte(b'\n');
    }
    if f.buf.matches_exact() {
        return Ok(f.lints);
    }
    let (second, _, _) = format_grammar_cst_once(rt, cst, policy, expected, mutant, false);
    Err(crate::lang::fmt::oracle::first_diff_line(expected, &second))
}

/// Zero-shadow-logic `O(N)` subtree-pruned arena `smashed-line` linter (`FMT-29b`):
/// uses ONLY a mathematically sound monotone over-approximation to skip top-level declarations
/// that cannot possibly contain a crammed single-line steerable list (allocating zero bytes on
/// virtually all clean files), and formats any surviving top-level declaration through the exact
/// same [`GenericCstFormatter`] — guaranteeing 100% parity with `format_grammar_cst_once.lints`.
pub(crate) fn lint_arena_smashed_lines(
    rt: &CompiledGrammarRuntime,
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    src: &str,
) -> Vec<SmashedLineLint> {
    let mut top_items = Vec::new();
    super::pipeline::collect_top_level_items(cst, cst.arena.root, &mut top_items);
    if top_items.is_empty() {
        if (cst.arena.node(cst.arena.root).full_len as usize).saturating_mul(2)
            <= SMASHED_LINE_MAX_CHARS
        {
            return Vec::new();
        }
        top_items.push(cst.arena.root);
    }

    let mut off_ranges: Option<Vec<(usize, usize)>> = None;
    let mut out = Vec::new();
    for item in top_items {
        if !subtree_may_contain_smashed_list(&cst.arena, policy, item, u16::MAX) {
            continue;
        }
        let off = off_ranges.get_or_insert_with(|| collect_fmt_off_byte_ranges_arena(&cst.arena));
        let (is, ie) = cst.arena.node_trimmed_range(item);
        if off.iter().any(|&(os, oe)| is >= os && ie <= oe) {
            continue;
        }
        let cap = (cst.arena.node(item).full_len as usize).saturating_add(64);
        let mut f = GenericCstFormatter::new_with_cap(
            rt,
            cst,
            policy,
            src,
            None,
            false,
            off,
            cap,
        );
        if off.iter().any(|&(os, oe)| is >= os && is < oe) {
            f.fmt_toggle = GenericFmtToggle::VerbatimOff;
        }
        f.fmt_node(item, DelimListMode::Steerable);
        out.extend(f.lints);
    }
    out
}

/// Exact sound upper bound on the single-line rendered char width of `n`:
/// on one line, formatting inserts at most 1 space per inter-token gap (`last_tok - first_tok`).
/// Monotone across parent/child subtrees (`child_bound <= parent_bound`).
#[inline]
fn single_line_max_rendered_width(n: &crate::lang::syntax_tree::ArenaNode) -> usize {
    let gaps = if n.first_tok == ARENA_NO_TOKEN || n.last_tok == ARENA_NO_TOKEN {
        0
    } else {
        (n.last_tok.saturating_sub(n.first_tok)) as usize
    };
    (n.full_len as usize).saturating_add(gaps)
}

/// Sound monotone over-approximation: returns `false` ONLY when NO `try_fmt_steerable_list`
/// call anywhere inside `node` can possibly emit a [`SmashedLineLint`].
fn subtree_may_contain_smashed_list(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    parent_steerable_lhs: u16,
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
        if (pf.flags & PF_MAYBE_STEERABLE) != 0 && pf.lhs_nt != parent_steerable_lhs {
            let sep = pf.sep_str.as_deref().unwrap_or(",");
            let mut item_count = 0usize;
            let mut sep_count = 0usize;
            let mut has_shallow_break = false;
            scan_steerable_spine_shallow(
                arena,
                policy,
                node,
                pf.lhs_nt,
                sep,
                &mut item_count,
                &mut sep_count,
                &mut has_shallow_break,
            );
            let has_trailing_sep = sep_count >= item_count && item_count > 0;
            if !has_shallow_break && !has_trailing_sep && item_count >= SMASHED_LIST_MIN_ITEMS {
                return true;
            }
            // This list itself is multi-line or too few items: still check nested items inside it!
            return steerable_spine_children_may_be_smashed(arena, policy, node, pf.lhs_nt);
        }
    }
    for &ch in arena.node_children(node) {
        if let Some(cid) = ch.as_node()
            && subtree_may_contain_smashed_list(arena, policy, cid, u16::MAX)
        {
            return true;
        }
    }
    false
}

#[expect(clippy::too_many_arguments, reason = "zero-alloc recursive spine scanner for sound lint pruning")]
fn scan_steerable_spine_shallow(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    my_lhs: u16,
    sep: &str,
    item_count: &mut usize,
    sep_count: &mut usize,
    has_shallow_break: &mut bool,
) {
    if *has_shallow_break {
        return;
    }
    for &el in arena.node_children(node) {
        if *has_shallow_break {
            return;
        }
        if let Some(t) = el.as_token() {
            if arena.token_text(t) == sep {
                *sep_count += 1;
                let tok = arena.token(t);
                if tok.has_any_newline() || tok.has_line_comment() {
                    *has_shallow_break = true;
                    return;
                }
            } else if arena.token(t).full_len > 0 {
                *item_count += 1;
                let tok = arena.token(t);
                if tok.has_any_newline() || tok.has_line_comment() {
                    *has_shallow_break = true;
                    return;
                }
            }
        } else if let Some(n) = el.as_node() {
            let nd = arena.node(n);
            let is_spine = policy.prod_info_for(nd.kind).is_some_and(|(_, pf)| {
                pf.lhs_nt == my_lhs || (pf.flags & PF_EBNF_SEP) != 0
            });
            if is_spine {
                scan_steerable_spine_shallow(
                    arena,
                    policy,
                    n,
                    my_lhs,
                    sep,
                    item_count,
                    sep_count,
                    has_shallow_break,
                );
            } else if nd.full_len > 0 {
                *item_count += 1;
                if let Some(ft) = arena.first_token(n) {
                    let ftok = arena.token(ft);
                    if (ftok.has_any_newline()
                        && arena.token_leading(ft).iter().any(|tr| tr.is_newline()))
                        || (ftok.has_leading_comment()
                            && arena
                                .token_leading(ft)
                                .iter()
                                .any(|tr| tr.kind == TriviaKind::LineComment))
                    {
                        *has_shallow_break = true;
                        return;
                    }
                }
                if let Some(lt) = arena.last_token(n) {
                    let ltok = arena.token(lt);
                    if ltok.has_trailing_newline()
                        || (ltok.has_trailing_comment()
                            && arena
                                .token_trailing(lt)
                                .iter()
                                .any(|tr| tr.kind == TriviaKind::LineComment))
                    {
                        *has_shallow_break = true;
                        return;
                    }
                }
            }
        }
    }
}

fn steerable_spine_children_may_be_smashed(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    my_lhs: u16,
) -> bool {
    for &el in arena.node_children(node) {
        if let Some(n) = el.as_node() {
            let nd = arena.node(n);
            let is_spine = policy.prod_info_for(nd.kind).is_some_and(|(_, pf)| {
                pf.lhs_nt == my_lhs || (pf.flags & PF_EBNF_SEP) != 0
            });
            if is_spine {
                if steerable_spine_children_may_be_smashed(arena, policy, n, my_lhs) {
                    return true;
                }
            } else if subtree_may_contain_smashed_list(arena, policy, n, u16::MAX) {
                return true;
            }
        }
    }
    false
}

pub(super) struct GenericCstFormatter<'a, const VERIFY: bool = false> {
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    arena: &'a SyntaxArena,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
    off_ranges: &'a [(usize, usize)],
    pub(super) buf: FmtBuffer<'a, VERIFY>,
    prev_text: Option<&'a str>,
    prev_tid: u16,
    prev_had_trailing_trivia: bool,
    prev_space_after: Option<SpaceOverride>,
    fmt_toggle: GenericFmtToggle,
    current_node_scopes: [u16; 2],
    current_node_tight: TightMode,
    in_inline_single_line: bool,
    node_depth: u32,
    active_tight_inside: Vec<(u32, &'a str)>,
    active_space_inside: Vec<(u32, &'a str)>,
    just_opened_inside: Option<OpenedInside>,
    coverage: GenericFmtCoverage,
    lints: Vec<SmashedLineLint>,
}

impl<'a> GenericCstFormatter<'a, false> {
    pub(super) fn new(
        rt: &'a CompiledGrammarRuntime,
        cst: &'a GrammarCstResult,
        policy: &'a CompiledFormatPolicy,
        src: &'a str,
        mutant: Option<GenericFmtMutantKind>,
        collect_coverage: bool,
        off_ranges: &'a [(usize, usize)],
    ) -> Self {
        Self::new_with_cap(
            rt,
            cst,
            policy,
            src,
            mutant,
            collect_coverage,
            off_ranges,
            src.len() + 64,
        )
    }

    #[expect(clippy::too_many_arguments, reason = "internal formatter constructor with explicit output capacity")]
    fn new_with_cap(
        rt: &'a CompiledGrammarRuntime,
        cst: &'a GrammarCstResult,
        policy: &'a CompiledFormatPolicy,
        src: &'a str,
        mutant: Option<GenericFmtMutantKind>,
        collect_coverage: bool,
        off_ranges: &'a [(usize, usize)],
        cap: usize,
    ) -> Self {
        Self {
            rt,
            cst,
            arena: &cst.arena,
            policy,
            src,
            mutant,
            collect_coverage,
            off_ranges,
            buf: FmtBuffer::new(cap, 4),
            prev_text: None,
            prev_tid: u16::MAX,
            prev_had_trailing_trivia: false,
            prev_space_after: None,
            fmt_toggle: GenericFmtToggle::Active,
            current_node_scopes: [NO_SCOPE, NO_SCOPE],
            current_node_tight: TightMode::Normal,
            in_inline_single_line: false,
            node_depth: 0,
            active_tight_inside: Vec::new(),
            active_space_inside: Vec::new(),
            just_opened_inside: None,
            coverage: GenericFmtCoverage::default(),
            lints: Vec::new(),
        }
    }
}

impl<'a> GenericCstFormatter<'a, true> {
    fn new_verify(
        rt: &'a CompiledGrammarRuntime,
        cst: &'a GrammarCstResult,
        policy: &'a CompiledFormatPolicy,
        expected: &'a str,
        mutant: Option<GenericFmtMutantKind>,
        off_ranges: &'a [(usize, usize)],
    ) -> Self {
        Self {
            rt,
            cst,
            arena: &cst.arena,
            policy,
            src: expected,
            mutant,
            collect_coverage: false,
            off_ranges,
            buf: FmtBuffer::new_verify(expected, 4),
            prev_text: None,
            prev_tid: u16::MAX,
            prev_had_trailing_trivia: false,
            prev_space_after: None,
            fmt_toggle: GenericFmtToggle::Active,
            current_node_scopes: [NO_SCOPE, NO_SCOPE],
            current_node_tight: TightMode::Normal,
            in_inline_single_line: false,
            node_depth: 0,
            active_tight_inside: Vec::new(),
            active_space_inside: Vec::new(),
            just_opened_inside: None,
            coverage: GenericFmtCoverage::default(),
            lints: Vec::new(),
        }
    }
}

impl<'a, const VERIFY: bool> GenericCstFormatter<'a, VERIFY> {

    #[inline]
    fn next_non_trivia_text_after(&self, tok: TokenId) -> Option<&'a str> {
        let next_idx = (tok.0 as usize) + 1;
        let next_tok = self.arena.tokens.get(next_idx)?;
        if next_tok.kind == GRAMMAR_EOF_KIND || next_tok.text_len == 0 {
            return None;
        }
        Some(self.arena.token_text(TokenId(tok.0 + 1)))
    }

    pub(super) fn items_in_same_group_family(&self, a: NodeId, b: NodeId) -> bool {
        let Some(pa) = self.item_group_info(a) else {
            return false;
        };
        let Some(pb) = self.item_group_info(b) else {
            return false;
        };
        self.policy.same_group_family(pa, pb)
    }

    #[inline]
    fn effective_indent(&self) -> usize {
        if self.mutant == Some(GenericFmtMutantKind::DropBlockIndent) {
            0
        } else {
            self.buf.indent
        }
    }

    #[inline]
    fn ensure_newline(&mut self) {
        if self.fmt_toggle == GenericFmtToggle::VerbatimOff {
            return;
        }
        self.buf.ensure_newline();
        self.prev_text = None;
        self.prev_tid = u16::MAX;
        self.prev_space_after = None;
    }

    #[inline]
    fn ensure_blank_line(&mut self) {
        if self.fmt_toggle == GenericFmtToggle::VerbatimOff {
            return;
        }
        self.buf.ensure_blank_line();
        self.prev_text = None;
        self.prev_tid = u16::MAX;
        self.prev_space_after = None;
    }

    fn record_directive(&mut self, prefix: Option<&str>, kind: &str, arg: &str) {
        if !self.collect_coverage {
            return;
        }
        let key = match prefix {
            Some(s) => format!("in:{s}:{kind}:{arg}"),
            None => format!("{kind}:{arg}"),
        };
        self.coverage.directives_hit.insert(key);
    }

    fn record_pair_directive(&mut self, prefix: Option<&str>, kind: &str, a: &str, b: &str) {
        if !self.collect_coverage {
            return;
        }
        let key = match prefix {
            Some(s) => format!("in:{s}:{kind}:{a}:{b}"),
            None => format!("{kind}:{a}:{b}"),
        };
        self.coverage.directives_hit.insert(key);
    }

    fn record_list_wrapper_prods(&mut self, el: ArenaChild) {
        let Some(nid) = el.as_node() else {
            return;
        };
        let kind = self.arena.node(nid).kind;
        if let Some((prod_idx, pf)) = self.policy.prod_info_for(kind)
            && (pf.flags & (PF_RECURSIVE_LIST | PF_EBNF_SEP)) != 0
        {
            if let Some(m) = self.cst.prod_meta.get(prod_idx) {
                self.coverage.prods_hit.insert(m.label.clone());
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
    fn scope_has_tight_inside_brace(&self) -> bool {
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE && self.policy.scopes[usize::from(sid)].tight_inside_brace {
                return true;
            }
        }
        self.policy
            .scopes
            .first()
            .is_some_and(|s| s.tight_inside_brace)
    }

    #[inline]
    fn scope_has_space_inside_brace(&self) -> bool {
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE && self.policy.scopes[usize::from(sid)].space_inside_brace {
                return true;
            }
        }
        self.policy
            .scopes
            .first()
            .is_some_and(|s| s.space_inside_brace)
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

    #[inline]
    fn check_compiled_scope_space(
        &mut self,
        sid: usize,
        prev_tid: u16,
        next_tid: u16,
        prev: &str,
        next: &str,
    ) -> Option<bool> {
        let sc = &self.policy.scopes[sid];
        if let (Some(&pf), Some(&nf)) = (
            sc.term_flags.get(usize::from(prev_tid)),
            sc.term_flags.get(usize::from(next_tid)),
        ) {
            if (nf & TF_SPACE_BEFORE) != 0 {
                if self.collect_coverage {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "space_before", next);
                }
                return Some(true);
            }
            if (pf & TF_SPACE_AFTER) != 0 {
                if self.collect_coverage {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "space_after", prev);
                }
                return Some(true);
            }
            if (nf & TF_TIGHT_BEFORE) != 0 {
                if self.collect_coverage {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "tight_before", next);
                    self.record_directive(sk, "tight_around", next);
                }
                return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
            }
            if (pf & TF_TIGHT_AFTER) != 0 {
                if self.collect_coverage {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "tight_after", prev);
                    self.record_directive(sk, "tight_around", prev);
                }
                return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
            }
            return None;
        }
        // Fallback for synthetic tokens without a `term_id`.
        let sk = sc.key.as_deref();
        if sc.raw.space_before.contains(next) {
            self.record_directive(sk, "space_before", next);
            return Some(true);
        }
        if sc.raw.space_after.contains(prev) {
            self.record_directive(sk, "space_after", prev);
            return Some(true);
        }
        if sc.raw.tight_before.contains(next) {
            self.record_directive(sk, "tight_before", next);
            self.record_directive(sk, "tight_around", next);
            return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
        }
        if sc.raw.tight_after.contains(prev) {
            self.record_directive(sk, "tight_after", prev);
            self.record_directive(sk, "tight_around", prev);
            return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
        }
        None
    }

    #[inline]
    #[expect(clippy::too_many_arguments, reason = "hot spacing decision needs prev/next/next2 lookahead and scope flags")]
    fn decide_space(
        &mut self,
        prev_tid: u16,
        next_tid: u16,
        prev: &str,
        next: &str,
        next2: Option<&str>,
        adjacent_raw: bool,
        at_first_child: bool,
    ) -> bool {
        // L1-resident root-scope bitmatrix fast path (`FMT-27`): 1 load + 1 shift for the common
        // unscoped, non-coverage, non-mutant case!
        if !self.collect_coverage
            && self.mutant.is_none()
            && self.current_node_scopes == [NO_SCOPE, NO_SCOPE]
            && self.just_opened_inside.is_none()
            && self.active_tight_inside.is_empty()
            && self.active_space_inside.is_empty()
            && self.prev_space_after.is_none()
            && self.current_node_tight == TightMode::Normal
            && !(prev == ">" && next == ">" && adjacent_raw)
            && let Some(raw_decision) = self.policy.root_space_raw(prev_tid, next_tid)
        {
            if raw_decision {
                return true;
            }
            return self
                .rt
                .tokens_merge_under_lexer(prev, next, next2, adjacent_raw);
        }
        let raw_decision =
            self.decide_space_raw(prev_tid, next_tid, prev, next, adjacent_raw, at_first_child);
        if raw_decision {
            return true;
        }
        if self.mutant == Some(GenericFmtMutantKind::DropMaximalMunchGuard) {
            return false;
        }
        self.rt
            .tokens_merge_under_lexer(prev, next, next2, adjacent_raw)
    }

    #[inline]
    fn decide_space_raw(
        &mut self,
        prev_tid: u16,
        next_tid: u16,
        prev: &str,
        next: &str,
        adjacent_raw: bool,
        at_first_child: bool,
    ) -> bool {
        if self.just_opened_inside == Some(OpenedInside::Tight) {
            return self.mutant == Some(GenericFmtMutantKind::BreakTightPair);
        }
        if self.just_opened_inside == Some(OpenedInside::Space) {
            if self
                .active_space_inside
                .last()
                .is_some_and(|&(d, c)| d == self.node_depth && c == next)
            {
                return false;
            }
            return true;
        }
        if self
            .active_tight_inside
            .last()
            .is_some_and(|&(d, c)| d == self.node_depth && c == next)
        {
            return self.mutant == Some(GenericFmtMutantKind::BreakTightPair);
        }
        if self
            .active_space_inside
            .last()
            .is_some_and(|&(d, c)| d == self.node_depth && c == next)
        {
            return true;
        }
        if let Some(ov) = self.prev_space_after {
            return match ov {
                SpaceOverride::Space => true,
                SpaceOverride::Tight => self.mutant == Some(GenericFmtMutantKind::BreakTightPair),
            };
        }
        if !at_first_child && self.current_node_tight == TightMode::ShallowTight {
            return self.mutant == Some(GenericFmtMutantKind::BreakTightPair);
        }
        if prev == ">" && next == ">" && adjacent_raw {
            return false;
        }
        let scopes = self.current_node_scopes;
        for sid in scopes {
            if sid != NO_SCOPE
                && let Some(decision) = self.check_compiled_scope_space(
                    usize::from(sid),
                    prev_tid,
                    next_tid,
                    prev,
                    next,
                )
            {
                return decision;
            }
        }
        if let Some(decision) =
            self.check_compiled_scope_space(0, prev_tid, next_tid, prev, next)
        {
            return decision;
        }
        if let (Some(&pf), Some(&nf)) = (
            self.policy.default_term_flags.get(usize::from(prev_tid)),
            self.policy.default_term_flags.get(usize::from(next_tid)),
        ) {
            if (nf & TF_DEFAULT_NO_SPACE_BEFORE) != 0 || (pf & TF_DEFAULT_NO_SPACE_AFTER) != 0 {
                return false;
            }
            return true;
        }
        !(matches!(next, "," | ";" | ")" | "]") || matches!(prev, "(" | "["))
    }

    #[inline]
    fn compute_space_after_override(
        &mut self,
        tid: u16,
        text: &str,
        has_more_siblings: bool,
    ) -> Option<SpaceOverride> {
        let scopes = self.current_node_scopes;
        for sid in scopes {
            if sid == NO_SCOPE {
                continue;
            }
            let sc = &self.policy.scopes[usize::from(sid)];
            if let Some(&tf) = sc.term_flags.get(usize::from(tid)) {
                if (tf & TF_SPACE_AFTER) != 0 {
                    if self.collect_coverage {
                        self.record_directive(sc.key.as_deref(), "space_after", text);
                    }
                    return Some(SpaceOverride::Space);
                }
                if (tf & TF_TIGHT_AFTER) != 0 {
                    if self.collect_coverage {
                        let sk = sc.key.as_deref();
                        self.record_directive(sk, "tight_after", text);
                        self.record_directive(sk, "tight_around", text);
                    }
                    return Some(SpaceOverride::Tight);
                }
            } else {
                if sc.raw.space_after.contains(text) {
                    self.record_directive(sc.key.as_deref(), "space_after", text);
                    return Some(SpaceOverride::Space);
                }
                if sc.raw.tight_after.contains(text) {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "tight_after", text);
                    self.record_directive(sk, "tight_around", text);
                    return Some(SpaceOverride::Tight);
                }
            }
        }
        if has_more_siblings && self.current_node_tight == TightMode::ShallowTight {
            return Some(SpaceOverride::Tight);
        }
        None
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

    fn try_emit_fmt_off_child(&mut self, el: ArenaChild) -> bool {
        let has_comments = if let Some(tid) = el.as_token() {
            self.arena.token(tid).has_comments()
        } else if let Some(nid) = el.as_node() {
            self.arena.node(nid).has_comments()
        } else {
            false
        };
        let was_off = self.fmt_toggle == GenericFmtToggle::VerbatimOff;
        if !was_off && !has_comments {
            return false;
        }
        let first_tok = if let Some(tid) = el.as_token() {
            Some(tid)
        } else if let Some(nid) = el.as_node() {
            self.arena.first_token(nid)
        } else {
            None
        };
        let leading_toggle =
            first_tok.and_then(|t| arena_token_leading_fmt_toggle(self.arena, t));
        if leading_toggle == Some(false) {
            self.fmt_toggle = GenericFmtToggle::Active;
        }
        if self.fmt_toggle == GenericFmtToggle::Active && leading_toggle != Some(true) {
            return false;
        }
        // If a `kayo-fmt: on` toggle appears inside a compound node, descend token-by-token so
        // everything after the `on` toggle is formatted normally instead of swallowed verbatim.
        if el.as_node().is_some() && child_contains_fmt_on_toggle(self.arena, el) {
            return false;
        }
        let raw = if let Some(tid) = el.as_token() {
            self.arena.token_full_text(tid)
        } else if let Some(nid) = el.as_node() {
            self.arena.node_full_text(nid)
        } else {
            ""
        };
        let slice = if !was_off && self.buf.ends_with_byte(b'\n') {
            raw.strip_prefix("\r\n")
                .or_else(|| raw.strip_prefix('\n'))
                .unwrap_or(raw)
        } else {
            raw
        };
        self.buf.push_verbatim(slice);
        self.prev_text = None;
        self.prev_tid = u16::MAX;
        self.fmt_toggle = if update_fmt_off_from_arena_child(self.arena, el, true) {
            GenericFmtToggle::VerbatimOff
        } else {
            GenericFmtToggle::Active
        };
        true
    }

    pub(super) fn fmt_node(&mut self, node: NodeId, list_mode: DelimListMode) {
        if VERIFY && self.buf.verify_failed {
            return;
        }
        let saved_depth = self.node_depth;
        self.node_depth += 1;
        let my_depth = self.node_depth;
        self.fmt_node_inner(node, list_mode);
        while self
            .active_tight_inside
            .last()
            .is_some_and(|&(d, _)| d >= my_depth)
        {
            self.active_tight_inside.pop();
        }
        while self
            .active_space_inside
            .last()
            .is_some_and(|&(d, _)| d >= my_depth)
        {
            self.active_space_inside.pop();
        }
        self.node_depth = saved_depth;
    }

    fn fmt_node_inner(&mut self, node: NodeId, list_mode: DelimListMode) {
        let n = *self.arena.node(node);
        // E13: Preserve resilient CPCT+ error subtrees verbatim, guarding token-merge boundaries!
        if n.kind == GRAMMAR_ERROR_KIND {
            if let Some(prev) = self.prev_text
                && let Some(first_err_tok) = self.arena.first_token(node)
                && self.arena.token(first_err_tok).lead_len == 0
            {
                let next_text = self.arena.token_text(first_err_tok);
                let next2 = self.next_non_trivia_text_after(first_err_tok);
                if self
                    .rt
                    .tokens_merge_under_lexer(prev, next_text, next2, false)
                {
                    self.buf.push_byte(b' ');
                }
            }
            let raw = self.arena.node_full_text(node);
            self.buf.push_verbatim(raw);
            if raw.ends_with('\n') || raw.ends_with('\r') {
                self.prev_text = None;
                self.prev_tid = u16::MAX;
                self.prev_had_trailing_trivia = false;
            } else if let Some(last_tok) = self.arena.last_token(node) {
                let lt = self.arena.token(last_tok);
                if lt.trail_len > 0 {
                    self.prev_text = None;
                    self.prev_tid = u16::MAX;
                    self.prev_had_trailing_trivia = true;
                } else {
                    self.prev_text = Some(self.arena.token_text(last_tok));
                    self.prev_tid = lt.term_id;
                    self.prev_had_trailing_trivia = false;
                }
            } else {
                self.prev_text = None;
                self.prev_tid = u16::MAX;
                self.prev_had_trailing_trivia = false;
            }
            self.prev_space_after = None;
            return;
        }

        let pinfo = self.policy.prod_info_for(n.kind);
        if let Some((prod_idx, pf)) = pinfo {
            if self.collect_coverage
                && let Some(m) = self.cst.prod_meta.get(prod_idx)
            {
                self.coverage.prods_hit.insert(m.label.clone());
            }
            if self.try_fmt_verbatim_or_steerable(node, prod_idx, pf, list_mode) {
                return;
            }
            if (pf.flags & PF_CHAIN) != 0 && self.try_fmt_chain(node, prod_idx) {
                return;
            }
        }

        let saved_scopes = self.current_node_scopes;
        let saved_tight = self.current_node_tight;
        let saved_inline_single = self.in_inline_single_line;
        let (is_block_node, is_inline_node, is_line_nt) = self.enter_node_policy(pinfo);

        let brace_info = if pinfo.is_none_or(|(_, pf)| (pf.flags & PF_HAS_BRACE) != 0) {
            analyze_brace_layout(self.arena, node, is_block_node, is_inline_node, self)
        } else {
            BraceLayout::EMPTY
        };
        if is_inline_node && !brace_info.format_as_block {
            self.in_inline_single_line = true;
        } else if brace_info.format_as_block {
            self.in_inline_single_line = false;
        }

        if !brace_info.format_as_block
            && pinfo.is_none_or(|(_, pf)| (pf.flags & PF_HAS_DELIM_PAIR) != 0)
            && self.try_fmt_delimited_steerable_container(node)
        {
            self.current_node_scopes = saved_scopes;
            self.current_node_tight = saved_tight;
            self.in_inline_single_line = saved_inline_single;
            return;
        }

        self.fmt_node_children(node, n.kind, pinfo, &brace_info, is_line_nt);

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
                self.ensure_newline();
            }
        }

        self.current_node_scopes = saved_scopes;
        self.current_node_tight = saved_tight;
        self.in_inline_single_line = saved_inline_single;
    }

    /// Formats `chain <Ctor, ...>` author-steered flat-indented infix chains (`|>`, `&&`, `||`, `==>`).
    fn try_fmt_chain(&mut self, node: NodeId, prod_idx: usize) -> bool {
        let children = self.arena.node_children(node);
        if children.len() != 3 {
            return false;
        }
        // Fast reject: if the whole subtree has zero newlines, there can be no chain line break!
        if !self.arena.node(node).has_any_newline() {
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
            self.fmt_node(nid, DelimListMode::Steerable);
        } else if let Some(tid) = head_el.as_token() {
            self.emit_token(tid);
        }
        for ((op_tok, rhs_el), (break_before, break_after)) in links.into_iter().zip(step_breaks) {
            if break_before {
                self.buf.indent += 1;
                self.ensure_newline();
                self.emit_token(op_tok);
                self.buf.indent = self.buf.indent.saturating_sub(1);
            } else {
                self.emit_token(op_tok);
                if break_after {
                    self.ensure_newline();
                }
            }
            if let Some(nid) = rhs_el.as_node() {
                self.fmt_node(nid, DelimListMode::Steerable);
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
                && self
                    .policy
                    .prod_info_for(self.arena.node(rhs_node).kind)
                    .is_some_and(|(_, pf)| (pf.flags & PF_CHAIN) != 0)
            {
                let mut rhs_head = None;
                let mut rhs_links = Vec::new();
                self.flatten_chain(rhs_node, &mut rhs_head, &mut rhs_links);
                if let Some(rh_el) = rhs_head {
                    links.push((op_tok, rh_el));
                    links.extend(rhs_links);
                    return;
                }
            }
            links.push((op_tok, rhs));
        }
    }

    #[inline]
    fn try_fmt_verbatim_or_steerable(
        &mut self,
        node: NodeId,
        prod_idx: usize,
        pf: &'a ProdFormatInfo,
        list_mode: DelimListMode,
    ) -> bool {
        if (pf.flags & PF_VERBATIM) != 0 {
            if self.collect_coverage
                && let Some(key) = pf.verbatim_cov_key.as_deref()
            {
                self.record_directive(None, "verbatim", key);
            }
            self.emit_verbatim_node(node);
            return true;
        }
        if let Some((sk, no_trailing_sep)) = self.lookup_steerable_prod(prod_idx, pf) {
            if self.collect_coverage
                && let Some(m) = self.cst.prod_meta.get(prod_idx)
            {
                self.record_directive(sk, "steerable", &m.nonterm);
            }
            let sep: &'a str = pf.sep_str.as_deref().unwrap_or(",");
            if self.try_fmt_steerable_list(node, sep, no_trailing_sep, list_mode) {
                return true;
            }
        } else if (pf.flags & PF_EBNF_SEP) != 0 {
            let sep: &'a str = pf.sep_str.as_deref().unwrap_or(",");
            if self.try_fmt_steerable_list(node, sep, true, list_mode) {
                return true;
            }
        }
        false
    }

    #[inline]
    fn enter_node_policy(&mut self, pinfo: Option<(usize, &'a ProdFormatInfo)>) -> (bool, bool, bool) {
        let Some((prod_idx, pf)) = pinfo else {
            self.current_node_scopes = [NO_SCOPE, NO_SCOPE];
            self.current_node_tight = TightMode::Normal;
            return (false, false, false);
        };
        let flags = pf.flags;
        let is_tight = (flags & PF_TIGHT) != 0;
        let is_block = (flags & PF_BLOCK) != 0;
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
        self.current_node_tight = if is_tight {
            TightMode::ShallowTight
        } else {
            TightMode::Normal
        };
        (is_block, is_inline, is_line_nt)
    }

    #[inline]
    fn is_list_child(&self, el: ArenaChild) -> bool {
        el.as_node().is_some_and(|cid| {
            self.policy
                .prod_info_for(self.arena.node(cid).kind)
                .is_some_and(|(pi, pf)| {
                    (pf.flags & (PF_STEERABLE | PF_EBNF_SEP | PF_LINE_NT | PF_RECURSIVE_LIST)) != 0
                        || self.lookup_steerable_prod(pi, pf).is_some()
                })
        })
    }

    fn fmt_node_children(
        &mut self,
        node: NodeId,
        node_kind: SyntaxKind,
        pinfo: Option<(usize, &'a ProdFormatInfo)>,
        brace_info: &BraceLayout,
        is_line_nt: bool,
    ) {
        let n = *self.arena.node(node);
        let child_start = n.child_start as usize;
        let child_len = n.child_len as usize;
        let mut prev_was_nonempty_blank_list = false;
        let mut inside_block_braces = false;
        let mut idx = 0usize;

        while idx < child_len {
            let el = self.arena.children[child_start + idx];
            if (inside_block_braces || is_line_nt)
                && brace_info.block_close(idx).is_none()
                && !self.is_list_child(el)
                && self.try_emit_fmt_off_child(el)
            {
                idx += 1;
                continue;
            }

            // E5b: Handle `(...)` / `[...]` steerable parameter/arg lists inside productions that
            // ALSO own a `{ ... }` block (e.g. `KFnDecl::Fn`, `KTopItem::Query`).
            if let Some(tid) = el.as_token()
                && matches!(self.arena.token_text(tid), "(" | "[")
                && let Some(close_idx) = self.try_fmt_inline_delim_span(node, idx)
            {
                idx = close_idx + 1;
                continue;
            }

            if self.try_fmt_child_binding(node_kind, idx, el, &mut prev_was_nonempty_blank_list) {
                idx += 1;
                continue;
            }

            let child_list_mode = if inside_block_braces {
                DelimListMode::ForceMultilineBlock
            } else {
                DelimListMode::Steerable
            };

            if let Some(child) = el.as_node() {
                // E8: Preserve single author blank line inside `block` / `line` bodies.
                if (inside_block_braces || is_line_nt)
                    && self
                        .arena
                        .first_token(child)
                        .is_some_and(|t| self.arena.token(t).has_leading_blank_line())
                    && !self.buf.ends_with_str("{\n")
                    && self.buf.at_line_start()
                {
                    self.ensure_blank_line();
                }
                self.fmt_node(child, child_list_mode);
                // E2: Suppress newline before a terminator token (`;`, `,`).
                let next_is_terminator = idx + 1 < child_len
                    && self.arena.children[child_start + idx + 1]
                        .as_token()
                        .is_some_and(|t| matches!(self.arena.token_text(t), ";" | ","));
                if is_line_nt
                    && !self.in_inline_single_line
                    && child_len == 2
                    && !next_is_terminator
                    && idx + 1 < child_len
                    && self
                        .cst
                        .prod_info(self.arena.node(child).kind)
                        .map(|cm| cm.nonterm.as_str())
                        != pinfo
                            .and_then(|(pi, _)| self.cst.prod_meta.get(pi))
                            .map(|m| m.nonterm.as_str())
                {
                    self.ensure_newline();
                }
            } else if let Some(tok) = el.as_token() {
                if let Some((_, _, is_empty)) = brace_info.block_open(idx) {
                    let collapse_empty =
                        is_empty && self.mutant != Some(GenericFmtMutantKind::DropEmptyBraceCollapse);
                    self.emit_token(tok);
                    if !collapse_empty {
                        self.ensure_newline();
                        self.buf.indent += 1;
                        inside_block_braces = true;
                    }
                } else if let Some((_, _, is_empty)) = brace_info.block_close(idx) {
                    let collapse_empty =
                        is_empty && self.mutant != Some(GenericFmtMutantKind::DropEmptyBraceCollapse);
                    inside_block_braces = false;
                    if collapse_empty {
                        self.prev_text = None;
                        self.prev_tid = u16::MAX;
                        self.emit_token(tok);
                    } else {
                        self.emit_block_close_token(tok);
                    }
                } else {
                    let has_more = idx + 1 < child_len;
                    self.emit_token_in_node(tok, idx == 0, has_more);
                    if (inside_block_braces || (is_line_nt && !self.in_inline_single_line))
                        && self.arena.token_text(tok) == ";"
                    {
                        self.ensure_newline();
                    }
                }
            }
            idx += 1;
        }
    }

    /// Shared core for emitting a multiline delimited steerable span `open ... close`
    /// (used by both [`try_fmt_inline_delim_span`] and [`try_fmt_delimited_steerable_container`]).
    fn try_emit_multiline_delim_span(
        &mut self,
        node: NodeId,
        open_idx: usize,
        close_idx: usize,
        open_tok: TokenId,
        close_tok: TokenId,
        emit_surrounding: bool,
    ) -> bool {
        if close_idx <= open_idx + 1 {
            return false;
        }
        let children = self.arena.node_children(node);
        let inner = &children[open_idx + 1..close_idx];
        let Some((sep_str, no_trailing_sep)) = self.find_inner_steerable_policy(inner) else {
            return false;
        };
        // O(1) fast-reject for single-line delimited spans with no trailing sep / newline / comment!
        let nd = self.arena.node(node);
        if !nd.has_any_newline() && !nd.has_line_comment() {
            let prev_before_close = close_tok
                .0
                .checked_sub(1)
                .map(|i| self.arena.token_text(TokenId(i)));
            if prev_before_close != Some(sep_str) {
                return false;
            }
        }

        let mut items: Vec<ArenaChild> = Vec::new();
        let mut seps: Vec<TokenId> = Vec::new();
        for &el in inner {
            if self.collect_coverage {
                self.record_list_wrapper_prods(el);
            }
            collect_inner_steerable_elements(self.arena, self.policy, el, sep_str, &mut items, &mut seps);
        }
        if items.is_empty() {
            return false;
        }
        let (has_newline, has_line_comment) =
            shallow_steerable_trivia(self.arena, Some(open_tok), Some(close_tok), &items, &seps);
        let has_trailing_sep = seps.len() >= items.len();
        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        if collapse || !(has_trailing_sep || has_newline || has_line_comment) {
            return false;
        }

        let child_start = self.arena.node(node).child_start as usize;
        let child_len = self.arena.node(node).child_len as usize;
        if emit_surrounding {
            for i in 0..open_idx {
                let el = self.arena.children[child_start + i];
                if let Some(n) = el.as_node() {
                    self.fmt_node(n, DelimListMode::Steerable);
                } else if let Some(t) = el.as_token() {
                    self.emit_token(t);
                }
            }
        }
        self.emit_token_plain(open_tok);
        self.ensure_newline();
        self.buf.indent += 1;
        self.emit_steerable_multiline_items(&items, &seps, sep_str, no_trailing_sep);
        self.emit_block_close_token(close_tok);
        if emit_surrounding {
            for i in (close_idx + 1)..child_len {
                let el = self.arena.children[child_start + i];
                if let Some(n) = el.as_node() {
                    self.fmt_node(n, DelimListMode::Steerable);
                } else if let Some(t) = el.as_token() {
                    self.emit_token(t);
                }
            }
        }
        true
    }

    /// Formats a `(...)` or `[...]` slice inside `node` starting at `open_idx` when it encloses
    /// a multi-line steerable list, bumping indentation cleanly even inside block-owning
    /// productions like `KFnDecl::Fn`.
    fn try_fmt_inline_delim_span(&mut self, node: NodeId, open_idx: usize) -> Option<usize> {
        let children = self.arena.node_children(node);
        let open_tok = children[open_idx].as_token()?;
        let expected_close = match self.arena.token_text(open_tok) {
            "(" => ")",
            "[" => "]",
            _ => return None,
        };
        let close_idx = children
            .iter()
            .enumerate()
            .skip(open_idx + 1)
            .find_map(|(i, &el)| {
                el.as_token()
                    .filter(|&t| self.arena.token_text(t) == expected_close)
                    .map(|_| i)
            })?;
        let close_tok = children[close_idx].as_token()?;
        self.try_emit_multiline_delim_span(node, open_idx, close_idx, open_tok, close_tok, false)
            .then_some(close_idx)
    }

    fn find_inner_steerable_policy(&mut self, inner: &[ArenaChild]) -> Option<(&'a str, bool)> {
        for &el in inner {
            if let Some(nid) = el.as_node()
                && let Some((prod_idx, pf)) = self.policy.prod_info_for(self.arena.node(nid).kind)
            {
                if let Some((sk, nt_flag)) = self.lookup_steerable_prod(prod_idx, pf) {
                    if self.collect_coverage
                        && let Some(m) = self.cst.prod_meta.get(prod_idx)
                    {
                        self.record_directive(sk, "steerable", &m.nonterm);
                    }
                    let sep = pf.sep_str.as_deref().unwrap_or(",");
                    return Some((sep, nt_flag));
                }
                if (pf.flags & PF_EBNF_SEP) != 0 {
                    let sep = pf.sep_str.as_deref().unwrap_or(",");
                    return Some((sep, true));
                }
            }
        }
        None
    }

    #[inline]
    fn try_fmt_child_binding(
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
                    self.ensure_blank_line();
                }
                let emitted = self.fmt_vertical_list(child_node, true);
                if emitted > 0 {
                    *prev_was_nonempty_blank_list = true;
                }
                true
            }
            ChildBindingAction::Line => {
                self.record_directive(None, "line", bk);
                self.fmt_vertical_list(child_node, false);
                true
            }
            ChildBindingAction::Indent => {
                self.record_directive(None, "indent", bk);
                self.ensure_newline();
                self.buf.indent += 1;
                self.fmt_node(child_node, DelimListMode::Steerable);
                self.buf.indent = self.buf.indent.saturating_sub(1);
                self.ensure_newline();
                true
            }
            ChildBindingAction::None => false,
        }
    }

    /// E5: Handles delimited containers `open ... close` (`(...)`, `[...]`, inline `{...}`) that
    /// directly own a steerable list child (or head+tail tuple `open a "," rest close`).
    fn try_fmt_delimited_steerable_container(&mut self, node: NodeId) -> bool {
        let Some((open_idx, close_idx, open_tok, close_tok)) = find_delim_pair(self.arena, node)
        else {
            return false;
        };
        self.try_emit_multiline_delim_span(node, open_idx, close_idx, open_tok, close_tok, true)
    }

    fn emit_block_close_token(&mut self, close_tok: TokenId) {
        if self.fmt_toggle == GenericFmtToggle::VerbatimOff
            && arena_token_leading_fmt_toggle(self.arena, close_tok) != Some(false)
        {
            self.buf.indent = self.buf.indent.saturating_sub(1);
            let _ = self.try_emit_token_verbatim(close_tok);
            return;
        }
        if arena_token_leading_fmt_toggle(self.arena, close_tok) == Some(false) {
            self.fmt_toggle = GenericFmtToggle::Active;
        }
        self.buf
            .emit_dangling_leading_comments_arena(self.arena, close_tok, self.effective_indent());
        self.buf.indent = self.buf.indent.saturating_sub(1);
        self.ensure_newline();
        self.emit_token_skip_leading_comments(close_tok);
    }

    fn emit_steerable_multiline_items(
        &mut self,
        items: &[ArenaChild],
        seps: &[TokenId],
        sep: &str,
        no_trailing_sep: bool,
    ) {
        let synthesize_trailing = !no_trailing_sep
            && self.mutant != Some(GenericFmtMutantKind::DropSteerableTrailingSep);
        let len = items.len();
        for (idx, &item) in items.iter().enumerate() {
            if self.try_emit_fmt_off_child(item) {
                if self.mutant != Some(GenericFmtMutantKind::DropFmtOffInSteerable)
                    && let Some(&sep_tok) = seps.get(idx)
                    && !self.try_emit_token_verbatim(sep_tok)
                {
                    self.emit_token(sep_tok);
                }
                self.ensure_newline();
                continue;
            }
            if arena_child_first_token(self.arena, item)
                .is_some_and(|t| self.arena.token(t).has_leading_blank_line())
                && self.buf.at_line_start()
                && !self.buf.ends_with_str("{\n")
            {
                self.ensure_blank_line();
            }
            if let Some(n) = item.as_node() {
                self.fmt_node(n, DelimListMode::Steerable);
            } else if let Some(t) = item.as_token() {
                self.emit_token(t);
            }
            let is_last = idx + 1 == len;
            if !is_last || synthesize_trailing {
                if let Some(&sep_tok) = seps.get(idx) {
                    self.emit_token(sep_tok);
                } else if self.mutant == Some(GenericFmtMutantKind::DropTrailingSepBeforeComment) {
                    self.buf.push_str(sep);
                } else {
                    self.buf.insert_sep_at_last_token(sep);
                }
            } else if let Some(&sep_tok) = seps.get(idx) {
                self.emit_token(sep_tok);
            }
            self.ensure_newline();
        }
    }

    fn emit_verbatim_node(&mut self, node: NodeId) {
        if self.fmt_toggle == GenericFmtToggle::VerbatimOff
            && self.try_emit_fmt_off_child(ArenaChild::node(node))
        {
            return;
        }
        let Some(first) = self.arena.first_token(node) else {
            return;
        };
        let last = self.arena.last_token(node).unwrap_or(first);

        let res = self.buf.emit_leading_comments_arena(
            self.arena,
            first,
            !self.buf.at_line_start(),
            self.effective_indent(),
        );
        if res.emitted_own_line {
            self.prev_text = None;
            self.prev_tid = u16::MAX;
        }
        let first_text = self.arena.token_text(first);
        let first_tid = self.arena.token(first).term_id;
        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        } else if let Some(prev) = self.prev_text
            && self.decide_space(
                self.prev_tid,
                first_tid,
                prev,
                first_text,
                self.next_non_trivia_text_after(first),
                false,
                true,
            )
        {
            self.buf.push_byte(b' ');
        }

        let (ts, te) = self.arena.node_trimmed_range(node);
        self.buf.push_token_text(&self.src[ts..te]);

        let last_text = self.arena.token_text(last);
        let last_tid = self.arena.token(last).term_id;
        self.finish_trailing_comments(last, last_tid, last_text, None);
    }

    fn fmt_vertical_list(&mut self, node: NodeId, blank_lines: bool) -> usize {
        let mut items: Vec<NodeId> = Vec::new();
        if self.collect_coverage {
            self.record_list_wrapper_prods(ArenaChild::node(node));
        }
        collect_repeated_items(self.arena, self.policy, node, &mut items);
        let count = items.len();
        if count > 0 && !self.buf.at_line_start() {
            self.ensure_newline();
        }
        let mut prev_group_info: Option<&'a ProdFormatInfo> = None;
        for (idx, item) in items.into_iter().enumerate() {
            let item_has_comments = self.arena.node(item).has_comments();
            let leading_toggle = if item_has_comments || self.fmt_toggle == GenericFmtToggle::VerbatimOff {
                self.arena
                    .first_token(item)
                    .and_then(|t| arena_token_leading_fmt_toggle(self.arena, t))
            } else {
                None
            };
            if leading_toggle == Some(false) {
                self.fmt_toggle = GenericFmtToggle::Active;
            }
            if self.fmt_toggle == GenericFmtToggle::VerbatimOff || leading_toggle == Some(true) {
                let was_off = self.fmt_toggle == GenericFmtToggle::VerbatimOff;
                if !child_contains_fmt_on_toggle(self.arena, ArenaChild::node(item)) {
                    if idx > 0 && !was_off && blank_lines {
                        self.ensure_blank_line();
                    }
                    let raw = self.arena.node_full_text(item);
                    let emitted = if !was_off && self.buf.ends_with_str("\n\n") {
                        raw.trim_start_matches(['\n', '\r'])
                    } else {
                        raw
                    };
                    self.buf.push_verbatim(emitted);
                    self.fmt_toggle =
                        if update_fmt_off_from_arena_child(self.arena, ArenaChild::node(item), true)
                        {
                            GenericFmtToggle::VerbatimOff
                        } else {
                            GenericFmtToggle::Active
                        };
                    self.ensure_newline();
                    prev_group_info = None;
                    continue;
                }
                // Mid-declaration `kayo-fmt: on` exists inside `item`: emit inter-decl spacing
                // only if we were Active before `item`, then descend token-by-token via `fmt_node`!
                if idx > 0 && !was_off && blank_lines {
                    self.ensure_blank_line();
                }
                self.fmt_node(item, DelimListMode::Steerable);
                self.ensure_newline();
                prev_group_info = None;
                continue;
            }

            let cur_info = self.item_group_info(item);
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
                    self.ensure_newline();
                } else if blank_lines || author_blank {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
            }
            self.fmt_node(item, DelimListMode::Steerable);
            self.ensure_newline();
            prev_group_info = cur_info;
        }
        count
    }

    /// E11: Resolves the group family info for `group` matching, unwrapping left-factored wrapper
    /// productions (e.g. `KGrammarItemDecl::IdentRule` -> `KGrammarIdentTail::*`).
    #[inline]
    fn item_group_info(&self, item: NodeId) -> Option<&'a ProdFormatInfo> {
        let outer = self
            .policy
            .prod_info_for(self.arena.node(item).kind)
            .map(|(_, pf)| pf);
        if let Some(pf) = outer
            && pf.group_key.is_some()
        {
            return Some(pf);
        }
        for &el in self.arena.node_children(item) {
            if let Some(nid) = el.as_node()
                && let Some((_, pf)) = self.policy.prod_info_for(self.arena.node(nid).kind)
                && pf.group_key.is_some()
            {
                return Some(pf);
            }
        }
        outer
    }

    fn try_fmt_steerable_list(
        &mut self,
        node: NodeId,
        sep: &'a str,
        no_trailing_sep: bool,
        list_mode: DelimListMode,
    ) -> bool {
        // O(1) fast-path for short single-line steerable lists: format children directly in-place
        // without allocating `items`/`seps` `Vec`s (`full_len + token_gaps <= max` is an exact
        // sound upper bound because single-line formatting adds at most 1 space per token gap).
        let nd = self.arena.node(node);
        if list_mode != DelimListMode::ForceMultilineBlock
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
        let mut items: Vec<ArenaChild> = Vec::new();
        let mut seps: Vec<TokenId> = Vec::new();
        if self.collect_coverage {
            self.record_list_wrapper_prods(ArenaChild::node(node));
        }
        collect_separated_items_fast(self.arena, self.policy, node, sep, &mut items, &mut seps);
        if items.is_empty() {
            return false;
        }
        let has_trailing_sep = seps.len() >= items.len();
        let (has_newline, has_line_comment) =
            shallow_steerable_trivia(self.arena, None, None, &items, &seps);

        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        let force_block = list_mode == DelimListMode::ForceMultilineBlock;
        let is_multiline =
            !collapse && (force_block || has_trailing_sep || has_newline || has_line_comment);

        if is_multiline {
            if !self.buf.at_line_start() {
                self.ensure_newline();
            }
            self.emit_steerable_multiline_items(&items, &seps, sep, no_trailing_sep);
        } else {
            let start_out = self.buf.len();
            let len = items.len();
            let second_item_off = items
                .get(1)
                .and_then(|&el| arena_child_first_token(self.arena, el))
                .map(|t| self.arena.token_full_range(t).0);
            for (idx, item) in items.into_iter().enumerate() {
                if let Some(n) = item.as_node() {
                    self.fmt_node(n, DelimListMode::Steerable);
                } else if let Some(t) = item.as_token() {
                    self.emit_token(t);
                }
                if idx + 1 < len {
                    if let Some(&sep_tok) = seps.get(idx) {
                        self.emit_token(sep_tok);
                    } else {
                        self.buf.push_token_text(sep);
                        self.prev_text = Some(sep);
                        self.prev_tid = u16::MAX;
                    }
                }
            }
            if len >= SMASHED_LIST_MIN_ITEMS {
                let rendered_slice = self.buf.rendered_since(start_out);
                if !rendered_slice.contains('\n') {
                    let rendered_width = rendered_slice.chars().count();
                    if rendered_width > SMASHED_LINE_MAX_CHARS {
                        let (ts, te) = self.arena.node_trimmed_range(node);
                        let inside_fmt_off = self
                            .off_ranges
                            .iter()
                            .any(|&(os, oe)| ts >= os && te <= oe);
                        if !inside_fmt_off && !has_giant_token(self.arena, node) {
                            let (line, col) = offset_to_line_col(self.src, ts);
                            let fix = second_item_off.map(|pos| LintTextEdit {
                                start: pos,
                                end: pos,
                                replacement: "\n".to_owned(),
                            });
                            let kind_name = self.cst.kind_name(self.arena.node(node).kind);
                            self.lints.push(SmashedLineLint {
                                start: ts,
                                end: te,
                                line,
                                col,
                                kind: kind_name.clone(),
                                item_count: len,
                                width: rendered_width,
                                message: format!(
                                    "{len}-item {kind_name} crammed onto one {rendered_width}-char line; add a newline or trailing `{sep}` to expand",
                                ),
                                fix,
                            });
                        }
                    }
                }
            }
        }
        true
    }

    #[inline]
    fn finish_trailing_comments(
        &mut self,
        tok: TokenId,
        tid: u16,
        text: &'a str,
        space_after_ov: Option<SpaceOverride>,
    ) {
        let t = self.arena.token(tok);
        let drop = self.mutant == Some(GenericFmtMutantKind::DropTrailingComment);
        let tres = self.buf.emit_trailing_comments_arena(self.arena, tok, drop);
        if t.has_trailing_comment()
            && let Some(toggle) = arena_token_trailing_fmt_toggle(self.arena, tok)
        {
            self.fmt_toggle = if toggle {
                GenericFmtToggle::VerbatimOff
            } else {
                GenericFmtToggle::Active
            };
        }
        if tres.emitted_line_comment {
            self.prev_text = None;
            self.prev_tid = u16::MAX;
            self.prev_space_after = None;
        } else {
            self.prev_text = Some(text);
            self.prev_tid = tid;
            self.prev_had_trailing_trivia = t.trail_len > 0;
            self.prev_space_after = space_after_ov;
        }
    }

    fn emit_token_skip_leading_comments(&mut self, tok: TokenId) {
        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        }
        let text = self.arena.token_text(tok);
        let tid = self.arena.token(tok).term_id;
        self.buf.push_token_text(text);
        self.finish_trailing_comments(tok, tid, text, None);
    }

    fn try_emit_token_verbatim(&mut self, tok: TokenId) -> bool {
        let t = self.arena.token(tok);
        let was_off = self.fmt_toggle == GenericFmtToggle::VerbatimOff;
        if t.has_leading_comment()
            && let Some(toggle) = arena_token_leading_fmt_toggle(self.arena, tok)
        {
            self.fmt_toggle = if toggle {
                GenericFmtToggle::VerbatimOff
            } else {
                GenericFmtToggle::Active
            };
        }
        if self.fmt_toggle != GenericFmtToggle::VerbatimOff {
            return false;
        }
        let raw = self.arena.token_full_text(tok);
        let slice = if !was_off && self.buf.ends_with_byte(b'\n') {
            raw.strip_prefix("\r\n")
                .or_else(|| raw.strip_prefix('\n'))
                .unwrap_or(raw)
        } else {
            raw
        };
        self.buf.push_verbatim(slice);
        self.prev_text = None;
        self.prev_tid = u16::MAX;
        self.prev_space_after = None;
        if t.has_trailing_comment()
            && let Some(toggle) = arena_token_trailing_fmt_toggle(self.arena, tok)
        {
            self.fmt_toggle = if toggle {
                GenericFmtToggle::VerbatimOff
            } else {
                GenericFmtToggle::Active
            };
        }
        true
    }

    #[inline]
    fn emit_token_plain(&mut self, tok: TokenId) {
        self.emit_token_impl(tok, false, false, false);
    }

    #[inline]
    fn emit_token(&mut self, tok: TokenId) {
        self.emit_token_impl(tok, false, false, true);
    }

    #[inline]
    fn emit_token_in_node(&mut self, tok: TokenId, at_first_child: bool, has_more_siblings: bool) {
        self.emit_token_impl(tok, at_first_child, has_more_siblings, true);
    }

    fn emit_token_impl(
        &mut self,
        tok: TokenId,
        at_first_child: bool,
        has_more_siblings: bool,
        track_inside: bool,
    ) {
        if self.try_emit_token_verbatim(tok) {
            return;
        }
        let t = *self.arena.token(tok);
        if t.kind == GRAMMAR_EOF_KIND {
            self.buf
                .emit_eof_comments_arena(self.arena, tok, self.effective_indent());
            self.prev_text = None;
            self.prev_tid = u16::MAX;
            self.prev_space_after = None;
            return;
        }

        let res = self.buf.emit_leading_comments_arena(
            self.arena,
            tok,
            !self.buf.at_line_start(),
            self.effective_indent(),
        );
        if res.emitted_own_line {
            self.prev_text = None;
            self.prev_tid = u16::MAX;
            self.prev_space_after = None;
        }

        let text = self.arena.token_text(tok);
        let adjacent_raw = !self.prev_had_trailing_trivia && t.lead_len == 0;

        let (closing_tight, closing_space) = if track_inside {
            (
                self.active_tight_inside
                    .last()
                    .is_some_and(|&(d, c)| d == self.node_depth && c == text),
                self.active_space_inside
                    .last()
                    .is_some_and(|&(d, c)| d == self.node_depth && c == text),
            )
        } else {
            (false, false)
        };

        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        } else if let Some(prev) = self.prev_text {
            if self.collect_coverage {
                self.coverage
                    .token_pairs_hit
                    .insert((prev.to_owned(), text.to_owned()));
            }
            let next2 = self.next_non_trivia_text_after(tok);
            if self.decide_space(
                self.prev_tid,
                t.term_id,
                prev,
                text,
                next2,
                adjacent_raw,
                at_first_child,
            ) {
                self.buf.push_byte(b' ');
            }
        }

        let space_after_ov = if track_inside {
            self.just_opened_inside = None;
            if closing_tight {
                self.active_tight_inside.pop();
            } else if closing_space {
                self.active_space_inside.pop();
            } else if let Some((sk, close)) =
                self.match_inside_opener(t.term_id, text, TF_TIGHT_INSIDE_OPEN, true)
            {
                self.record_pair_directive(sk, "tight_inside", text, close);
                self.active_tight_inside.push((self.node_depth, close));
                self.just_opened_inside = Some(OpenedInside::Tight);
            } else if let Some((sk, close)) =
                self.match_inside_opener(t.term_id, text, TF_SPACE_INSIDE_OPEN, false)
            {
                self.record_pair_directive(sk, "space_inside", text, close);
                self.active_space_inside.push((self.node_depth, close));
                self.just_opened_inside = Some(OpenedInside::Space);
            }
            self.compute_space_after_override(t.term_id, text, has_more_siblings)
        } else {
            None
        };

        self.buf.push_token_text(text);
        self.finish_trailing_comments(tok, t.term_id, text, space_after_ov);
    }
}

struct BraceLayout {
    format_as_block: bool,
    /// Inline fixed-size array of up to 4 `(open_idx, close_idx, is_empty)` pairs (zero heap
    /// allocation on every node!).
    count: usize,
    pairs: [(usize, usize, bool); 4],
}

impl BraceLayout {
    const EMPTY: Self = Self {
        format_as_block: false,
        count: 0,
        pairs: [(0, 0, false); 4],
    };

    #[inline]
    fn push(&mut self, pair: (usize, usize, bool)) {
        if self.count < self.pairs.len() {
            self.pairs[self.count] = pair;
            self.count += 1;
            self.format_as_block = true;
        }
    }

    #[inline]
    fn block_open(&self, idx: usize) -> Option<(usize, usize, bool)> {
        self.pairs
            .iter()
            .take(self.count)
            .copied()
            .find(|&(o, _, _)| o == idx)
    }

    #[inline]
    fn block_close(&self, idx: usize) -> Option<(usize, usize, bool)> {
        self.pairs
            .iter()
            .take(self.count)
            .copied()
            .find(|&(_, c, _)| c == idx)
    }
}

fn analyze_brace_layout<const VERIFY: bool>(
    arena: &SyntaxArena,
    node: NodeId,
    is_block_node: bool,
    is_inline_node: bool,
    f: &GenericCstFormatter<'_, VERIFY>,
) -> BraceLayout {
    let children = arena.node_children(node);
    let mut raw_pairs = [(0usize, 0usize); 4];
    let mut raw_count = 0usize;
    let mut cur_open: Option<usize> = None;
    for (idx, &el) in children.iter().enumerate() {
        if let Some(tid) = el.as_token() {
            let txt = arena.token_text(tid);
            if txt == "{" && cur_open.is_none() {
                cur_open = Some(idx);
            } else if txt == "}"
                && let Some(oi) = cur_open.take()
                && raw_count < raw_pairs.len()
            {
                raw_pairs[raw_count] = (oi, idx);
                raw_count += 1;
            }
        }
    }
    if raw_count == 0 {
        return BraceLayout::EMPTY;
    }

    let last_pair_idx = raw_count - 1;
    let mut layout = BraceLayout::EMPTY;
    for (p_idx, &(oi, ci)) in raw_pairs[..raw_count].iter().enumerate() {
        let is_last = p_idx == last_pair_idx;
        let followed_by_brace_child = raw_count == 1
            && children[ci + 1..].iter().any(|&el| {
                arena_child_first_token(arena, el).is_some_and(|t| arena.token_text(t) == "{")
            });
        let brace_styled_inline = is_inline_node
            || followed_by_brace_child
            || f.scope_has_tight_inside_brace()
            || f.scope_has_space_inside_brace();

        let open_nl = children[oi]
            .as_token()
            .is_some_and(|t| arena.token(t).has_trailing_newline());
        let close_nl = children[ci].as_token().is_some_and(|t| {
            arena.token(t).has_any_newline()
                && arena.token_leading(t).iter().any(|tr| tr.is_newline())
        });
        let steered_multiline = open_nl || close_nl;

        let as_block = if is_block_node {
            true
        } else if is_last {
            !brace_styled_inline
                || (is_inline_node && steered_multiline && !f.scope_has_space_inside_brace())
        } else {
            steered_multiline
        };
        if !as_block {
            continue;
        }
        let inner_empty = children[oi + 1..ci].iter().all(|&el| {
            if let Some(t) = el.as_token() {
                let tk = arena.token(t);
                tk.full_len == 0 && !tk.has_comments()
            } else if let Some(n) = el.as_node() {
                let nd = arena.node(n);
                nd.full_len == 0 && !nd.has_comments()
            } else {
                true
            }
        });
        let close_has_comments = children[ci]
            .as_token()
            .is_some_and(|t| arena.token(t).has_leading_comment());
        layout.push((oi, ci, inner_empty && !close_has_comments));
    }
    layout
}

#[inline]
fn arena_child_first_token(arena: &SyntaxArena, el: ArenaChild) -> Option<TokenId> {
    if let Some(tid) = el.as_token() {
        Some(tid)
    } else if let Some(nid) = el.as_node() {
        arena.first_token(nid)
    } else {
        None
    }
}

#[inline]
fn arena_child_last_token(arena: &SyntaxArena, el: ArenaChild) -> Option<TokenId> {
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
    let mut has_newline = open_tok.is_some_and(|t| arena.token(t).has_trailing_newline())
        || close_tok.is_some_and(|t| {
            arena.token(t).has_any_newline()
                && arena.token_leading(t).iter().any(|tr| tr.is_newline())
        });
    let mut has_line_comment = open_tok.is_some_and(|t| {
        arena.token(t).has_trailing_comment()
            && arena
                .token_trailing(t)
                .iter()
                .any(|tr| tr.kind == TriviaKind::LineComment)
    }) || close_tok.is_some_and(|t| {
        arena.token(t).has_leading_comment()
            && arena
                .token_leading(t)
                .iter()
                .any(|tr| tr.kind == TriviaKind::LineComment)
    });
    for &sep_tok in seps {
        let st = arena.token(sep_tok);
        if st.has_any_newline() {
            has_newline = true;
        }
        if st.has_line_comment() {
            has_line_comment = true;
        }
    }
    for &item in items {
        if let Some(ft) = arena_child_first_token(arena, item) {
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
        if let Some(lt) = arena_child_last_token(arena, item) {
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

fn find_delim_pair(
    arena: &SyntaxArena,
    node: NodeId,
) -> Option<(usize, usize, TokenId, TokenId)> {
    let mut open: Option<(usize, TokenId, &str)> = None;
    for (idx, &el) in arena.node_children(node).iter().enumerate() {
        if let Some(t) = el.as_token() {
            match arena.token_text(t) {
                "(" => open = Some((idx, t, ")")),
                "[" => open = Some((idx, t, "]")),
                "{" => open = Some((idx, t, "}")),
                close => {
                    if let Some((oi, ot, expected)) = open
                        && close == expected
                    {
                        return Some((oi, idx, ot, t));
                    }
                }
            }
        }
    }
    None
}

fn has_giant_token(arena: &SyntaxArena, node: NodeId) -> bool {
    let n = arena.node(node);
    if n.first_tok == ARENA_NO_TOKEN || n.last_tok == ARENA_NO_TOKEN {
        return false;
    }
    let first = n.first_tok as usize;
    let last = n.last_tok as usize;
    arena.tokens[first..=last]
        .iter()
        .any(|t| (t.text_len as usize) >= GIANT_ATOM_MIN_LEN)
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
    let my_lhs = policy
        .prod_info_for(arena.node(node).kind)
        .map_or(u16::MAX, |(_, pf)| pf.lhs_nt);
    collect_separated_items_for_lhs(arena, policy, node, my_lhs, sep, items, seps);
}

fn collect_separated_items_for_lhs(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    my_lhs: u16,
    sep: &str,
    items: &mut Vec<ArenaChild>,
    seps: &mut Vec<TokenId>,
) {
    for &el in arena.node_children(node) {
        if let Some(t) = el.as_token() {
            if arena.token_text(t) == sep {
                seps.push(t);
            } else if arena.token(t).full_len > 0 {
                items.push(el);
            }
        } else if let Some(n) = el.as_node() {
            let nd = arena.node(n);
            let same_nt_or_ebnf = policy.prod_info_for(nd.kind).is_some_and(|(_, pf)| {
                (my_lhs != u16::MAX && pf.lhs_nt == my_lhs) || (pf.flags & PF_EBNF_SEP) != 0
            });
            if same_nt_or_ebnf {
                collect_separated_items_for_lhs(arena, policy, n, my_lhs, sep, items, seps);
            } else if nd.full_len > 0 {
                items.push(el);
            }
        }
    }
}
