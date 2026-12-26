#![forbid(unsafe_code)]
//! Shared, deterministic, `wasm32`-clean grammar synthesis & verification engine (`GGEN-1`).
//!
//! Operates directly on [`CompiledGrammarRuntime`] (both live-compiled [`CoreGrammar`]s and AOT
//! `KLT3` static tables) with zero disk fixtures, zero randomness, and strict determinism:
//!
//! 1. **Purdom '72 $k=1$ production coverage** ([`synthesize_purdom_report`]): minimal sentences
//!    covering every reachable production plus 2-element list arity probes, with whitespace-skip
//!    probing, LR-state co-occurrence token disambiguation, and `token_val` range validation.
//! 2. **Slot-aware Tribble $k=2$ derivation coverage** ([`synthesize_tribble_k2`]): covers
//!    `(parent_prod, rhs_slot, child_prod)` pairs with precedence-priority ordering and
//!    deterministic hub capping.
//! 3. **Pottier LR(1) error-state & Lämmel boundary negatives** ([`synthesize_negative_probes`]):
//!    minimal parser-verified negative probes from LR error states, `NonAssocError` cells,
//!    truncation/deletion/swap/trailing-junk boundary mutations, and DFA non-accepting prefixes.
//! 4. **Anti-anchored structural BNF signature renderer** ([`render_production_bnf`]): renders
//!    abstract `LHS ::= sym1 sym2 ...` shapes for `--next` guidance without leaking copy-pasteable
//!    dummy sentences into coverage prompts.
//!
//! **Two-Lane Boundary:** Synthetic probes produced here are an in-memory Soundness, Codec-Law,
//! Cross-Leg Parity, and Formatting oracle ONLY — they MUST NEVER be credited toward `[coverage]`
//! corpus scores.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::lang::cst::{
    GRAMMAR_NT_BASE, GrammarCstResult, PrecArity, parse_grammar_cst_with_runtime,
};
use crate::lang::cst_runtime::CompiledGrammarRuntime;
use crate::lang::grammar_lr::{CfgAction, CfgSym, CfgTerm, LrAction};
use crate::lang::syntax_tree::SyntaxKind;

/// Maximum grammar productions synthesized before bounding work deterministically.
const MAX_SYNTH_PRODS: usize = 4096;
/// Maximum LR states walked in Pottier error-state BFS.
const MAX_LR_BFS_STATES: usize = 8192;

/// Configuration for [`synthesize_grammar_corpus`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrammarGenConfig {
    /// Maximum slot-aware Tribble $k=2$ sentences to synthesize (default `512`).
    pub max_k2: usize,
    /// Maximum total negative probes across LR error states, Lämmel boundaries, and DFA prefixes
    /// (default `128`).
    pub max_negatives: usize,
    /// Append a trailing newline when the grammar's skip rules accept `\n` (useful for formatters).
    pub trailing_newline: bool,
}

impl Default for GrammarGenConfig {
    fn default() -> Self {
        Self {
            max_k2: 512,
            max_negatives: 128,
            trailing_newline: false,
        }
    }
}

/// A minimal Purdom '72 sentence synthesized to exercise a specific grammar production.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PurdomSentence {
    /// Target production index in `rt.table.cfg.prods`.
    pub prod_idx: usize,
    /// Concrete synthesized source text.
    pub text: String,
}

/// Summary statistics from Purdom '72 $k=1$ sentence synthesis.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PurdomSynthesisReport {
    /// Deduplicated concrete sentences verified to parse cleanly under `rt`.
    pub sentences: Vec<PurdomSentence>,
    /// Total non-augmented productions in `rt.table.cfg.prods`.
    pub total_prods: usize,
    /// Productions reachable from the start symbol whose RHS terminals all materialized.
    pub reachable_prods: usize,
    /// Production indices observed firing in CSTs of `sentences`.
    pub fired_prods: BTreeSet<usize>,
}

/// A slot-aware Tribble $k=2$ sentence embedding `child_prod` directly into `rhs_slot` of
/// `parent_prod`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TribbleK2Sentence {
    /// Parent production index.
    pub parent_prod: usize,
    /// RHS child slot index inside `parent_prod`.
    pub rhs_slot: usize,
    /// Child production index expanded at `rhs_slot`.
    pub child_prod: usize,
    /// Concrete synthesized source text verified to parse cleanly under `rt`.
    pub text: String,
}

/// Classification of a parser-verified synthetic negative probe.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NegativeKind {
    /// Pottier LR(1) reachable state + invalid lookahead terminal.
    LrErrorState {
        /// LR automaton state index.
        state: usize,
        /// Invalid lookahead token text appended to the state prefix.
        lookahead: String,
    },
    /// Explicit `%nonassoc` conflict rejection cell in the LR table.
    NonAssocReject {
        /// LR automaton state index.
        state: usize,
        /// Non-associative lookahead token text.
        lookahead: String,
    },
    /// Lämmel boundary negative: prefix truncation dropping the final token.
    LammelTruncation,
    /// Lämmel boundary negative: deleting one required interior token.
    LammelTokenDeletion,
    /// Lämmel boundary negative: swapping two adjacent tokens.
    LammelTokenSwap,
    /// Lämmel boundary negative: appending an unexpected trailing token.
    LammelTrailingJunk,
    /// Unterminated / non-accepting live prefix of a token DFA (e.g. `"\"a"`, `"/*"`, `"0x"`).
    DfaNonAcceptingPrefix {
        /// Token name from `CfgTerm::Tok(name)`.
        token: String,
    },
}

/// A parser-verified negative probe guaranteed to be rejected by `parse_grammar_cst_with_runtime`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NegativeProbe {
    /// How this negative probe was derived.
    pub kind: NegativeKind,
    /// Concrete invalid source text.
    pub text: String,
}

/// Complete deterministic grammar probe bundle synthesized in memory for a single grammar.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GrammarGenCorpus {
    /// Purdom '72 $k=1$ production-coverage sentences.
    pub purdom: PurdomSynthesisReport,
    /// Slot-aware Tribble $k=2$ parent-slot-child sentences.
    pub k2: Vec<TribbleK2Sentence>,
    /// Parser-verified Pottier LR(1), Lämmel boundary, and DFA negative probes.
    pub negatives: Vec<NegativeProbe>,
}

impl GrammarGenCorpus {
    /// Iterates every unique positive synthesized source string (Purdom $k=1$ followed by
    /// Tribble $k=2$) in deterministic order.
    #[must_use]
    pub fn positive_texts(&self) -> Vec<&str> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::with_capacity(self.purdom.sentences.len() + self.k2.len());
        for s in &self.purdom.sentences {
            if seen.insert(s.text.as_str()) {
                out.push(s.text.as_str());
            }
        }
        for s in &self.k2 {
            if seen.insert(s.text.as_str()) {
                out.push(s.text.as_str());
            }
        }
        out
    }
}

/// Probes `rt.ws_skips` for the shortest safe token separator (`" "`, `"\t"`, `"\n"`, or
/// shortest string accepted by any whitespace skip DFA), returning `None` for whitespace-free
/// grammars (`GGEN-1`).
#[must_use]
pub(crate) fn probe_ws_separator(rt: &CompiledGrammarRuntime) -> Option<std::borrow::Cow<'static, str>> {
    use std::borrow::Cow;
    if rt.has_ws_skip || rt.has_implicit_ws_skip {
        return Some(Cow::Borrowed(" "));
    }
    for cand in [" ", "\t", "\n"] {
        let bytes = cand.as_bytes();
        if rt
            .ws_skips
            .iter()
            .any(|dfa| dfa.longest_prefix(bytes) == Some(bytes.len()))
        {
            return Some(Cow::Borrowed(cand));
        }
    }
    let empty = BTreeSet::new();
    for dfa in &rt.ws_skips {
        if let Some(s) = dfa.find_shortest_accepted(&empty)
            && !s.is_empty()
        {
            return Some(Cow::Owned(s));
        }
    }
    None
}

/// Returns `true` iff `rt` skips a bare `'\n'` via its whitespace skip DFAs (explicit or implicit).
#[must_use]
pub(crate) fn grammar_skips_newline(rt: &CompiledGrammarRuntime) -> bool {
    rt.has_ws_skip
        || rt.has_implicit_ws_skip
        || rt
            .ws_skips
            .iter()
            .any(|dfa| dfa.longest_prefix(b"\n") == Some(1))
}

/// Joins concrete tokens using the grammar's probed whitespace separator (or `""` when the
/// grammar is whitespace-free), appending a trailing `'\n'` only when `trailing_newline` is set
/// AND the grammar skips newlines (`GGEN-1`).
#[must_use]
pub(crate) fn join_tokens_for_grammar(
    rt: &CompiledGrammarRuntime,
    toks: &[String],
    trailing_newline: bool,
) -> String {
    let sep = probe_ws_separator(rt);
    let sep_str = sep.as_deref().unwrap_or("");
    let mut s = toks.join(sep_str);
    if trailing_newline && grammar_skips_newline(rt) && !s.ends_with('\n') {
        s.push('\n');
    }
    s
}

/// Concrete terminal materializer: maps each terminal ID to a short concrete token string,
/// disambiguating against literals and co-occurring earlier token DFAs in shared LR states, and
/// validating typed numeric ranges via `rt.token_val(tid, &cand).is_some()` (`GGEN-1`).
#[must_use]
pub(crate) fn build_concrete_terminals(rt: &CompiledGrammarRuntime) -> Vec<Option<String>> {
    let cfg = &rt.table.cfg;
    let mut forbidden: BTreeSet<String> = BTreeSet::new();
    for term in &cfg.terms {
        if let CfgTerm::Lit(lit) = term {
            forbidden.insert(lit.clone());
        }
    }

    let mut tok_dfa_by_tid: BTreeMap<usize, usize> = BTreeMap::new();
    for (idx, td) in rt.tok_dfas.iter().enumerate() {
        tok_dfa_by_tid.entry(usize::from(td.tid)).or_insert(idx);
    }

    // Precompute which earlier token DFA indices co-occur with `tid` in at least one distinct
    // LR lex-class equivalence row (`rt.lex_class` deduplicates states by 20-100x!).
    let mut rep_states: Vec<usize> = Vec::new();
    let mut seen_classes: BTreeSet<u32> = BTreeSet::new();
    for (st, &cls) in rt.lex_class.iter().enumerate() {
        if seen_classes.insert(cls) {
            rep_states.push(st);
        }
    }
    let mut cooccurs_with_tid: Vec<Vec<usize>> = vec![Vec::new(); cfg.terms.len()];
    for (&tid, &dfa_idx) in &tok_dfa_by_tid {
        if dfa_idx == 0 {
            continue;
        }
        let mut earlier_set = BTreeSet::new();
        for &st in &rep_states {
            let Some(row) = rt.table.actions.get(st) else {
                continue;
            };
            if !row.contains_key(&tid) {
                continue;
            }
            for (e_idx, e_td) in rt.tok_dfas[..dfa_idx].iter().enumerate() {
                if row.contains_key(&usize::from(e_td.tid)) {
                    earlier_set.insert(e_idx);
                }
            }
        }
        cooccurs_with_tid[tid] = earlier_set.into_iter().collect();
    }

    let mut out = Vec::with_capacity(cfg.terms.len());
    for (tid, term) in cfg.terms.iter().enumerate() {
        match term {
            CfgTerm::Eof => out.push(None),
            CfgTerm::Lit(lit) => out.push(Some(lit.clone())),
            CfgTerm::Tok(_) => {
                let Some(&dfa_idx) = tok_dfa_by_tid.get(&tid) else {
                    out.push(None);
                    continue;
                };
                let dfa = &rt.tok_dfas[dfa_idx].dfa;
                let mut local_forbidden = forbidden.clone();
                let mut chosen = None;
                for _ in 0..16 {
                    let Some(cand) = dfa.find_shortest_accepted(&local_forbidden) else {
                        break;
                    };
                    if rt.token_val(tid, &cand).is_none() {
                        local_forbidden.insert(cand);
                        continue;
                    }
                    let stolen_cooccur = cooccurs_with_tid[tid].iter().any(|&e_idx| {
                        rt.tok_dfas[e_idx].dfa.longest_prefix(cand.as_bytes()) == Some(cand.len())
                    });
                    let stolen_earlier = rt.tok_dfas[..dfa_idx].iter().any(|earlier| {
                        earlier.dfa.start_bytes != dfa.start_bytes
                            && earlier.dfa.longest_prefix(cand.as_bytes()) == Some(cand.len())
                    });
                    let stolen_skip = rt.comment_skips.iter().any(|c| {
                        c.dfa.longest_prefix(cand.as_bytes()).is_some_and(|m| m > 0)
                    }) || rt.ws_skips.iter().any(|w| {
                        w.longest_prefix(cand.as_bytes()).is_some_and(|m| m > 0)
                    });
                    if !stolen_cooccur && !stolen_earlier && !stolen_skip {
                        chosen = Some(cand);
                        break;
                    }
                    local_forbidden.insert(cand);
                }
                if chosen.is_none() {
                    // Fallback: accept any `token_val`-valid shortest match avoiding literals.
                    let mut fallback_forbidden = forbidden.clone();
                    for _ in 0..8 {
                        let Some(cand) = dfa.find_shortest_accepted(&fallback_forbidden) else {
                            break;
                        };
                        if rt.token_val(tid, &cand).is_some() {
                            chosen = Some(cand);
                            break;
                        }
                        fallback_forbidden.insert(cand);
                    }
                }
                out.push(chosen);
            }
        }
    }
    out
}

/// Computes `SHORT(nt)` (shortest concrete derivation per nonterminal) via fixed-point
/// relaxation, preferring `PrecArity::None` and non-self-recursive productions.
fn compute_short_derivations(
    rt: &CompiledGrammarRuntime,
    term_text: &[Option<String>],
) -> Vec<Option<(usize, Vec<String>)>> {
    let cfg = &rt.table.cfg;
    let num_nt = cfg.nonterms.len();
    let mut short: Vec<Option<(usize, Vec<String>)>> = vec![None; num_nt];

    let mut changed = true;
    while changed {
        changed = false;
        for (prod_idx, prod) in cfg.prods.iter().enumerate() {
            if matches!(prod.action, CfgAction::Accept) || prod.lhs >= num_nt {
                continue;
            }
            let prec_penalty = rt
                .prod_meta
                .get(prod_idx)
                .map_or(0usize, |m| usize::from(m.prec_arity != PrecArity::None) * 2);
            let is_self_rec = prod.rhs.contains(&CfgSym::NonTerm(prod.lhs));
            let rec_penalty = usize::from(is_self_rec) * 64;

            let mut toks: Vec<String> = Vec::new();
            let mut ok = true;
            for sym in &prod.rhs {
                if !push_sym_tokens(*sym, term_text, &short, &mut toks) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let cost = toks.len().saturating_mul(4) + prec_penalty + rec_penalty;
            let better = short[prod.lhs]
                .as_ref()
                .is_none_or(|(best_cost, _)| cost < *best_cost);
            if better {
                short[prod.lhs] = Some((cost, toks));
                changed = true;
            }
        }
    }
    short
}

/// Computes shortest `PARENT_PATH(nt)` embedding `(prefix_toks, suffix_toks)` from `start_nt`
/// for every reachable nonterminal via BFS, preferring non-self-recursive, `PrecArity::None`
/// carrier productions first.
fn compute_parent_paths(
    rt: &CompiledGrammarRuntime,
    term_text: &[Option<String>],
    short: &[Option<(usize, Vec<String>)>],
) -> Vec<Option<(Vec<String>, Vec<String>)>> {
    let cfg = &rt.table.cfg;
    let num_nt = cfg.nonterms.len();
    let mut ctx: Vec<Option<(Vec<String>, Vec<String>)>> = vec![None; num_nt];
    let mut prods_by_lhs: Vec<Vec<usize>> = vec![Vec::new(); num_nt];
    for (pi, prod) in cfg.prods.iter().enumerate() {
        if prod.lhs < num_nt {
            prods_by_lhs[prod.lhs].push(pi);
        }
    }
    for list in &mut prods_by_lhs {
        list.sort_by_key(|&pi| {
            let prod = &cfg.prods[pi];
            let self_rec = usize::from(prod.rhs.contains(&CfgSym::NonTerm(prod.lhs)));
            let has_prec = rt
                .prod_meta
                .get(pi)
                .map_or(0usize, |m| usize::from(m.prec_arity != PrecArity::None));
            (self_rec, has_prec, prod.rhs.len(), pi)
        });
    }

    let mut queue: VecDeque<usize> = VecDeque::new();
    let start_nt = cfg
        .prods
        .first()
        .and_then(|p| match p.rhs.first() {
            Some(CfgSym::NonTerm(nt)) => Some(*nt),
            _ => None,
        })
        .unwrap_or(1);
    if start_nt < num_nt {
        ctx[start_nt] = Some((Vec::new(), Vec::new()));
        queue.push_back(start_nt);
    }

    while let Some(lhs) = queue.pop_front() {
        let Some((lhs_pre, lhs_suf)) = ctx[lhs].clone() else {
            continue;
        };
        for &pi in &prods_by_lhs[lhs] {
            let prod = &cfg.prods[pi];
            let mut resolved: Vec<Option<Vec<String>>> = Vec::with_capacity(prod.rhs.len());
            for sym in &prod.rhs {
                let r = match *sym {
                    CfgSym::Term(tid) => term_text
                        .get(tid)
                        .and_then(Option::as_ref)
                        .map(|s| vec![s.clone()]),
                    CfgSym::NonTerm(nt) => {
                        short.get(nt).and_then(Option::as_ref).map(|(_, v)| v.clone())
                    }
                };
                resolved.push(r);
            }
            for (j, sym) in prod.rhs.iter().enumerate() {
                let CfgSym::NonTerm(child_nt) = *sym else {
                    continue;
                };
                if ctx[child_nt].is_some() {
                    continue;
                }
                if (0..prod.rhs.len()).any(|i| i != j && resolved[i].is_none()) {
                    continue;
                }
                let mut pre = lhs_pre.clone();
                for r in resolved.iter().take(j).flatten() {
                    pre.extend(r.iter().cloned());
                }
                let mut suf = Vec::new();
                for r in resolved.iter().skip(j + 1).flatten() {
                    suf.extend(r.iter().cloned());
                }
                suf.extend(lhs_suf.iter().cloned());
                ctx[child_nt] = Some((pre, suf));
                queue.push_back(child_nt);
            }
        }
    }
    ctx
}

/// Detects nonterminals that have a `A ->* "(" A ")"` parenthesization production (directly or
/// through single-symbol pass-through nonterminals like `Expr -> Atom -> "(" Expr ")"`).
fn find_paren_wrappable_nts(
    rt: &CompiledGrammarRuntime,
    term_text: &[Option<String>],
) -> Vec<bool> {
    let cfg = &rt.table.cfg;
    let num_nt = cfg.nonterms.len();
    let mut wrappable = vec![false; num_nt];
    // Collect `(owner_nt, inner_nt)` for every `owner_nt -> "(" inner_nt ")"` production.
    let mut paren_edges: Vec<(usize, usize)> = Vec::new();
    let mut unit_edges: Vec<Vec<usize>> = vec![Vec::new(); num_nt];
    for prod in &cfg.prods {
        if prod.lhs >= num_nt {
            continue;
        }
        if prod.rhs.len() == 1
            && let CfgSym::NonTerm(child) = prod.rhs[0]
            && child < num_nt
        {
            unit_edges[prod.lhs].push(child);
        } else if prod.rhs.len() == 3
            && let (CfgSym::Term(t_open), CfgSym::NonTerm(mid), CfgSym::Term(t_close)) =
                (prod.rhs[0], prod.rhs[1], prod.rhs[2])
            && mid < num_nt
            && term_text.get(t_open).and_then(Option::as_deref) == Some("(")
            && term_text.get(t_close).and_then(Option::as_deref) == Some(")")
        {
            paren_edges.push((prod.lhs, mid));
        }
    }
    let mut reach: Vec<Vec<bool>> = vec![vec![false; num_nt]; num_nt];
    for (start, row) in reach.iter_mut().enumerate() {
        let mut stack = vec![start];
        row[start] = true;
        while let Some(cur) = stack.pop() {
            for &next in &unit_edges[cur] {
                if !row[next] {
                    row[next] = true;
                    stack.push(next);
                }
            }
        }
    }
    for nt in 0..num_nt {
        // `nt` is paren-wrappable iff `nt ->* owner -> "(" inner ")"` AND `inner ->* nt`.
        if paren_edges
            .iter()
            .any(|&(owner, inner)| reach[nt][owner] && reach[inner][nt])
        {
            wrappable[nt] = true;
        }
    }
    wrappable
}

fn collect_fired_prods(parsed: &GrammarCstResult, out: &mut BTreeSet<usize>) {
    for nd in &parsed.arena.nodes {
        if nd.kind.0 >= GRAMMAR_NT_BASE {
            out.insert(usize::from(nd.kind.0 - GRAMMAR_NT_BASE));
        }
    }
}

fn push_sym_tokens(
    sym: CfgSym,
    term_text: &[Option<String>],
    short: &[Option<(usize, Vec<String>)>],
    out: &mut Vec<String>,
) -> bool {
    match sym {
        CfgSym::Term(tid) => {
            let Some(t) = term_text.get(tid).and_then(Option::as_ref) else {
                return false;
            };
            out.push(t.clone());
            true
        }
        CfgSym::NonTerm(nt) => {
            let Some((_, sub)) = short.get(nt).and_then(Option::as_ref) else {
                return false;
            };
            out.extend(sub.iter().cloned());
            true
        }
    }
}

/// Synthesizes minimal Purdom '72 $k=1$ sentences covering all reachable productions of `rt`,
/// verifying each sentence parses cleanly under `rt` and tracking which productions fired.
#[must_use]
#[doc(hidden)] pub fn synthesize_purdom_report(
    rt: &CompiledGrammarRuntime,
    trailing_newline: bool,
) -> PurdomSynthesisReport {
    let term_text = build_concrete_terminals(rt);
    let short = compute_short_derivations(rt, &term_text);
    let ctx = compute_parent_paths(rt, &term_text, &short);
    let paren_wrap = find_paren_wrappable_nts(rt, &term_text);
    synthesize_purdom_with_tables(rt, &term_text, &short, &ctx, &paren_wrap, trailing_newline)
}

#[expect(
    clippy::too_many_lines,
    reason = "Purdom '72 production + 2-element list synthesis"
)]
fn synthesize_purdom_with_tables(
    rt: &CompiledGrammarRuntime,
    term_text: &[Option<String>],
    short: &[Option<(usize, Vec<String>)>],
    ctx: &[Option<(Vec<String>, Vec<String>)>],
    paren_wrap: &[bool],
    trailing_newline: bool,
) -> PurdomSynthesisReport {
    let cfg = &rt.table.cfg;
    let mut report = PurdomSynthesisReport::default();
    let mut seen_texts: BTreeSet<String> = BTreeSet::new();

    for (prod_idx, prod) in cfg.prods.iter().enumerate().take(MAX_SYNTH_PRODS) {
        if prod_idx == 0 || matches!(prod.action, CfgAction::Accept) {
            continue;
        }
        report.total_prods += 1;
        let Some((pre, suf)) = ctx.get(prod.lhs).and_then(Option::as_ref) else {
            continue;
        };

        let mut body_toks: Vec<String> = Vec::new();
        let mut ok = true;
        for sym in &prod.rhs {
            if !push_sym_tokens(*sym, term_text, short, &mut body_toks) {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        report.reachable_prods += 1;

        let build_sentence = |wrap_parens: bool| -> String {
            let mut toks = Vec::with_capacity(pre.len() + body_toks.len() + suf.len() + 2);
            toks.extend(pre.iter().cloned());
            if wrap_parens {
                toks.push("(".to_owned());
            }
            toks.extend(body_toks.iter().cloned());
            if wrap_parens {
                toks.push(")".to_owned());
            }
            toks.extend(suf.iter().cloned());
            join_tokens_for_grammar(rt, &toks, trailing_newline)
        };

        let target_kind = SyntaxKind(GRAMMAR_NT_BASE + u16::try_from(prod_idx).unwrap_or(0));
        let mut cand = build_sentence(false);
        let mut parsed = crate::lang::cst::accepts_grammar_str(rt, &cand)
            .then(|| parse_grammar_cst_with_runtime(rt, &cand, false));
        let fired_target = parsed
            .as_ref()
            .is_some_and(|p| p.is_ok() && p.arena.nodes.iter().any(|nd| nd.kind == target_kind));

        if !fired_target && paren_wrap.get(prod.lhs).copied().unwrap_or(false) {
            let wrapped = build_sentence(true);
            if crate::lang::cst::accepts_grammar_str(rt, &wrapped) {
                let p_wrap = parse_grammar_cst_with_runtime(rt, &wrapped, false);
                if p_wrap.is_ok() {
                    let wrap_fired = p_wrap.arena.nodes.iter().any(|nd| nd.kind == target_kind);
                    if wrap_fired || parsed.as_ref().is_none_or(|p| !p.is_ok()) {
                        cand = wrapped;
                        parsed = Some(p_wrap);
                    }
                }
            }
        }

        if let Some(p) = parsed
            && p.is_ok()
        {
            collect_fired_prods(&p, &mut report.fired_prods);
            if seen_texts.insert(cand.clone()) {
                report.sentences.push(PurdomSentence {
                    prod_idx,
                    text: cand,
                });
            }
        }
    }

    // Also synthesize 2-element derivations for recursive list nonterminals so arities {0, 1, 2}
    // are always exercised even without corpus files.
    let mut seen_list_nts: BTreeSet<usize> = BTreeSet::new();
    for (prod_idx, prod) in cfg.prods.iter().enumerate().take(MAX_SYNTH_PRODS) {
        let Some(meta) = rt.prod_meta.get(prod_idx) else {
            continue;
        };
        if !meta.is_recursive_list || !seen_list_nts.insert(prod.lhs) {
            continue;
        }
        let Some((pre, suf)) = ctx.get(prod.lhs).and_then(Option::as_ref) else {
            continue;
        };
        let mut cons_toks: Option<(Vec<String>, Vec<String>)> = None;
        let mut single_toks: Option<Vec<String>> = None;
        for p in &cfg.prods {
            if p.lhs != prod.lhs {
                continue;
            }
            let rec_pos = p.rhs.iter().position(|s| *s == CfgSym::NonTerm(prod.lhs));
            if let Some(rp) = rec_pos {
                let mut left = Vec::new();
                let mut right = Vec::new();
                let mut ok = true;
                for (i, sym) in p.rhs.iter().enumerate() {
                    if i == rp {
                        continue;
                    }
                    let dst = if i < rp { &mut left } else { &mut right };
                    if !push_sym_tokens(*sym, term_text, short, dst) {
                        ok = false;
                        break;
                    }
                }
                if ok && cons_toks.is_none() {
                    cons_toks = Some((left, right));
                }
            } else if !p.rhs.is_empty() && single_toks.is_none() {
                let mut one = Vec::new();
                let mut ok = true;
                for sym in &p.rhs {
                    if !push_sym_tokens(*sym, term_text, short, &mut one) {
                        ok = false;
                        break;
                    }
                }
                if ok && !one.is_empty() {
                    single_toks = Some(one);
                }
            }
        }
        if let Some((cl, cr)) = cons_toks {
            // For `Many1`/`Sep1` (`List -> Item | List sep Item`), `single_toks` gives 1 element so
            // `cl + one + cr` has 2 elements. For `Many0` (`List -> ε | List Item`), `single_toks`
            // is `None`, so applying `cons` twice (`cl + cl + cr + cr`) synthesizes 2 elements!
            let mut toks2 = pre.clone();
            if let Some(one) = single_toks {
                toks2.extend(cl);
                toks2.extend(one);
                toks2.extend(cr);
            } else {
                toks2.extend(cl.iter().cloned());
                toks2.extend(cl);
                toks2.extend(cr.iter().cloned());
                toks2.extend(cr);
            }
            toks2.extend(suf.iter().cloned());
            let cand2 = join_tokens_for_grammar(rt, &toks2, trailing_newline);
            if crate::lang::cst::accepts_grammar_str(rt, &cand2) {
                let p2 = parse_grammar_cst_with_runtime(rt, &cand2, false);
                if p2.is_ok() {
                    collect_fired_prods(&p2, &mut report.fired_prods);
                    if seen_texts.insert(cand2.clone()) {
                        report.sentences.push(PurdomSentence {
                            prod_idx,
                            text: cand2,
                        });
                    }
                }
            }
        }
    }

    // Also synthesize 2-element trailing-separator derivations for `__sep1t` / `__sep0t`
    // (`trailing_sep == true`) so both `a, b` and `a, b,` arities are exercised!
    for (nt_idx, nt) in cfg.nonterms.iter().enumerate() {
        if !nt.trailing_sep {
            continue;
        }
        let crate::lang::grammar_lr::EbnfNtKind::Sep0(sep1_id) = nt.ebnf_kind else {
            continue;
        };
        let Some(crate::lang::grammar_lr::EbnfNtKind::Sep1(elem_sym, sep_tid)) =
            cfg.nonterms.get(sep1_id).map(|s| s.ebnf_kind)
        else {
            continue;
        };
        let Some((pre, suf)) = ctx.get(nt_idx).and_then(Option::as_ref) else {
            continue;
        };
        let Some(sep_txt) = term_text.get(sep_tid).and_then(Option::as_ref) else {
            continue;
        };
        let mut elem_toks = Vec::new();
        if !push_sym_tokens(elem_sym, term_text, short, &mut elem_toks) || elem_toks.is_empty() {
            continue;
        }
        let prod_idx = cfg
            .prods
            .iter()
            .position(|p| p.lhs == nt_idx && p.rhs.len() == 2)
            .unwrap_or(0);
        let mut toks2t = pre.clone();
        toks2t.extend(elem_toks.iter().cloned());
        toks2t.push(sep_txt.clone());
        toks2t.extend(elem_toks);
        toks2t.push(sep_txt.clone());
        toks2t.extend(suf.iter().cloned());
        let cand2t = join_tokens_for_grammar(rt, &toks2t, trailing_newline);
        if crate::lang::cst::accepts_grammar_str(rt, &cand2t) {
            let p2t = parse_grammar_cst_with_runtime(rt, &cand2t, false);
            if p2t.is_ok() {
                collect_fired_prods(&p2t, &mut report.fired_prods);
                if seen_texts.insert(cand2t.clone()) {
                    report.sentences.push(PurdomSentence {
                        prod_idx,
                        text: cand2t,
                    });
                }
            }
        }
    }

    report
}

/// Synthesizes slot-aware Tribble $k=2$ sentences covering `(parent_prod, rhs_slot, child_prod)`
/// pairs, prioritizing precedence interactions and non-hub slots up to `max_sentences` (`GGEN-1`).
#[expect(
    clippy::too_many_lines,
    reason = "precedence-prioritized, hub-capped slot-aware Tribble k=2 synthesis"
)]
fn synthesize_tribble_k2_with_tables(
    rt: &CompiledGrammarRuntime,
    term_text: &[Option<String>],
    short: &[Option<(usize, Vec<String>)>],
    ctx: &[Option<(Vec<String>, Vec<String>)>],
    paren_wrap: &[bool],
    max_sentences: usize,
    trailing_newline: bool,
) -> Vec<TribbleK2Sentence> {
    if max_sentences == 0 {
        return Vec::new();
    }
    let cfg = &rt.table.cfg;
    let num_nt = cfg.nonterms.len();
    let mut prods_by_lhs: Vec<Vec<usize>> = vec![Vec::new(); num_nt];
    for (pi, prod) in cfg.prods.iter().enumerate().take(MAX_SYNTH_PRODS) {
        if pi > 0 && !matches!(prod.action, CfgAction::Accept) && prod.lhs < num_nt {
            prods_by_lhs[prod.lhs].push(pi);
        }
    }

    // Priority buckets:
    //   0 = distinct precedence levels (catches precedence/associativity inversions!)
    //   1 = non-hub nonterminals (<= 12 productions)
    //   2 = hub nonterminals (> 12 productions, capped per (parent, slot))
    let mut candidates: Vec<(u8, usize, usize, usize)> = Vec::new();
    for (parent_prod, prod) in cfg.prods.iter().enumerate().take(MAX_SYNTH_PRODS) {
        if parent_prod == 0 || matches!(prod.action, CfgAction::Accept) {
            continue;
        }
        if ctx.get(prod.lhs).and_then(Option::as_ref).is_none() {
            continue;
        }
        let p_prec = rt
            .prod_meta
            .get(parent_prod)
            .is_some_and(|m| m.prec_arity != PrecArity::None)
            || prod.level > 0;
        for (rhs_slot, sym) in prod.rhs.iter().enumerate() {
            let CfgSym::NonTerm(child_nt) = *sym else {
                continue;
            };
            let Some(children) = prods_by_lhs.get(child_nt) else {
                continue;
            };
            let is_hub = children.len() > 12;
            let mut hub_budget = 0usize;
            for &child_prod in children {
                let c_prec = rt
                    .prod_meta
                    .get(child_prod)
                    .is_some_and(|m| m.prec_arity != PrecArity::None)
                    || cfg.prods[child_prod].level > 0;
                let prio = if p_prec && c_prec {
                    0u8
                } else if !is_hub {
                    1u8
                } else {
                    if hub_budget >= 6 {
                        continue;
                    }
                    hub_budget += 1;
                    2u8
                };
                candidates.push((prio, parent_prod, rhs_slot, child_prod));
            }
        }
    }
    candidates.sort_unstable();

    let mut out = Vec::new();
    let mut seen_texts: BTreeSet<String> = BTreeSet::new();
    let max_prio0 = (max_sentences * 3 / 4).max(1);
    let mut prio0_count = 0usize;

    for (prio, parent_prod, rhs_slot, child_prod) in candidates {
        if out.len() >= max_sentences {
            break;
        }
        if prio == 0 && prio0_count >= max_prio0 {
            continue;
        }
        let parent = &cfg.prods[parent_prod];
        let child = &cfg.prods[child_prod];
        let Some((pre, suf)) = ctx.get(parent.lhs).and_then(Option::as_ref) else {
            continue;
        };

        // Materialize child_prod body.
        let mut child_toks = Vec::new();
        let mut child_ok = true;
        for sym in &child.rhs {
            if !push_sym_tokens(*sym, term_text, short, &mut child_toks) {
                child_ok = false;
                break;
            }
        }
        if !child_ok {
            continue;
        }

        // Materialize parent_prod prefix/suffix around `rhs_slot`.
        let mut p_left = Vec::new();
        let mut p_right = Vec::new();
        let mut parent_ok = true;
        for (i, sym) in parent.rhs.iter().enumerate() {
            if i == rhs_slot {
                continue;
            }
            let dst = if i < rhs_slot {
                &mut p_left
            } else {
                &mut p_right
            };
            if !push_sym_tokens(*sym, term_text, short, dst) {
                parent_ok = false;
                break;
            }
        }
        if !parent_ok {
            continue;
        }

        let build = |wrap_child: bool| -> String {
            let mut toks = Vec::with_capacity(
                pre.len() + p_left.len() + child_toks.len() + p_right.len() + suf.len() + 2,
            );
            toks.extend(pre.iter().cloned());
            toks.extend(p_left.iter().cloned());
            if wrap_child {
                toks.push("(".to_owned());
            }
            toks.extend(child_toks.iter().cloned());
            if wrap_child {
                toks.push(")".to_owned());
            }
            toks.extend(p_right.iter().cloned());
            toks.extend(suf.iter().cloned());
            join_tokens_for_grammar(rt, &toks, trailing_newline)
        };

        let cand = build(false);
        let parsed = parse_grammar_cst_with_runtime(rt, &cand, false);
        let p_kind = SyntaxKind(GRAMMAR_NT_BASE + u16::try_from(parent_prod).unwrap_or(0));
        let c_kind = SyntaxKind(GRAMMAR_NT_BASE + u16::try_from(child_prod).unwrap_or(0));
        let ok = parsed.is_ok();
        let both_fired =
            ok && arena_node_has_child_prod_at_slot(&parsed.arena, p_kind, rhs_slot, c_kind);
        if ok && seen_texts.insert(cand.clone()) {
            if prio == 0 {
                prio0_count += 1;
            }
            out.push(TribbleK2Sentence {
                parent_prod,
                rhs_slot,
                child_prod,
                text: cand,
            });
        }
        // When unparenthesized child was precedence-captured, associativity-flipped, or rejected,
        // synthesize the parenthesized form so looser-inside-tighter (e.g. `( 0 + 0 ) * 0`) and
        // right-nested left-assoc (`0 + ( 0 + 0 )`) are guaranteed to be emitted.
        if !both_fired
            && out.len() < max_sentences
            && paren_wrap.get(child.lhs).copied().unwrap_or(false)
        {
            let wrapped = build(true);
            if crate::lang::cst::accepts_grammar_str(rt, &wrapped)
                && seen_texts.insert(wrapped.clone())
            {
                if prio == 0 {
                    prio0_count += 1;
                }
                out.push(TribbleK2Sentence {
                    parent_prod,
                    rhs_slot,
                    child_prod,
                    text: wrapped,
                });
            }
        }
    }

    out
}

/// Returns `true` iff `arena` contains a node of `parent_kind` whose `rhs_slot`-th child is (or
/// unwraps via single-child pass-through wrappers to) `child_kind`.
fn arena_node_has_child_prod_at_slot(
    arena: &crate::lang::syntax_tree::SyntaxArena,
    parent_kind: SyntaxKind,
    rhs_slot: usize,
    child_kind: SyntaxKind,
) -> bool {
    for (idx, nd) in arena.nodes.iter().enumerate() {
        if nd.kind != parent_kind {
            continue;
        }
        let nid = crate::lang::syntax_tree::NodeId(u32::try_from(idx).unwrap_or(0));
        let children = arena.node_children(nid);
        let Some(slot_el) = children.get(rhs_slot).copied() else {
            continue;
        };
        let mut cur = slot_el.as_node();
        let mut hops = 0usize;
        while let Some(cid) = cur {
            let cnd = arena.node(cid);
            if cnd.kind == child_kind {
                return true;
            }
            hops += 1;
            if hops > 6 {
                break;
            }
            let cch = arena.node_children(cid);
            if cch.len() == 1 {
                cur = cch[0].as_node();
            } else {
                break;
            }
        }
    }
    false
}

/// Synthesizes parser-verified negative probes via:
/// 1. Pottier LR(1) reachable error-state BFS (invalid lookahead + `NonAssocError` cells),
/// 2. Lämmel boundary mutations (truncation, required-token deletion, swap, trailing junk), and
/// 3. Token DFA non-accepting prefixes.
fn try_push_negative(
    rt: &CompiledGrammarRuntime,
    out: &mut Vec<NegativeProbe>,
    seen_texts: &mut BTreeSet<String>,
    cap: usize,
    kind: NegativeKind,
    text: String,
) -> bool {
    if out.len() >= cap || text.is_empty() || !seen_texts.insert(text.clone()) {
        return false;
    }
    if crate::lang::cst::accepts_grammar_str(rt, &text) {
        false
    } else {
        out.push(NegativeProbe { kind, text });
        true
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "combines Pottier LR(1) error-state BFS, Lämmel boundary mutations, and DFA prefixes"
)]
fn synthesize_negative_probes_with_tables(
    rt: &CompiledGrammarRuntime,
    term_text: &[Option<String>],
    short: &[Option<(usize, Vec<String>)>],
    ctx: &[Option<(Vec<String>, Vec<String>)>],
    purdom: &PurdomSynthesisReport,
    max_negatives: usize,
) -> Vec<NegativeProbe> {
    if max_negatives == 0 {
        return Vec::new();
    }
    let table = &rt.table;
    let cfg = &table.cfg;
    let mut out = Vec::new();
    let mut seen_texts: BTreeSet<String> = BTreeSet::new();

    // 1. Pottier LR(1) error-state BFS: find shortest valid token prefix reaching each LR state
    //    via Shift(term) and Goto(nt, SHORT(nt)), then probe `NonAssocError` and invalid lookahead.
    let lr_cap = (max_negatives / 2).max(16).min(max_negatives);
    let num_states = table.actions.len().min(MAX_LR_BFS_STATES);
    if num_states > 0 {
        let mut prefix_for_state: Vec<Option<Vec<String>>> = vec![None; num_states];
        let mut queue: VecDeque<usize> = VecDeque::new();
        prefix_for_state[0] = Some(Vec::new());
        queue.push_back(0);

        while let Some(st) = queue.pop_front() {
            let Some(pre) = prefix_for_state[st].clone() else {
                continue;
            };
            if pre.len() >= 12 {
                continue;
            }
            if let Some(row) = table.actions.get(st) {
                for (&tid, act) in row {
                    if let LrAction::Shift(next_st) = *act
                        && next_st < num_states
                        && prefix_for_state[next_st].is_none()
                        && let Some(t) = term_text.get(tid).and_then(Option::as_ref)
                    {
                        let mut np = pre.clone();
                        np.push(t.clone());
                        prefix_for_state[next_st] = Some(np);
                        queue.push_back(next_st);
                    }
                }
            }
            if let Some(grow) = table.gotos.get(st) {
                for (&nt, &next_st) in grow {
                    if next_st < num_states
                        && prefix_for_state[next_st].is_none()
                        && let Some((_, sub)) = short.get(nt).and_then(Option::as_ref)
                    {
                        let mut np = pre.clone();
                        np.extend(sub.iter().cloned());
                        prefix_for_state[next_st] = Some(np);
                        queue.push_back(next_st);
                    }
                }
            }
        }

        // First collect `NonAssocError` cells (highest diagnostic value!).
        for (st, pre_opt) in prefix_for_state.iter().enumerate() {
            if out.len() >= lr_cap {
                break;
            }
            let Some(pre) = pre_opt else {
                continue;
            };
            let Some(row) = table.actions.get(st) else {
                continue;
            };
            for (&tid, act) in row {
                if out.len() >= lr_cap {
                    break;
                }
                if matches!(act, LrAction::NonAssocError)
                    && let Some(la) = term_text.get(tid).and_then(Option::as_ref)
                {
                    let mut toks = pre.clone();
                    toks.push(la.clone());
                    // Complete the RHS after `la` (e.g. `0 == 0 ==` -> `0 == 0 == 0`) so mutating
                    // `non_assoc` to `left`/`right` genuinely accepts this probe rather than
                    // rejecting it on unexpected EOF!
                    let mut completed = false;
                    for p in &cfg.prods {
                        if let Some(pos) = p.rhs.iter().position(|s| *s == CfgSym::Term(tid))
                            && pos + 1 < p.rhs.len()
                        {
                            let mut tail = Vec::new();
                            if p.rhs[pos + 1..]
                                .iter()
                                .all(|sym| push_sym_tokens(*sym, term_text, short, &mut tail))
                            {
                                let mut full_toks = toks.clone();
                                full_toks.extend(tail);
                                if let Some((_, suf)) = ctx.get(p.lhs).and_then(Option::as_ref) {
                                    full_toks.extend(suf.iter().cloned());
                                }
                                let full_cand = join_tokens_for_grammar(rt, &full_toks, false);
                                if try_push_negative(
                                    rt,
                                    &mut out,
                                    &mut seen_texts,
                                    lr_cap,
                                    NegativeKind::NonAssocReject {
                                        state: st,
                                        lookahead: la.clone(),
                                    },
                                    full_cand,
                                ) {
                                    completed = true;
                                    break;
                                }
                            }
                        }
                    }
                    if !completed {
                        let cand = join_tokens_for_grammar(rt, &toks, false);
                        try_push_negative(
                            rt,
                            &mut out,
                            &mut seen_texts,
                            lr_cap,
                            NegativeKind::NonAssocReject {
                                state: st,
                                lookahead: la.clone(),
                            },
                            cand,
                        );
                    }
                }
            }
        }

        // Then probe up to 1 invalid lookahead per reachable state up to `lr_cap`.
        let valid_tids: Vec<usize> = term_text
            .iter()
            .enumerate()
            .filter_map(|(tid, t)| t.as_ref().map(|_| tid))
            .collect();
        for (st, pre_opt) in prefix_for_state.iter().enumerate() {
            if out.len() >= lr_cap {
                break;
            }
            let Some(pre) = pre_opt else {
                continue;
            };
            let Some(row) = table.actions.get(st) else {
                continue;
            };
            for &tid in &valid_tids {
                if row.contains_key(&tid) {
                    continue;
                }
                let Some(la) = term_text[tid].as_ref() else {
                    continue;
                };
                let mut toks = pre.clone();
                toks.push(la.clone());
                let cand = join_tokens_for_grammar(rt, &toks, false);
                if try_push_negative(
                    rt,
                    &mut out,
                    &mut seen_texts,
                    lr_cap,
                    NegativeKind::LrErrorState {
                        state: st,
                        lookahead: la.clone(),
                    },
                    cand,
                ) {
                    break;
                }
            }
        }
    }

    // 2. DFA non-accepting prefixes (unterminated strings/comments/hex/floats).
    for td in &rt.tok_dfas {
        if out.len() >= max_negatives {
            break;
        }
        if let Some(prefix) = td.dfa.find_non_accepting_prefix() {
            let tok_name = match cfg.terms.get(usize::from(td.tid)) {
                Some(CfgTerm::Tok(name)) => name.clone(),
                _ => format!("tok#{}", td.tid),
            };
            try_push_negative(
                rt,
                &mut out,
                &mut seen_texts,
                max_negatives,
                NegativeKind::DfaNonAcceptingPrefix { token: tok_name },
                prefix,
            );
        }
    }
    for (ci, cs) in rt.comment_skips.iter().enumerate() {
        if out.len() >= max_negatives {
            break;
        }
        if cs.is_block
            && let Some(prefix) = cs.dfa.find_non_accepting_prefix()
        {
            try_push_negative(
                rt,
                &mut out,
                &mut seen_texts,
                max_negatives,
                NegativeKind::DfaNonAcceptingPrefix {
                    token: format!("skip_block_comment#{ci}"),
                },
                prefix,
            );
        }
    }

    // 3. Lämmel boundary negatives over representative Purdom sentences:
    //    truncation, single-token deletion, adjacent-token swap, and trailing junk.
    let junk_tok = term_text
        .iter()
        .find_map(|t| t.as_deref())
        .unwrap_or("0");
    let sep_cow = probe_ws_separator(rt);
    let sep = sep_cow.as_deref().unwrap_or("");
    for sent in purdom.sentences.iter().take(24) {
        if out.len() >= max_negatives {
            break;
        }
        let parsed = parse_grammar_cst_with_runtime(rt, &sent.text, false);
        if !parsed.is_ok() {
            continue;
        }
        let toks: Vec<String> = parsed
            .arena
            .tokens
            .iter()
            .enumerate()
            .filter(|(_, t)| t.text_len > 0)
            .map(|(i, _)| {
                parsed
                    .arena
                    .token_text(crate::lang::syntax_tree::TokenId(
                        u32::try_from(i).unwrap_or(0),
                    ))
                    .to_owned()
            })
            .collect();
        if toks.is_empty() {
            continue;
        }
        // (a) Truncation (drop last token)
        if toks.len() >= 2 {
            let trunc = join_tokens_for_grammar(rt, &toks[..toks.len() - 1], false);
            try_push_negative(
                rt,
                &mut out,
                &mut seen_texts,
                max_negatives,
                NegativeKind::LammelTruncation,
                trunc,
            );
        }
        // (b) Interior token deletion
        if toks.len() >= 3 {
            let mid = toks.len() / 2;
            let mut del = Vec::with_capacity(toks.len() - 1);
            del.extend_from_slice(&toks[..mid]);
            del.extend_from_slice(&toks[mid + 1..]);
            let cand = join_tokens_for_grammar(rt, &del, false);
            try_push_negative(
                rt,
                &mut out,
                &mut seen_texts,
                max_negatives,
                NegativeKind::LammelTokenDeletion,
                cand,
            );
        }
        // (c) Adjacent swap
        if toks.len() >= 2 {
            let mut swapped = toks.clone();
            swapped.swap(0, 1);
            let cand = join_tokens_for_grammar(rt, &swapped, false);
            try_push_negative(
                rt,
                &mut out,
                &mut seen_texts,
                max_negatives,
                NegativeKind::LammelTokenSwap,
                cand,
            );
        }
        // (d) Trailing junk — preserve significant trailing `\n` in newline-delimited grammars!
        let mut junk = if grammar_skips_newline(rt) {
            sent.text.trim_end().to_owned()
        } else {
            sent.text.clone()
        };
        junk.push_str(sep);
        junk.push_str(junk_tok);
        try_push_negative(
            rt,
            &mut out,
            &mut seen_texts,
            max_negatives,
            NegativeKind::LammelTrailingJunk,
            junk,
        );
    }

    out
}

/// Synthesizes the complete deterministic grammar verification corpus (Purdom $k=1$ + slot-aware
/// Tribble $k=2$ + Pottier/Lämmel/DFA negative probes) sharing one `terminal/SHORT/PARENT_PATH`
/// computation (`GGEN-1`).
#[must_use]
pub(crate) fn synthesize_grammar_corpus(
    rt: &CompiledGrammarRuntime,
    cfg: &GrammarGenConfig,
) -> GrammarGenCorpus {
    if rt.table.state_limit_exceeded {
        return GrammarGenCorpus::default();
    }
    let term_text = build_concrete_terminals(rt);
    let short = compute_short_derivations(rt, &term_text);
    let ctx = compute_parent_paths(rt, &term_text, &short);
    let paren_wrap = find_paren_wrappable_nts(rt, &term_text);

    let purdom = synthesize_purdom_with_tables(
        rt,
        &term_text,
        &short,
        &ctx,
        &paren_wrap,
        cfg.trailing_newline,
    );
    let k2 = synthesize_tribble_k2_with_tables(
        rt,
        &term_text,
        &short,
        &ctx,
        &paren_wrap,
        cfg.max_k2,
        cfg.trailing_newline,
    );
    let negatives = synthesize_negative_probes_with_tables(
        rt,
        &term_text,
        &short,
        &ctx,
        &purdom,
        cfg.max_negatives,
    );

    GrammarGenCorpus {
        purdom,
        k2,
        negatives,
    }
}

/// Public entry point: synthesizes the deterministic grammar verification corpus for any
/// [`crate::lang::core_ir::CoreGrammar`] (`GGEN-1`).
#[must_use]
pub fn synthesize_for_grammar(
    g: &crate::lang::core_ir::CoreGrammar,
    cfg: &GrammarGenConfig,
) -> GrammarGenCorpus {
    let rt = g.runtime_cache.runtime(g);
    synthesize_grammar_corpus(&rt, cfg)
}

/// Cached default synthesis corpus (`GrammarGenConfig::default()`) stored in `g.runtime_cache` so
/// `codec_laws`, `grammar_fuzz`, `tooling`, and `hillclimb` auto-mutants share one synthesis pass
/// per `CoreGrammar` instead of recomputing Purdom + Tribble + Pottier 5+ times.
#[must_use]
pub fn cached_default_synthesis(
    g: &crate::lang::core_ir::CoreGrammar,
) -> std::sync::Arc<GrammarGenCorpus> {
    g.runtime_cache.default_ggen(|| {
        let rt = g.runtime_cache.runtime(g);
        synthesize_grammar_corpus(&rt, &GrammarGenConfig::default())
    })
}

/// Public entry point: synthesizes Purdom '72 $k=1$ sentences for any [`crate::lang::core_ir::CoreGrammar`].
#[must_use]
pub fn synthesize_purdom_for_grammar(
    g: &crate::lang::core_ir::CoreGrammar,
    trailing_newline: bool,
) -> PurdomSynthesisReport {
    let rt = g.runtime_cache.runtime(g);
    synthesize_purdom_report(&rt, trailing_newline)
}

/// Public entry point: renders an anti-anchored structural BNF signature (`LHS ::= ...`) for a
/// production label (e.g. `"KExpr::Match"` or `"grammar::KayoLang::KExpr::Match"`) in `g`.
#[must_use]
pub fn render_production_bnf_for_grammar(
    g: &crate::lang::core_ir::CoreGrammar,
    label: &str,
) -> Option<String> {
    let rt = g.runtime_cache.runtime(g);
    render_production_bnf_by_label(&rt, label)
}

/// Public entry point: returns concrete representative strings for each token in `g` (including
/// highlight-only tokens and `#[skip]` `comment`/`block_comment` tokens, excluding pure whitespace),
/// used by `ToolingLayer` `TextMate` / tree-sitter regex verification.
#[must_use]
pub fn sample_tokens_for_grammar(
    g: &crate::lang::core_ir::CoreGrammar,
) -> Vec<(String, String)> {
    let rt = g.runtime_cache.runtime(g);
    let term_text = build_concrete_terminals(&rt);
    let mut out = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for (tid, term) in rt.table.cfg.terms.iter().enumerate() {
        if let CfgTerm::Tok(name) = term
            && let Some(sample) = term_text.get(tid).and_then(Option::as_ref)
        {
            seen.insert(name.clone());
            out.push((name.clone(), sample.clone()));
        }
    }
    let lits: BTreeSet<String> = rt.table.cfg.lit_to_term.keys().cloned().collect();
    let mut earlier_non_skip: Vec<crate::lang::cst_runtime::FastDfa> = Vec::new();
    for spec in &g.tokens {
        let dfa = g
            .token_dfas
            .get(&spec.name)
            .cloned()
            .or_else(|| crate::lang::grammar_lr::compile_token_dfa(&spec.pattern).ok());
        let Some(dfa) = dfa else {
            continue;
        };
        let fast = crate::lang::cst_runtime::FastDfa::from_token_dfa(&dfa);
        if seen.contains(&spec.name) {
            if !spec.is_skip {
                earlier_non_skip.push(fast);
            }
            continue;
        }
        if spec.is_skip && !matches!(spec.scope.as_str(), "comment" | "block_comment") {
            continue;
        }
        let mut forbidden = if spec.is_skip {
            BTreeSet::new()
        } else {
            lits.clone()
        };
        let mut chosen = None;
        for _ in 0..8 {
            let Some(cand) = fast.find_shortest_accepted(&forbidden) else {
                break;
            };
            let stolen = !spec.is_skip
                && (earlier_non_skip
                    .iter()
                    .any(|e| e.longest_prefix(cand.as_bytes()) == Some(cand.len()))
                    || rt
                        .comment_skips
                        .iter()
                        .any(|c| c.dfa.longest_prefix(cand.as_bytes()).is_some())
                    || rt
                        .ws_skips
                        .iter()
                        .any(|w| w.longest_prefix(cand.as_bytes()).is_some()));
            if !stolen {
                chosen = Some(cand);
                break;
            }
            forbidden.insert(cand);
        }
        if let Some(sample) = chosen.or_else(|| fast.find_shortest_accepted(&lits)) {
            seen.insert(spec.name.clone());
            out.push((spec.name.clone(), sample));
        }
        if !spec.is_skip {
            earlier_non_skip.push(fast);
        }
    }
    out
}

/// Renders an anti-anchored structural BNF signature (`LHS ::= sym1 sym2 ...`) for production
/// `prod_idx` using abstract nonterminal names, quoted literals, and `<Token>` placeholders —
/// NEVER a copy-pasteable dummy sentence (`GGEN-1` / `GGEN-4`).
#[must_use]
pub(crate) fn render_production_bnf(rt: &CompiledGrammarRuntime, prod_idx: usize) -> String {
    let cfg = &rt.table.cfg;
    let Some(prod) = cfg.prods.get(prod_idx) else {
        return format!("prod#{prod_idx} ::= <unknown>");
    };
    let lhs = cfg
        .nonterms
        .get(prod.lhs)
        .map_or("?", |nt| nt.name.as_str());
    if prod.rhs.is_empty() {
        return format!("{lhs} ::= ε");
    }
    let rhs: Vec<String> = prod
        .rhs
        .iter()
        .map(|sym| match *sym {
            CfgSym::NonTerm(nt) => cfg
                .nonterms
                .get(nt)
                .map_or_else(|| format!("NT#{nt}"), |n| n.name.clone()),
            CfgSym::Term(tid) => match cfg.terms.get(tid) {
                Some(CfgTerm::Lit(lit)) => format!("{lit:?}"),
                Some(CfgTerm::Tok(name)) => format!("<{name}>"),
                Some(CfgTerm::Eof) => "$".to_owned(),
                None => format!("T#{tid}"),
            },
        })
        .collect();
    format!("{lhs} ::= {}", rhs.join(" "))
}

/// Looks up a production by its `GrammarProdMeta::label` (e.g. `"KExpr::Match"`) OR its
/// `CfgProd::label` from `LrTable::user_production_keys` (e.g. `"Expr: Expr \"+\" Expr => Add"`),
/// and renders its anti-anchored structural BNF signature.
#[must_use]
pub(crate) fn render_production_bnf_by_label(
    rt: &CompiledGrammarRuntime,
    label: &str,
) -> Option<String> {
    let stripped = label
        .strip_prefix("grammar::")
        .and_then(|rest| rest.split_once("::").map(|(_, tail)| tail))
        .unwrap_or(label);
    let prod_idx = rt
        .prod_meta
        .iter()
        .position(|m| m.label == label || m.label == stripped)
        .or_else(|| {
            rt.table
                .cfg
                .prods
                .iter()
                .position(|p| p.label == label || p.label == stripped)
        })?;
    Some(render_production_bnf(rt, prod_idx))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::cst::unparse_ast;
    use crate::lang::elaborate_spec;

    #[test]
    fn grammar_gen_purdom_tribble_k2_pottier_negatives_and_bnf_on_expr_grammar() {
        let spec = r#"
enum Expr {
    Num(Int),
    Add(Expr, Expr),
    Mul(Expr, Expr),
    Eq(Expr, Expr),
}
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "*" b:Expr <-> Expr::Mul(a, b);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        a:Expr "==" b:Expr <-> Expr::Eq(a, b);
        "(" e:Expr ")" <-> e;
        precedence {
            left Expr::Mul;
            left Expr::Add;
            non_assoc Expr::Eq;
        }
    }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate ExprG");
        let g = &core.grammars[0];
        let rt = g.runtime_cache.runtime(g);
        let corpus = synthesize_grammar_corpus(&rt, &GrammarGenConfig::default());

        assert!(
            corpus.purdom.fired_prods.len() >= corpus.purdom.reachable_prods,
            "Purdom must cover all reachable productions ({}/{})",
            corpus.purdom.fired_prods.len(),
            corpus.purdom.reachable_prods
        );
        assert!(
            corpus.k2.len() >= 10,
            "Tribble k=2 must cover precedence & nesting combinations, got {}",
            corpus.k2.len()
        );
        assert!(
            corpus
                .k2
                .iter()
                .any(|s| s.text.contains('(') && s.text.contains('+') && s.text.contains('*')),
            "Tribble k=2 must synthesize parenthesized looser-inside-tighter expression `(0 + 0) * 0`: {:?}",
            corpus.k2
        );
        assert!(
            corpus.k2.iter().any(|s| s.text.contains("+ (")),
            "Tribble k=2 must synthesize right-nested left-assoc expression `0 + ( 0 + 0 )`: {:?}",
            corpus.k2
        );
        assert!(
            corpus
                .negatives
                .iter()
                .any(|n| matches!(n.kind, NegativeKind::NonAssocReject { .. })),
            "Pottier LR(1) negatives must exercise NonAssocReject (`== ==`): {:?}",
            corpus.negatives
        );
        assert!(
            corpus
                .negatives
                .iter()
                .any(|n| matches!(n.kind, NegativeKind::LrErrorState { .. })),
            "Pottier LR(1) negatives must exercise LR error states: {:?}",
            corpus.negatives
        );
        for neg in &corpus.negatives {
            let p = parse_grammar_cst_with_runtime(&rt, &neg.text, false);
            assert!(!p.is_ok(), "negative probe {neg:?} unexpectedly parsed!");
        }

        // BNF signature renderer stays strictly abstract (no concrete dummy literals like `0`) AND
        // resolves BOTH `GrammarProdMeta::label` (`Expr::Add`) and every `CfgProd::label` key from
        // `LrTable::user_production_keys`!
        let bnf = render_production_bnf_by_label(&rt, "Expr::Add").expect("Expr::Add BNF");
        assert!(
            bnf.contains("Expr ::= Expr \"+\" Expr"),
            "unexpected BNF: {bnf}"
        );
        for (_, prod_key) in rt.table.user_production_keys(&g.name) {
            assert!(
                render_production_bnf_by_label(&rt, &prod_key).is_some(),
                "render_production_bnf_by_label must resolve user_production_keys entry `{prod_key}`"
            );
        }

        // Roundtrip every positive synthesized sentence through CST parse + unparse_ast!
        for text in corpus.positive_texts() {
            let p = parse_grammar_cst_with_runtime(&rt, text, true);
            assert!(p.is_ok(), "positive probe failed parse: {text:?}");
            let ast = p.ast.expect("AST");
            let unparsed = unparse_ast(g, &ast).expect("unparse_ast");
            let reparsed = parse_grammar_cst_with_runtime(&rt, &unparsed, true);
            assert_eq!(
                reparsed.ast.as_ref(),
                Some(&ast),
                "unparse_ast roundtrip failed for {text:?} -> {unparsed:?}"
            );
        }
    }

    #[test]
    fn grammar_gen_whitespace_free_unparse_u256_and_pass_through_cycle_guard() {
        // 1. Whitespace-free grammar (explicit non-whitespace #[skip], no Ws): Purdom +
        //    unparse_ast MUST NOT inject spaces or \n!
        let ws_free_spec = r##"
enum BitSeq { One(Str), Pair(Str, Str) }
tokens BitLex {
    #[skip] Cmt = "#[^\n]*",
    Bit: Str = "[01]",
}
grammar BitG: BitLex <-> BitSeq {
    BitSeq {
        Bit(a) <-> BitSeq::One(a);
        Bit(a) ":" Bit(b) <-> BitSeq::Pair(a, b);
    }
}
"##;
        let core = elaborate_spec(ws_free_spec).expect("elaborate BitG");
        let g = &core.grammars[0];
        let rt = g.runtime_cache.runtime(g);
        assert_eq!(probe_ws_separator(&rt), None);
        let corpus = synthesize_grammar_corpus(
            &rt,
            &GrammarGenConfig {
                trailing_newline: true,
                ..GrammarGenConfig::default()
            },
        );
        assert!(!corpus.purdom.sentences.is_empty());
        for s in &corpus.purdom.sentences {
            assert!(
                !s.text.contains(' ') && !s.text.contains('\n'),
                "whitespace-free grammar must not get injected spaces/newlines: {:?}",
                s.text
            );
            let p = parse_grammar_cst_with_runtime(&rt, &s.text, true);
            assert!(p.is_ok(), "ws-free parse failed: {:?}", s.text);
            let ast = p.ast.expect("ast");
            let u = unparse_ast(g, &ast).expect("ws-free unparse_ast");
            assert!(!u.contains(' '), "unparse_ast injected space into ws-free DSL: {u:?}");
            let p2 = parse_grammar_cst_with_runtime(&rt, &u, true);
            assert_eq!(p2.ast.as_ref(), Some(&ast));
        }

        // 2. Val::U256 unparsing via `unparse_ast`!
        let u256_spec = r#"
enum Big { Val(U256) }
tokens BigLex {
    #[skip] Ws = "[ \t\r\n]+",
    Hex: U256 = "0x[0-9a-fA-F]+",
}
grammar BigG: BigLex <-> Big {
    Big {
        Hex(x) <-> Big::Val(x);
    }
}
"#;
        let ucore = elaborate_spec(u256_spec).expect("elaborate BigG");
        let ug = &ucore.grammars[0];
        let urt = ug.runtime_cache.runtime(ug);
        let up = parse_grammar_cst_with_runtime(&urt, "0xdeadbeef", true);
        assert!(up.is_ok());
        let uast = up.ast.expect("u256 ast");
        let uu = unparse_ast(ug, &uast).expect("unparse_ast must handle Val::U256");
        let up2 = parse_grammar_cst_with_runtime(&urt, &uu, true);
        assert_eq!(up2.ast.as_ref(), Some(&uast));
    }
}
