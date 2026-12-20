#![forbid(unsafe_code)]
//! Deterministic in-memory Purdom '72 grammar-driven sentence synthesis, universal delimiter-break
//! sweeping, DFA+LR merge-hazard synthesis, and negative/adversarial trivia verification
//! (`FMT-30b`).
//!
//! Operates directly on [`CompiledGrammarRuntime`] (both live-compiled `CoreGrammar`s and AOT
//! `KLT3` static tables) with zero disk fixtures, zero randomness, and deterministic execution.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::lang::cst::{
    GRAMMAR_NT_BASE, GrammarCstResult, PrecArity, parse_grammar_cst_with_runtime,
};
use crate::lang::cst_runtime::CompiledGrammarRuntime;
use crate::lang::fmt::generic::{
    CompiledFormatPolicy, PF_EBNF_SEP, PF_STEERABLE, format_parsed_with_runtime,
};
use crate::lang::fmt::metamorphic::{
    MetamorphicOpResult, check_resilient_invariants, detect_block_comment_delims,
    detect_line_comment_prefix, verify_metamorphic_candidate_purdom,
};
use crate::lang::grammar_lr::{CfgAction, CfgSym, CfgTerm};
use crate::lang::syntax_tree::{NodeId, SyntaxKind};

/// A minimal Purdom '72 sentence synthesized to exercise a specific grammar production.
#[derive(Debug, Clone)]
pub(crate) struct PurdomSentence {
    pub(crate) prod_idx: usize,
    pub(crate) text: String,
}

/// Summary statistics from Purdom '72 sentence synthesis (used in unit tests and diagnostics).
#[derive(Debug, Clone, Default)]
pub(crate) struct PurdomSynthesisReport {
    pub(crate) sentences: Vec<PurdomSentence>,
    pub(crate) total_prods: usize,
    pub(crate) reachable_prods: usize,
    pub(crate) fired_prods: BTreeSet<usize>,
}

/// Concrete terminal materializer: maps each terminal ID to a short concrete token string,
/// returning `None` for `Eof` or Tier-B/C regex tokens without a compiled `FastDfa`.
fn build_concrete_terminals(rt: &CompiledGrammarRuntime) -> Vec<Option<String>> {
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
                // Avoid colliding with literals; also avoid strings stolen by strictly earlier
                // token DFAs that accept strictly different start bytes.
                let mut local_forbidden = forbidden.clone();
                let mut chosen = None;
                for _ in 0..8 {
                    let Some(cand) = dfa.find_shortest_accepted(&local_forbidden) else {
                        break;
                    };
                    let stolen = rt.tok_dfas[..dfa_idx].iter().any(|earlier| {
                        earlier.dfa.start_bytes != dfa.start_bytes
                            && earlier.dfa.longest_prefix(cand.as_bytes()) == Some(cand.len())
                    });
                    if !stolen {
                        chosen = Some(cand);
                        break;
                    }
                    local_forbidden.insert(cand);
                }
                if chosen.is_none() {
                    chosen = dfa.find_shortest_accepted(&forbidden);
                }
                out.push(chosen);
            }
        }
    }
    out
}

/// Joins concrete tokens using `" "` when the grammar has a whitespace skip rule, or `""`
/// otherwise, ensuring a trailing newline.
fn join_tokens(rt: &CompiledGrammarRuntime, toks: &[String]) -> String {
    let sep = if rt.has_ws_skip { " " } else { "" };
    let mut s = toks.join(sep);
    if !s.ends_with('\n') {
        s.push('\n');
    }
    s
}

/// Computes `SHORT(nt)` (shortest concrete derivation per nonterminal) via fixed-point
/// relaxation, preferring `PrecArity::None` and non-self-recursive productions so `KLT3` tables
/// (where `prod.level == 0`) still pick minimal atomic tokens like `"0"`, `"Int"`, `"_"`.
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
            if matches!(prod.action, CfgAction::Accept) {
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
    // Sort productions per LHS: non-self-recursive and non-precedence first, then shortest RHS.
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
            // Pre-resolve every RHS symbol to its SHORT token list (None if unresolvable).
            let mut resolved: Vec<Option<Vec<String>>> = Vec::with_capacity(prod.rhs.len());
            for sym in &prod.rhs {
                let r = match *sym {
                    CfgSym::Term(tid) => term_text.get(tid).and_then(Option::as_ref).map(|s| vec![s.clone()]),
                    CfgSym::NonTerm(nt) => short.get(nt).and_then(Option::as_ref).map(|(_, v)| v.clone()),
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
                // All sibling positions i != j must be resolvable.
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

/// Detects nonterminals that have a `A -> "(" A ")"` parenthesization production so precedence
/// productions embedded inside tighter parents can be wrapped when needed.
fn find_paren_wrappable_nts(
    rt: &CompiledGrammarRuntime,
    term_text: &[Option<String>],
) -> Vec<bool> {
    let cfg = &rt.table.cfg;
    let mut wrappable = vec![false; cfg.nonterms.len()];
    for prod in &cfg.prods {
        if prod.rhs.len() == 3
            && let (CfgSym::Term(t_open), CfgSym::NonTerm(mid), CfgSym::Term(t_close)) =
                (prod.rhs[0], prod.rhs[1], prod.rhs[2])
            && mid == prod.lhs
            && term_text.get(t_open).and_then(Option::as_deref) == Some("(")
            && term_text.get(t_close).and_then(Option::as_deref) == Some(")")
        {
            wrappable[prod.lhs] = true;
        }
    }
    wrappable
}

/// Records all production indices that appear as node kinds in `parsed.arena`.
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

/// Synthesizes minimal Purdom '72 sentences covering all reachable productions of `rt`,
/// verifying each sentence parses cleanly under `rt` and tracking which productions fired.
#[expect(clippy::too_many_lines, reason = "Purdom '72 production + 2-element list synthesis")]
pub(crate) fn synthesize_purdom_report(rt: &CompiledGrammarRuntime) -> PurdomSynthesisReport {
    let cfg = &rt.table.cfg;
    let term_text = build_concrete_terminals(rt);
    let short = compute_short_derivations(rt, &term_text);
    let ctx = compute_parent_paths(rt, &term_text, &short);
    let paren_wrap = find_paren_wrappable_nts(rt, &term_text);

    let mut report = PurdomSynthesisReport::default();
    let mut seen_texts: BTreeSet<String> = BTreeSet::new();

    for (prod_idx, prod) in cfg.prods.iter().enumerate() {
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
            if !push_sym_tokens(*sym, &term_text, &short, &mut body_toks) {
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
            join_tokens(rt, &toks)
        };

        let mut cand = build_sentence(false);
        let mut parsed = parse_grammar_cst_with_runtime(rt, &cand, false);
        let mut fired_target = parsed.is_ok()
            && parsed
                .arena
                .nodes
                .iter()
                .any(|nd| nd.kind == SyntaxKind(GRAMMAR_NT_BASE + u16::try_from(prod_idx).unwrap_or(0)));

        // If precedence capture prevented the target production from firing, retry parenthesized.
        if !fired_target && paren_wrap.get(prod.lhs).copied().unwrap_or(false) {
            let wrapped = build_sentence(true);
            let p_wrap = parse_grammar_cst_with_runtime(rt, &wrapped, false);
            if p_wrap.is_ok() {
                let wrap_fired = p_wrap.arena.nodes.iter().any(|nd| {
                    nd.kind
                        == SyntaxKind(GRAMMAR_NT_BASE + u16::try_from(prod_idx).unwrap_or(0))
                });
                if wrap_fired || !parsed.is_ok() {
                    cand = wrapped;
                    parsed = p_wrap;
                    fired_target = wrap_fired;
                }
            }
        }

        if parsed.is_ok() {
            collect_fired_prods(&parsed, &mut report.fired_prods);
            if seen_texts.insert(cand.clone()) {
                report.sentences.push(PurdomSentence {
                    prod_idx,
                    text: cand,
                });
            }
        }
        let _ = fired_target;
    }

    // Also synthesize 2-element derivations for steerable/EBNF-sep list nonterminals whose
    // SHORT derivation is empty (`Nil`) or 1-element (`Single`), so context-product & delimiter
    // sweeps exercise arities {0, 1, 2} even without corpus files!
    let mut seen_list_nts: BTreeSet<usize> = BTreeSet::new();
    for (prod_idx, prod) in cfg.prods.iter().enumerate() {
        let Some(meta) = rt.prod_meta.get(prod_idx) else {
            continue;
        };
        if !meta.is_recursive_list || !seen_list_nts.insert(prod.lhs) {
            continue;
        }
        // Find a recursive `Cons`-like production `L -> item sep L` (or `L -> L sep item`) and a
        // non-empty base `Single`-like production `L -> item`.
        let Some((pre, suf)) = ctx.get(prod.lhs).and_then(Option::as_ref) else {
            continue;
        };
        let mut cons_toks: Option<(Vec<String>, Vec<String>)> = None;
        let mut single_toks: Option<Vec<String>> = None;
        for (pi, p) in cfg.prods.iter().enumerate() {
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
                    if !push_sym_tokens(*sym, &term_text, &short, dst) {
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
                    if !push_sym_tokens(*sym, &term_text, &short, &mut one) {
                        ok = false;
                        break;
                    }
                }
                if ok && !one.is_empty() {
                    single_toks = Some(one);
                }
            }
            let _ = pi;
        }
        if let (Some((cl, cr)), Some(one)) = (cons_toks, single_toks) {
            // 2-element list: cl + one + cr
            let mut toks2 = pre.clone();
            toks2.extend(cl);
            toks2.extend(one);
            toks2.extend(cr);
            toks2.extend(suf.iter().cloned());
            let cand2 = join_tokens(rt, &toks2);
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

    report
}

/// Operator 7 (`FMT-30b`): Purdom '72 Production Coverage + Universal Delimiter-Break Sweep.
///
/// 1. Synthesizes minimal Purdom '72 sentences covering every reachable production of `rt` and
///    runs the full 5-part CST oracle + `lint_arena_smashed_lines` parity (+ `parse_program` +
///    `canon_surface` whenever `parse_program(s).is_ok()`).
/// 2. Across Purdom sentences + corpus sources, collects every distinct `(prod_kind, open_delim_idx)`
///    where `children[open_delim_idx]` is `(`, `[`, `{`, or `<`, injects `\n` right after that
///    delimiter, and runs the full oracle — systematically catching nested-delimiter bugs like
///    `M::init(\n { a: 0 }\n)` across ALL grammars!
pub(crate) fn op_purdom_and_delim_break_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    corpus_sources: &[&str],
    verify_kayo_parser: bool,
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::purdom-and-delim-break-sweep";
    let mut probes = 0usize;
    let report = synthesize_purdom_report(rt);

    // Phase 1: Format every Purdom sentence through the full oracle.
    for sent in &report.sentences {
        let parsed = parse_grammar_cst_with_runtime(rt, &sent.text, false);
        if !parsed.is_ok() {
            continue;
        }
        probes += 1;
        if let Err(err) =
            verify_metamorphic_candidate_purdom(rt, policy, &sent.text, &parsed, verify_kayo_parser)
        {
            let label = rt
                .prod_meta
                .get(sent.prod_idx)
                .map_or("unknown", |m| m.label.as_str());
            return MetamorphicOpResult {
                id: ID,
                probes,
                failure: Some(format!(
                    "Purdom sentence for `{label}` failed oracle: {err}\nsource: {:?}",
                    sent.text
                )),
            };
        }
    }

    // Phase 2: Universal Delimiter-Break Sweep across every `(prod_kind, open_delim_idx)` in both
    // Purdom sentences and corpus sources!
    let mut seen_delim_slots: BTreeSet<(u16, u16)> = BTreeSet::new();
    let all_sources: Vec<&str> = report
        .sentences
        .iter()
        .map(|s| s.text.as_str())
        .chain(corpus_sources.iter().copied())
        .collect();

    for src in all_sources {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !parsed.is_ok() {
            continue;
        }
        for (nid_idx, nd) in parsed.arena.nodes.iter().enumerate() {
            let nid = NodeId(u32::try_from(nid_idx).unwrap_or(0));
            for (ch_idx, &el) in parsed.arena.node_children(nid).iter().enumerate() {
                let Some(tid) = el.as_token() else {
                    continue;
                };
                if !matches!(parsed.arena.token_text(tid), "(" | "[" | "{" | "<") {
                    continue;
                }
                let slot = (nd.kind.0, u16::try_from(ch_idx).unwrap_or(u16::MAX));
                if !seen_delim_slots.insert(slot) {
                    continue;
                }
                let t = parsed.arena.token(tid);
                let pos = (t.text_start + t.text_len) as usize;
                if pos == 0 || pos >= src.len() || !src.is_char_boundary(pos) {
                    continue;
                }
                let mut broken = String::with_capacity(src.len() + 2);
                broken.push_str(&src[..pos]);
                broken.push('\n');
                broken.push_str(&src[pos..]);
                let p_broken = parse_grammar_cst_with_runtime(rt, &broken, false);
                if !p_broken.is_ok() {
                    continue;
                }
                probes += 1;
                if let Err(err) = verify_metamorphic_candidate_purdom(
                    rt,
                    policy,
                    &broken,
                    &p_broken,
                    verify_kayo_parser,
                ) {
                    return MetamorphicOpResult {
                        id: ID,
                        probes,
                        failure: Some(format!(
                            "delimiter-break after `{}` in `{}` child#{ch_idx} failed oracle: {err}\nsource: {:?}",
                            parsed.arena.token_text(tid),
                            parsed.kind_name(nd.kind),
                            broken
                        )),
                    };
                }
            }
        }
    }

    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}

/// Operator 8 (`FMT-30b`): DFA + LR 2-/3-token Merge-Hazard & Steerable Context-Product Sweep.
///
/// Exercises:
/// 1. Every observed 2- and 3-token merge-hazard tuple across Purdom + corpus sentences,
///    confirming that formatting never glues adjacent tokens across re-lexing boundaries.
/// 2. Purdom-synthesized steerable lists in BOTH single-line and multi-line forms so
///    grammar-defined steerable rules are tested even on tiny corpora.
#[expect(clippy::too_many_lines, reason = "sweeps 2-/3-token merge hazards and Purdom steerable lists")]
pub(crate) fn op_dfa_lr_merge_hazard_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    corpus_sources: &[&str],
    verify_kayo_parser: bool,
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::dfa-lr-merge-hazard-sweep";
    let mut probes = 0usize;
    let report = synthesize_purdom_report(rt);
    let mut seen_hazards: BTreeSet<(String, String, String)> = BTreeSet::new();

    for src in report
        .sentences
        .iter()
        .map(|s| s.text.as_str())
        .chain(corpus_sources.iter().copied())
    {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !parsed.is_ok() {
            continue;
        }
        let non_empty: Vec<usize> = parsed
            .arena
            .tokens
            .iter()
            .enumerate()
            .filter_map(|(i, t)| (t.text_len > 0).then_some(i))
            .collect();
        for win in non_empty.windows(2) {
            let t0 = parsed.arena.token_text(crate::lang::syntax_tree::TokenId(
                u32::try_from(win[0]).unwrap_or(0),
            ));
            let t1 = parsed.arena.token_text(crate::lang::syntax_tree::TokenId(
                u32::try_from(win[1]).unwrap_or(0),
            ));
            let t2 = non_empty
                .iter()
                .position(|&idx| idx == win[1])
                .and_then(|pos| non_empty.get(pos + 1))
                .map(|&idx| {
                    parsed.arena.token_text(crate::lang::syntax_tree::TokenId(
                        u32::try_from(idx).unwrap_or(0),
                    ))
                });
            if !rt.tokens_merge_under_lexer(t0, t1, t2, false) {
                continue;
            }
            let key = (t0.to_owned(), t1.to_owned(), t2.unwrap_or("").to_owned());
            if !seen_hazards.insert(key) {
                continue;
            }
            // Insert extra spaces between t0 and t1 and verify formatting preserves separation!
            let tok0 = parsed.arena.tokens[win[0]];
            let cut = (tok0.text_start + tok0.text_len) as usize;
            if cut == 0 || cut >= src.len() || !src.is_char_boundary(cut) {
                continue;
            }
            let mut spaced = String::with_capacity(src.len() + 3);
            spaced.push_str(&src[..cut]);
            spaced.push_str("   ");
            spaced.push_str(&src[cut..]);
            let p_sp = parse_grammar_cst_with_runtime(rt, &spaced, false);
            if !p_sp.is_ok() {
                continue;
            }
            probes += 1;
            if let Err(err) = verify_metamorphic_candidate_purdom(
                rt,
                policy,
                &spaced,
                &p_sp,
                verify_kayo_parser,
            ) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!(
                        "merge-hazard tuple ({t0:?}, {t1:?}, {t2:?}) failed oracle: {err}"
                    )),
                };
            }
        }
    }

    // Also test Purdom steerable lists forced to multi-line (with trailing separator / newline).
    let mut seen_steerable: BTreeSet<u16> = BTreeSet::new();
    for sent in &report.sentences {
        let parsed = parse_grammar_cst_with_runtime(rt, &sent.text, false);
        if !parsed.is_ok() {
            continue;
        }
        for (nid_idx, nd) in parsed.arena.nodes.iter().enumerate() {
            let Some((_, pf)) = policy.prod_info_for(nd.kind) else {
                continue;
            };
            if (pf.flags & (PF_STEERABLE | PF_EBNF_SEP)) == 0
                || nd.full_len == 0
                || !seen_steerable.insert(nd.kind.0)
            {
                continue;
            }
            let nid = NodeId(u32::try_from(nid_idx).unwrap_or(0));
            let Some(first_tok) = parsed.arena.first_token(nid) else {
                continue;
            };
            let pos = parsed.arena.token(first_tok).text_start as usize;
            if pos == 0 || pos >= sent.text.len() || !sent.text.is_char_boundary(pos) {
                continue;
            }
            let mut cand = String::with_capacity(sent.text.len() + 2);
            cand.push_str(&sent.text[..pos]);
            cand.push('\n');
            cand.push_str(&sent.text[pos..]);
            let p_cand = parse_grammar_cst_with_runtime(rt, &cand, false);
            if !p_cand.is_ok() {
                continue;
            }
            probes += 1;
            if let Err(err) = verify_metamorphic_candidate_purdom(
                rt,
                policy,
                &cand,
                &p_cand,
                verify_kayo_parser,
            ) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!(
                        "Purdom steerable `{}` failed oracle: {err}",
                        parsed.kind_name(nd.kind)
                    )),
                };
            }
        }
    }

    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}

/// Operator 9 (`FMT-30b`): Negative Mutants & Adversarial Trivia Sweep.
///
/// Exercises:
/// 1. Non-accepting `FastDfa` prefixes (from every active token DFA & comment skip DFA) ->
///    strict formatter rejects (`InputParse`) and resilient formatter preserves all 4 invariants.
/// 2. Degenerate files (`""`, whitespace-only, comment-only, EOF without `\n`, multi-line block
///    comment `/* a\n b */`).
/// 3. Interior-`}` `kayo-fmt: off` followed by widened messy tokens -> asserts messy tokens
///    AFTER `}` survive verbatim (proving `BlockClose` does not escape `VerbatimOff`!).
#[expect(clippy::too_many_lines, reason = "sweeps DFA non-accepting prefixes, degenerate inputs, and interior-} fmt-off")]
pub(crate) fn op_negative_and_adversarial_trivia_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    corpus_sources: &[&str],
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::negative-and-adversarial-trivia";
    let mut probes = 0usize;
    let line_prefix = detect_line_comment_prefix(rt);
    let block_delims = detect_block_comment_delims(rt);

    // 1. Non-accepting FastDfa prefixes on every active token & block-comment skip DFA.
    let mut bad_prefixes: BTreeSet<String> = BTreeSet::new();
    for td in &rt.tok_dfas {
        if let Some(p) = td.dfa.find_non_accepting_prefix() {
            bad_prefixes.insert(p);
        }
    }
    for cs in &rt.comment_skips {
        if let Some(p) = cs.dfa.find_non_accepting_prefix() {
            bad_prefixes.insert(p);
        }
    }
    let anchor = corpus_sources.first().copied().unwrap_or("");
    for bad in bad_prefixes.iter().take(12) {
        let mut snippet = String::with_capacity(anchor.len() + bad.len() + 2);
        snippet.push_str(anchor);
        if !snippet.is_empty() && !snippet.ends_with('\n') {
            snippet.push('\n');
        }
        snippet.push_str(bad);
        probes += 1;
        let parsed = parse_grammar_cst_with_runtime(rt, &snippet, false);
        if !parsed.is_ok()
            && format_parsed_with_runtime(rt, policy, &snippet, &parsed, None, false).is_ok()
        {
            return MetamorphicOpResult {
                id: ID,
                probes,
                failure: Some(format!(
                    "strict formatter accepted invalid DFA prefix {bad:?}"
                )),
            };
        }
        if let Err(err) = check_resilient_invariants(rt, policy, &snippet) {
            return MetamorphicOpResult {
                id: ID,
                probes,
                failure: Some(format!(
                    "resilient formatter failed on DFA prefix {bad:?}: {err}"
                )),
            };
        }
    }

    // 2. Degenerate & EOF-no-newline & multi-line block comment inputs.
    let mut degens: Vec<(&str, String)> = vec![
        ("empty", String::new()),
        ("ws-only", "   \n\t\n".to_owned()),
    ];
    if let Some(lp) = line_prefix {
        degens.push(("line-comment-only", format!("{lp} only comment")));
    }
    if let Some((bo, bc)) = block_delims {
        degens.push((
            "multiline-block-comment-only",
            format!("{bo} line1\n   line2 {bc}"),
        ));
        if !anchor.is_empty() {
            degens.push((
                "anchor-with-multiline-block-comment",
                format!("{bo} head1\n   head2 {bc}\n{}", anchor.trim_end_matches('\n')),
            ));
        }
    }
    if !anchor.is_empty() {
        degens.push(("no-trailing-nl", anchor.trim_end_matches('\n').to_owned()));
    }
    for (label, text) in degens {
        probes += 1;
        let parsed = parse_grammar_cst_with_runtime(rt, &text, false);
        if parsed.is_ok() {
            if let Err(err) = format_parsed_with_runtime(rt, policy, &text, &parsed, None, false) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!("degenerate case `{label}` failed oracle: {err}")),
                };
            }
        } else if let Err(err) = check_resilient_invariants(rt, policy, &text) {
            return MetamorphicOpResult {
                id: ID,
                probes,
                failure: Some(format!(
                    "degenerate case `{label}` failed resilient oracle: {err}"
                )),
            };
        }
    }

    // 3. Interior-`}` `kayo-fmt: off` followed by widened messy tokens: assert post-`}` messy
    //    spacing survives verbatim (never silently reset to Active by `BlockClose`!).
    if let Some(lp) = line_prefix
        && corpus_sources.len() >= 2
    {
        for &src in corpus_sources.iter().take(6) {
            let Some(brace_pos) = src.find('}') else {
                continue;
            };
            let Some(second) = corpus_sources
                .iter()
                .copied()
                .find(|&s| s != src && s.len() <= 512 && s.contains(' '))
            else {
                continue;
            };
            // Widen the first single space in `second` into 4 spaces to make a distinctive
            // unformatted fingerprint that MUST survive verbatim under `kayo-fmt: off`!
            let messy_second = second.replacen(' ', "    ", 1);
            if messy_second == second {
                continue;
            }
            let snippet = format!(
                "{}\n{lp} kayo-fmt: off\n{}\n{messy_second}",
                &src[..brace_pos],
                &src[brace_pos..]
            );
            let parsed = parse_grammar_cst_with_runtime(rt, &snippet, false);
            if !parsed.is_ok() {
                continue;
            }
            probes += 1;
            match format_parsed_with_runtime(rt, policy, &snippet, &parsed, None, false) {
                Err(err) => {
                    return MetamorphicOpResult {
                        id: ID,
                        probes,
                        failure: Some(format!(
                            "interior-`}}` kayo-fmt: off failed oracle: {err}"
                        )),
                    };
                }
                Ok(det) => {
                    let needle = messy_second.trim();
                    if !det.formatted.contains(needle) {
                        return MetamorphicOpResult {
                            id: ID,
                            probes,
                            failure: Some(format!(
                                "interior-`}}` kayo-fmt: off leaked out of VerbatimOff: expected {needle:?} verbatim in:\n{}",
                                det.formatted
                            )),
                        };
                    }
                }
            }
            break;
        }
    }

    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}
