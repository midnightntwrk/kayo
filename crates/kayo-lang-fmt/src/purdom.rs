#![forbid(unsafe_code)]
//! Formatter-specific metamorphic sweeps built on the shared [`kayo_lang_core::lang::grammar_gen`] engine
//! (`FMT-30b` / `GGEN-1`):
//! 1. Purdom '72 production coverage + universal delimiter-break sweep,
//! 2. DFA+LR 2-/3-token merge-hazard & steerable context-product sweep,
//! 3. Negative & adversarial trivia sweep (non-accepting DFA prefixes + comment/CRLF/fmt:off).

use std::collections::BTreeSet;

use kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime;
use kayo_lang_core::lang::cst_runtime::CompiledGrammarRuntime;
use crate::generic::{
    CompiledFormatPolicy, PF_MAYBE_STEERABLE, format_parsed_with_runtime,
};
use crate::metamorphic::{
    MetamorphicOpResult, check_resilient_invariants, detect_block_comment_delims,
    detect_line_comment_prefix, verify_metamorphic_candidate_purdom,
};
pub(crate) use kayo_lang_core::lang::grammar_gen::PurdomSynthesisReport;
use kayo_lang_core::lang::syntax_tree::NodeId;

/// Synthesizes minimal Purdom '72 sentences covering all reachable productions of `rt` with a
/// trailing newline when the grammar skips newlines (delegates to shared `lang::grammar_gen`).
pub(crate) fn synthesize_purdom_report(rt: &CompiledGrammarRuntime) -> PurdomSynthesisReport {
    kayo_lang_core::lang::grammar_gen::synthesize_purdom_report(rt, true)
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
    report: &PurdomSynthesisReport,
    corpus_sources: &[&str],
    verify_kayo_parser: bool,
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::purdom-and-delim-break-sweep";
    let mut probes = 0usize;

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
                not_applicable: false,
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
                        not_applicable: false,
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
        not_applicable: false,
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
    report: &PurdomSynthesisReport,
    corpus_sources: &[&str],
    verify_kayo_parser: bool,
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::dfa-lr-merge-hazard-sweep";
    let mut probes = 0usize;
    let mut parsed_any = false;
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
        parsed_any = true;
        let non_empty: Vec<usize> = parsed
            .arena
            .tokens
            .iter()
            .enumerate()
            .filter_map(|(i, t)| (t.text_len > 0).then_some(i))
            .collect();
        for (pos, win) in non_empty.windows(2).enumerate() {
            let t0 = parsed.arena.token_text(kayo_lang_core::lang::syntax_tree::TokenId(
                u32::try_from(win[0]).unwrap_or(0),
            ));
            let t1 = parsed.arena.token_text(kayo_lang_core::lang::syntax_tree::TokenId(
                u32::try_from(win[1]).unwrap_or(0),
            ));
            let t2 = non_empty.get(pos + 2).map(|&idx| {
                parsed.arena.token_text(kayo_lang_core::lang::syntax_tree::TokenId(
                    u32::try_from(idx).unwrap_or(0),
                ))
            });
            if !rt.tokens_merge_under_lexer(t0, t1, t2) {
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
                    not_applicable: false,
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
            if (pf.flags & PF_MAYBE_STEERABLE) == 0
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
                    not_applicable: false,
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
        not_applicable: probes == 0 && parsed_any && !policy.has_steerable_productions(),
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
                not_applicable: false,
                failure: Some(format!(
                    "strict formatter accepted invalid DFA prefix {bad:?}"
                )),
            };
        }
        if let Err(err) = check_resilient_invariants(rt, policy, &snippet) {
            return MetamorphicOpResult {
                id: ID,
                probes,
                not_applicable: false,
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
                    not_applicable: false,
                    failure: Some(format!("degenerate case `{label}` failed oracle: {err}")),
                };
            }
        } else if let Err(err) = check_resilient_invariants(rt, policy, &text) {
            return MetamorphicOpResult {
                id: ID,
                probes,
                not_applicable: false,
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
                        not_applicable: false,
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
                            not_applicable: false,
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
        not_applicable: false,
        failure: None,
    }
}
