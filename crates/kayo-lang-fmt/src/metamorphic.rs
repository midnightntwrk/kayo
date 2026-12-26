#![forbid(unsafe_code)]
//! Universal metamorphic formatter verification operators.
//!
//! Exercises nine grammar-agnostic properties over any compiled CST runtime & format policy:
//! 1. Prefix-truncation & token-deletion sweep (lossless CST + resilient formatter idempotence)
//! 2. Product-space trivia & `kayo-fmt: off/on` automaton sweep (comments, mid-leading toggles, CRLF)
//! 3. Declaration-isolation monotonicity (`fmt(A + "\n\n" + B)` preserves isolated `fmt(A)` and `fmt(B)`)
//! 4. `format_range` boundary sweep (bounds, char boundaries, `fmt: off` respect, full-range parity)
//! 5. Multiline steerable-list sweep
//! 6. Adversarial non-C synthetic DSL suite (`#`/`--`/`{- -}` comments, `|`/`:`/`.` seps, non-C lists)
//! 7. Purdom synthesis & delimiter-break sweep
//! 8. DFA/LR merge-hazard sweep
//! 9. Negative & adversarial trivia sweep

use kayo_lang_core::lang::cst::{EbnfListKind, GrammarCstResult, GrammarProdMeta, parse_grammar_cst_with_runtime};
use kayo_lang_core::lang::cst_runtime::CompiledGrammarRuntime;
use crate::generic::{
    CompiledFormatPolicy, GenericFormatDetailed, PF_MAYBE_STEERABLE,
    format_grammar_cst_once, format_grammar_range, format_grammar_resilient, format_grammar_source,
    format_parsed_with_runtime, format_range_from_parsed, format_resilient_from_parsed,
    lint_arena_smashed_lines,
};
use crate::oracle::{
    check_comment_attachment_fidelity_arena, check_resilient_token_preservation_arena,
    check_verbatim_regions_fidelity_arena, synthesize_crlf_from_arena,
};
use kayo_lang_core::lang::grammar_lr::CfgSym;
use kayo_lang_core::lang::syntax_tree::NodeId;
use std::sync::OnceLock;

/// Verdict of one universal metamorphic operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MetamorphicVerdict {
    /// At least one probe ran and none violated the operator's property.
    Pass,
    /// A probe violated the operator's property.
    Fail,
    /// No probe ran, so the property was not checked.
    Inconclusive,
    /// The grammar statically contains no construct targeted by this operator (verified after
    /// parsing valid inputs).
    NotApplicable,
}

/// Result of running one universal metamorphic operator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MetamorphicOpResult {
    /// Stable operator identifier (e.g. `"metamorphic::prefix-deletion-sweep"`).
    pub id: &'static str,
    /// Number of synthetic probes executed.
    pub probes: usize,
    /// True when the grammar statically has no construct targeted by this operator after parsing
    /// valid inputs, distinguishing `NotApplicable` from `Inconclusive`.
    pub not_applicable: bool,
    /// Concise diagnostic of the first violation. `None` is a pass only when `probes > 0`; see
    /// [`Self::verdict`].
    pub failure: Option<String>,
}

impl MetamorphicOpResult {
    /// Verdict of the operator.
    #[must_use]
    pub const fn verdict(&self) -> MetamorphicVerdict {
        match (&self.failure, self.probes, self.not_applicable) {
            (Some(_), _, _) => MetamorphicVerdict::Fail,
            (None, 0, true) => MetamorphicVerdict::NotApplicable,
            (None, 0, false) => MetamorphicVerdict::Inconclusive,
            (None, _, _) => MetamorphicVerdict::Pass,
        }
    }
}

/// Summary of all 9 universal metamorphic formatter operators.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MetamorphicSuiteResult {
    /// Per-operator outcomes in deterministic order.
    pub results: Vec<MetamorphicOpResult>,
}

impl MetamorphicSuiteResult {
    /// Number of operators that evaluated at least one probe without a violation.
    #[must_use]
    pub fn passed(&self) -> usize {
        self.results
            .iter()
            .filter(|r| r.verdict() == MetamorphicVerdict::Pass)
            .count()
    }

    /// Verdict of the suite: any violation fails it, and it passes only when at least one
    /// applicable operator ran and every applicable operator passed.
    #[must_use]
    pub fn verdict(&self) -> MetamorphicVerdict {
        if self
            .results
            .iter()
            .any(|r| r.verdict() == MetamorphicVerdict::Fail)
        {
            MetamorphicVerdict::Fail
        } else if self.total() == 0 || self.passed() < self.total() {
            MetamorphicVerdict::Inconclusive
        } else {
            MetamorphicVerdict::Pass
        }
    }

    /// Number of applicable operators (excluding [`MetamorphicVerdict::NotApplicable`]).
    #[must_use]
    pub fn total(&self) -> usize {
        self.results
            .iter()
            .filter(|r| r.verdict() != MetamorphicVerdict::NotApplicable)
            .count()
    }

    /// Failure messages for all operators that found a violation.
    #[must_use]
    pub fn failures(&self) -> Vec<String> {
        self.results
            .iter()
            .filter_map(|r| r.failure.as_ref().map(|f| format!("{}: {f}", r.id)))
            .collect()
    }

    /// Diagnostics of all operators that evaluated no probe. These operators count in
    /// [`Self::total`] and never in [`Self::passed`].
    #[must_use]
    pub fn inconclusive(&self) -> Vec<String> {
        self.results
            .iter()
            .filter(|r| r.verdict() == MetamorphicVerdict::Inconclusive)
            .map(|r| format!("{}: inconclusive: 0 probes evaluated", r.id))
            .collect()
    }
}

/// Runs all 9 universal metamorphic formatter operators against `(rt, policy)` and a corpus of
/// valid source strings (sorted deterministically by caller or internally).
#[must_use]
pub(crate) fn run_metamorphic_suite(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    corpus_sources: &[String],
    verify_kayo_parser: bool,
) -> MetamorphicSuiteResult {
    let mut sample: Vec<&str> = corpus_sources
        .iter()
        .map(String::as_str)
        .filter(|s| !s.trim().is_empty() && s.len() <= 16_384)
        .collect();
    sample.sort_unstable();
    sample.dedup();
    // Pick up to 8 evenly-spaced deterministic representatives for heavy ops, and up to 24 for
    // the steerable multiline sweep so all distinct `(parent_kind, list_kind)` pairs are covered
    // while staying fast even in debug-mode `hillclimb` runs.
    let picked = select_deterministic(&sample, 8);
    let sweep_sample = select_deterministic(&sample, 24);

    let purdom_report = super::purdom::synthesize_purdom_report(rt);
    let results = vec![
        op_prefix_and_deletion_sweep(rt, policy, &picked),
        op_trivia_product_injection(rt, policy, &picked, verify_kayo_parser),
        op_decl_isolation_monotonicity(rt, policy, &picked, verify_kayo_parser),
        op_format_range_boundary_sweep(rt, policy, &picked),
        op_steerable_multiline_sweep(rt, policy, &sweep_sample, verify_kayo_parser),
        op_adversarial_non_c_synthetic_suite(),
        super::purdom::op_purdom_and_delim_break_sweep(
            rt,
            policy,
            &purdom_report,
            &picked,
            verify_kayo_parser,
        ),
        super::purdom::op_dfa_lr_merge_hazard_sweep(
            rt,
            policy,
            &purdom_report,
            &picked,
            verify_kayo_parser,
        ),
        super::purdom::op_negative_and_adversarial_trivia_sweep(rt, policy, &picked),
    ];
    MetamorphicSuiteResult { results }
}

/// Shared metamorphic oracle for Purdom-synthesized / delimiter-break candidates (`FMT-30b`):
/// runs the full 5-part CST oracle + `lint_arena_smashed_lines` parity, and when
/// `verify_kayo_parser == true` AND `parse_program(src).is_ok()`, asserts `parse_program(&formatted)`
/// and `canon_surface` invariance (logging known `syntax.kayo \ parser/` reverse gaps without
/// blocking on deferred `PARSE-1`).
pub(crate) fn verify_metamorphic_candidate_purdom(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    parsed: &GrammarCstResult,
    verify_kayo_parser: bool,
) -> Result<GenericFormatDetailed, String> {
    let det = format_parsed_with_runtime(rt, policy, src, parsed, None, false)?;
    let fast_lints = if det.unchanged {
        lint_arena_smashed_lines(rt, parsed, policy, src)
    } else {
        let after = parse_grammar_cst_with_runtime(rt, &det.formatted, false);
        lint_arena_smashed_lines(rt, &after, policy, &det.formatted)
    };
    if fast_lints != det.lints {
        return Err(format!(
            "lint_arena_smashed_lines drifted from format_grammar_cst_once ({} vs {} lints)",
            fast_lints.len(),
            det.lints.len()
        ));
    }
    if verify_kayo_parser
        && let Ok(prog_before) = kayo_lang_core::lang::parser::parse_program(src)
    {
        let prog_after = kayo_lang_core::lang::parser::parse_program(&det.formatted).map_err(|e| {
            format!(
                "formatted output rejected by rust parser: {e}\n{}",
                det.formatted
            )
        })?;
        let d_before = kayo_lang_core::lang::hash::canon_surface(&prog_before);
        let d_after = kayo_lang_core::lang::hash::canon_surface(&prog_after);
        if d_before != d_after {
            return Err(format!("canon_surface drifted ({d_before} != {d_after})"));
        }
    }
    Ok(det)
}

/// Shared metamorphic oracle: verifies all 5 generic invariants, exact `lint_arena_smashed_lines`
/// parity against `format_grammar_cst_once.lints`, and (when `verify_kayo_parser == true`)
/// bidirectional `syntax.kayo` <-> `parse_program` + `canon_surface` invariance (`FMT-29a`/`29b`).
fn verify_metamorphic_candidate(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    parsed: &GrammarCstResult,
    verify_kayo_parser: bool,
) -> Result<GenericFormatDetailed, String> {
    let det = format_parsed_with_runtime(rt, policy, src, parsed, None, false)?;
    // Zero-shadow-logic lint parity check without a redundant second full format pass!
    let fast_lints = if det.unchanged {
        lint_arena_smashed_lines(rt, parsed, policy, src)
    } else {
        let after = parse_grammar_cst_with_runtime(rt, &det.formatted, false);
        lint_arena_smashed_lines(rt, &after, policy, &det.formatted)
    };
    if fast_lints != det.lints {
        return Err(format!(
            "lint_arena_smashed_lines drifted from format_grammar_cst_once ({} vs {} lints)",
            fast_lints.len(),
            det.lints.len()
        ));
    }
    if verify_kayo_parser {
        let prog_before = kayo_lang_core::lang::parser::parse_program(src).map_err(|e| {
            format!("syntax.kayo accepted input that rust parser rejected: {e}")
        })?;
        let prog_after = kayo_lang_core::lang::parser::parse_program(&det.formatted).map_err(|e| {
            format!("formatted output rejected by rust parser: {e}\n{}", det.formatted)
        })?;
        let d_before = kayo_lang_core::lang::hash::canon_surface(&prog_before);
        let d_after = kayo_lang_core::lang::hash::canon_surface(&prog_after);
        if d_before != d_after {
            return Err(format!("canon_surface drifted ({d_before} != {d_after})"));
        }
    }
    Ok(det)
}

fn select_deterministic<'a>(items: &[&'a str], max: usize) -> Vec<&'a str> {
    if items.len() <= max || max == 0 {
        return items.to_vec();
    }
    let mut out = Vec::with_capacity(max);
    for i in 0..max {
        let idx = i * (items.len() - 1) / (max - 1).max(1);
        out.push(items[idx]);
    }
    out
}

/// Operator 1: Prefix-truncation & single-token-deletion sweep over resilient parsing/formatting.
fn op_prefix_and_deletion_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::prefix-deletion-sweep";
    let mut probes = 0usize;
    for &src in sources.iter().take(6) {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        let mut token_ranges: Vec<(usize, usize)> = Vec::new();
        for tok in &parsed.arena.tokens {
            let s = tok.text_start as usize;
            let e = s + tok.text_len as usize;
            if tok.text_len > 0 && e <= src.len() && src.is_char_boundary(s) && src.is_char_boundary(e)
            {
                token_ranges.push((s, e));
            }
        }
        if token_ranges.is_empty() {
            continue;
        }
        // Up to 5 prefix truncations at evenly spaced token boundaries.
        let n_pref = token_ranges.len().min(5);
        for k in 0..n_pref {
            let idx = (k + 1) * token_ranges.len() / (n_pref + 1);
            let cut = token_ranges[idx.min(token_ranges.len() - 1)].1;
            let snippet = &src[..cut];
            probes += 1;
            if let Err(err) = check_resilient_invariants(rt, policy, snippet) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!("prefix truncation at byte {cut}: {err}")),
                };
            }
        }
        // Up to 3 single-token deletions.
        let n_del = token_ranges.len().min(3);
        for k in 0..n_del {
            let idx = (k + 1) * token_ranges.len() / (n_del + 1);
            let (s, e) = token_ranges[idx.min(token_ranges.len() - 1)];
            let mut snippet = String::with_capacity(src.len());
            snippet.push_str(&src[..s]);
            snippet.push_str(&src[e..]);
            probes += 1;
            if let Err(err) = check_resilient_invariants(rt, policy, &snippet) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!("token deletion [{s}..{e}]: {err}")),
                };
            }
        }
        // Up to 3 single-token insertions (exercises CPCT+ `Delete` recovery and catches
        // `fn foo bar()` -> `fn foobar()` token-gluing bugs across any grammar!).
        let sample_word = token_ranges
            .iter()
            .map(|&(s, e)| &src[s..e])
            .find(|tok| tok.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
            .unwrap_or("extra");
        let n_ins = token_ranges.len().min(3);
        for k in 0..n_ins {
            let idx = (k + 1) * token_ranges.len() / (n_ins + 1);
            let (_, e) = token_ranges[idx.min(token_ranges.len() - 1)];
            let mut snippet = String::with_capacity(src.len() + sample_word.len() + 2);
            snippet.push_str(&src[..e]);
            snippet.push(' ');
            snippet.push_str(sample_word);
            snippet.push(' ');
            snippet.push_str(&src[e..]);
            probes += 1;
            if let Err(err) = check_resilient_invariants(rt, policy, &snippet) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!("token insertion at byte {e}: {err}")),
                };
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

pub(crate) fn check_resilient_invariants(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    snippet: &str,
) -> Result<(), String> {
    let p1 = parse_grammar_cst_with_runtime(rt, snippet, false);
    if p1.arena.full_text() != snippet {
        return Err("lossless CST invariant violated (arena.full_text() != input)".to_owned());
    }
    let r1 = format_resilient_from_parsed(rt, policy, snippet, &p1);
    let p2 = parse_grammar_cst_with_runtime(rt, &r1.formatted, false);
    if p2.arena.full_text() != r1.formatted {
        return Err("second-pass lossless CST invariant violated".to_owned());
    }
    if let Err(detail) =
        check_resilient_token_preservation_arena(&p1.arena, &p2.arena, policy.separators())
    {
        return Err(format!(
            "resilient formatter altered or glued tokens: {detail}"
        ));
    }
    // 4th invariant (`FMT-30b`): comment preservation across resilient formatting (every comment
    // trivia in `p1` must survive in `p2` in exact order without loss or duplication).
    let comments_before: Vec<&str> = p1
        .arena
        .trivia
        .iter()
        .filter(|tr| tr.is_comment())
        .map(|tr| p1.arena.trivia_text(*tr).trim_end())
        .collect();
    let comments_after: Vec<&str> = p2
        .arena
        .trivia
        .iter()
        .filter(|tr| tr.is_comment())
        .map(|tr| p2.arena.trivia_text(*tr).trim_end())
        .collect();
    if comments_before != comments_after {
        return Err(format!(
            "resilient formatter altered comments (before {} vs after {})",
            comments_before.len(),
            comments_after.len()
        ));
    }
    if let Err(detail) = check_verbatim_regions_fidelity_arena(&p1.arena, &p2.arena) {
        return Err(format!(
            "resilient formatter altered verbatim region: {detail}"
        ));
    }
    let r2 = format_resilient_from_parsed(rt, policy, &r1.formatted, &p2);
    if r2.formatted != r1.formatted {
        return Err("resilient formatter is not idempotent".to_owned());
    }
    Ok(())
}

fn detect_all_line_comment_prefixes(rt: &CompiledGrammarRuntime) -> Vec<&'static str> {
    let mut out = Vec::new();
    for prefix in ["//", "#", "--", ";", "%"] {
        let probe = format!("{prefix} c");
        if rt
            .comment_skips
            .iter()
            .any(|c| c.dfa.longest_prefix(probe.as_bytes()).is_some())
        {
            out.push(prefix);
        }
    }
    out
}

pub(crate) fn detect_line_comment_prefix(rt: &CompiledGrammarRuntime) -> Option<&'static str> {
    detect_all_line_comment_prefixes(rt).into_iter().next()
}

fn detect_all_block_comment_delims(rt: &CompiledGrammarRuntime) -> Vec<(&'static str, &'static str)> {
    let mut out = Vec::new();
    for (open, close) in [("/*", "*/"), ("(*", "*)"), ("{-", "-}")] {
        let probe = format!("{open} c {close}");
        if rt
            .comment_skips
            .iter()
            .any(|c| c.dfa.longest_prefix(probe.as_bytes()).is_some())
        {
            out.push((open, close));
        }
    }
    out
}

pub(crate) fn detect_block_comment_delims(
    rt: &CompiledGrammarRuntime,
) -> Option<(&'static str, &'static str)> {
    detect_all_block_comment_delims(rt).into_iter().next()
}

fn push_cartesian_toggle_variants(
    base_parsed: &GrammarCstResult,
    src: &str,
    line_prefix: Option<&str>,
    block_delims: Option<(&str, &str)>,
    variants: &mut Vec<(&'static str, String)>,
) {
    let mut off_forms: Vec<String> = Vec::new();
    let mut on_forms: Vec<String> = Vec::new();
    if let Some(lp) = line_prefix {
        off_forms.push(format!("{lp} kayo-fmt: off\n"));
        on_forms.push(format!("{lp} kayo-fmt: on\n"));
    }
    if let Some((bo, bc)) = block_delims {
        off_forms.push(format!("{bo} kayo-fmt: off {bc}"));
        on_forms.push(format!("{bo} kayo-fmt: on {bc}"));
    }
    let interior_pair: Option<(usize, usize)> =
        base_parsed.arena.tokens.windows(2).find_map(|w| {
            let s0 = w[0].text_start as usize;
            let s1 = w[1].text_start as usize;
            let e1 = s1 + w[1].text_len as usize;
            if w[0].text_len == 0
                || w[1].text_len == 0
                || e1 > src.len()
                || !src.is_char_boundary(s0)
                || !src.is_char_boundary(s1)
                || !src.is_char_boundary(e1)
            {
                return None;
            }
            let t1 = &src[s1..e1];
            matches!(t1, ")" | "}" | ";" | ",").then_some((s0, s1))
        });
    for off_s in &off_forms {
        for on_s in &on_forms {
            variants.push(("cartesian-leading-toggle", format!("{off_s} {on_s}{src}")));
            if let Some((s0, s1)) = interior_pair {
                variants.push((
                    "cartesian-same-slot-toggle",
                    format!("{} {off_s} {on_s}{}", &src[..s1], &src[s1..]),
                ));
                variants.push((
                    "cartesian-split-token-toggle",
                    format!("{} {off_s} {} {on_s}{}", &src[..s0], &src[s0..s1], &src[s1..]),
                ));
            }
        }
    }
}

/// Operator 2: Product-space trivia injection (own-line/trailing comments, newline block comments,
/// own-line & trailing `kayo-fmt: off`, CRLF inside & outside `fmt: off`).
#[expect(
    clippy::too_many_lines,
    reason = "generates outer + token-span-guided interior trivia probes for metamorphic verification"
)]
fn op_trivia_product_injection(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
    verify_kayo_parser: bool,
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::trivia-product-injection";
    let mut probes = 0usize;
    let line_prefix = detect_line_comment_prefix(rt);
    let block_delims = detect_block_comment_delims(rt);

    for &src in sources.iter().take(4) {
        let base_parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !base_parsed.is_ok() {
            continue;
        }
        let mut variants: Vec<(&str, String)> = Vec::new();
        if let Some(lp) = line_prefix {
            // 1. Own-line leading + EOF comment.
            variants.push((
                "own-line+eof-comment",
                format!("{lp} metamorphic header\n{src}\n{lp} metamorphic eof\n"),
            ));
            // 2. Trailing line comment on first non-empty line.
            if let Some((first, rest)) = src.split_once('\n')
                && !first.trim().is_empty()
                && !first.contains(lp)
            {
                variants.push((
                    "trailing-line-comment",
                    format!("{first} {lp} trailing\n{rest}"),
                ));
            }
            // 4. Own-line fmt: off + CRLF verbatim preservation inside off region.
            let crlf_body = synthesize_crlf_from_arena(&base_parsed.arena);
            let off_block = format!(
                "{lp} kayo-fmt: off\r\n{crlf_body}\r\n{lp} kayo-fmt: on\n"
            );
            variants.push(("fmt-off-own-line-crlf", off_block));
            // 4b. Trivia-automaton product probes: multi-comment leading slices, misindented
            //     comments inside `off..on` before `on`, comment-only `off..on`, and 2+ blank
            //     lines (including whitespace-only blank lines) before `kayo-fmt: off` at BOF/EOF.
            variants.push((
                "trivia-automaton-comment-only-off-on",
                format!(
                    "{lp} active header\n{lp} kayo-fmt: off\n   {lp}   kept   aligned   comment\n\n   {lp}   second   kept\n{lp} kayo-fmt: on\n{src}"
                ),
            ));
            variants.push((
                "trivia-automaton-blank-lines-before-off-eof",
                format!(
                    "{src}\n\n   \n\n{lp} kayo-fmt: off\n  {lp}   verbatim   eof   note\n"
                ),
            ));
            variants.push((
                "trivia-automaton-comment-before-on",
                format!(
                    "{lp} kayo-fmt: off\n{src}\n      {lp}   keep   6-space   indent\n  {lp} kayo-fmt: on\n"
                ),
            ));
        }
        // 3. Newline block comment when grammar defines block comments.
        if let Some((bo, bc)) = block_delims {
            variants.push((
                "newline-block-comment",
                format!("{bo} metamorphic block {bc}\n{src}"),
            ));
        }
        // 5. Full CRLF normalization outside fmt: off (token-aware so strings/block comments stay intact).
        let crlf_body = synthesize_crlf_from_arena(&base_parsed.arena);
        variants.push(("crlf-outside-fmt-off", crlf_body));

        // 6. Token-span-guided INTERIOR trivia injections (never inside strings/comments!):
        //    (a) newline block comment right before `;`, `,`, or `)`
        //    (b) own-line comment right before closing `}`, `]`, or `)`
        //    (c) trailing `// kayo-fmt: off` before an interior newline / statement
        //    (d) trailing `/* kayo-fmt: off */` block comment before an interior newline / statement
        //    (e) 2+ blank lines + whitespace blank line before `// kayo-fmt: off` right after `{`
        //    (f) comment strictly inside `off..on` right before `// kayo-fmt: on` and `}`
        let mut injected_before_sep = false;
        let mut injected_before_close = false;
        let mut injected_interior_fmt_off = false;
        let mut injected_trailing_block_fmt_off = false;
        let mut injected_blanks_after_open_brace = false;
        let mut injected_comment_before_on_close = false;
        for tok in &base_parsed.arena.tokens {
            let s = tok.text_start as usize;
            let e = s + tok.text_len as usize;
            if tok.text_len == 0 || e > src.len() || !src.is_char_boundary(s) || !src.is_char_boundary(e) {
                continue;
            }
            let text = &src[s..e];
            if !injected_blanks_after_open_brace
                && text == "{"
                && let Some(lp) = line_prefix
            {
                injected_blanks_after_open_brace = true;
                variants.push((
                    "interior-double-blank-before-off-after-brace",
                    format!("{}\n\n   \n{lp} kayo-fmt: off\n{}", &src[..e], &src[e..]),
                ));
            }
            if !injected_comment_before_on_close
                && text == "}"
                && let Some(lp) = line_prefix
            {
                injected_comment_before_on_close = true;
                variants.push((
                    "interior-comment-before-on-at-close-brace",
                    format!(
                        "{}\n{lp} kayo-fmt: off\n      {lp}   keep   indent\n{lp} kayo-fmt: on\n{}",
                        &src[..s],
                        &src[s..]
                    ),
                ));
            }
            if !injected_before_sep
                && matches!(text, ";" | "," | ")")
                && let Some((bo, bc)) = block_delims
            {
                injected_before_sep = true;
                variants.push((
                    "interior-newline-block-before-sep",
                    format!("{}\n{bo} interior-block {bc} {}", &src[..s], &src[s..]),
                ));
            }
            if !injected_before_close
                && matches!(text, "}" | "]" | ")")
                && let Some(lp) = line_prefix
            {
                injected_before_close = true;
                variants.push((
                    "interior-comment-before-close-delim",
                    format!("{}\n{lp} before-close\n{}", &src[..s], &src[s..]),
                ));
            }
            if (!injected_interior_fmt_off || !injected_trailing_block_fmt_off)
                && matches!(text, ";" | ",")
            {
                let rest = &src[e..];
                let ws_len = rest
                    .bytes()
                    .take_while(|&b| b == b' ' || b == b'\t')
                    .count();
                let after_ws = &rest[ws_len..];
                let nl_len = if after_ws.starts_with("\r\n") {
                    2
                } else {
                    usize::from(after_ws.starts_with('\n'))
                };
                if nl_len > 0 {
                    let nl = &after_ws[..nl_len];
                    let tail = &after_ws[nl_len..];
                    if !injected_interior_fmt_off
                        && let Some(lp) = line_prefix
                    {
                        injected_interior_fmt_off = true;
                        variants.push((
                            "interior-trailing-fmt-off",
                            format!("{} {lp} kayo-fmt: off{nl}{tail}", &src[..e]),
                        ));
                    }
                    if !injected_trailing_block_fmt_off
                        && let Some((bo, bc)) = block_delims
                    {
                        injected_trailing_block_fmt_off = true;
                        variants.push((
                            "interior-trailing-block-fmt-off",
                            format!("{} {bo} kayo-fmt: off {bc}{nl}{tail}", &src[..e]),
                        ));
                    }
                }
            }
            if injected_before_sep
                && injected_before_close
                && injected_interior_fmt_off
                && injected_trailing_block_fmt_off
                && injected_blanks_after_open_brace
                && injected_comment_before_on_close
            {
                break;
            }
        }

        // 7. Compact Cartesian trivia-toggle sweep:
        //    `{own-line, same-slot, split-token} × {off-line, off-block} × {on-line, on-block}`.
        push_cartesian_toggle_variants(
            &base_parsed,
            src,
            line_prefix,
            block_delims,
            &mut variants,
        );

        for (label, candidate) in variants {
            let parsed = parse_grammar_cst_with_runtime(rt, &candidate, false);
            if !parsed.is_ok() {
                continue;
            }
            probes += 1;
            match verify_metamorphic_candidate(rt, policy, &candidate, &parsed, verify_kayo_parser)
            {
                Ok(det) => {
                    if label == "crlf-outside-fmt-off"
                        && det.formatted.contains('\r')
                        && !src.contains('\r')
                    {
                        return MetamorphicOpResult {
                            id: ID,
                            probes,
                            not_applicable: false,
                            failure: Some(
                                "variant `crlf-outside-fmt-off` retained raw '\\r' in formatted output"
                                    .to_owned(),
                            ),
                        };
                    }
                }
                Err(err) => {
                    let preview_end = candidate
                        .char_indices()
                        .take_while(|&(i, _)| i < 240)
                        .last()
                        .map_or(0, |(i, c)| i + c.len_utf8());
                    return MetamorphicOpResult {
                        id: ID,
                        probes,
                        not_applicable: false,
                        failure: Some(format!(
                            "variant `{label}` failed oracle: {err} (input={:?})",
                            &candidate[..preview_end]
                        )),
                    };
                }
            }
        }

        // 7. Verbatim `kayo-fmt: off` payload preservation probe across EVERY comment style
        //    supported by `rt.comment_skips`: inject intentionally messy 3-space gaps between
        //    adjacent tokens and ASSERT the messy payload actually survives verbatim!
        if !src.contains("kayo-fmt:") {
            let messy = widen_token_gaps(&base_parsed, src);
            if messy != src {
                for lp in detect_all_line_comment_prefixes(rt) {
                    let wrapped = format!("{lp} kayo-fmt: off\n{messy}\n{lp} kayo-fmt: on\n");
                    let p = parse_grammar_cst_with_runtime(rt, &wrapped, false);
                    if p.is_ok() {
                        probes += 1;
                        match verify_metamorphic_candidate(
                            rt,
                            policy,
                            &wrapped,
                            &p,
                            verify_kayo_parser,
                        ) {
                            Err(err) => {
                                return MetamorphicOpResult {
                                    id: ID,
                                    probes,
                                    not_applicable: false,
                                    failure: Some(format!(
                                        "verbatim fmt-off ({lp}) failed oracle: {err}"
                                    )),
                                };
                            }
                            Ok(det) if !det.formatted.contains(messy.trim()) => {
                                return MetamorphicOpResult {
                                    id: ID,
                                    probes,
                                    not_applicable: false,
                                    failure: Some(format!(
                                        "verbatim fmt-off ({lp}) silently reformatted messy payload"
                                    )),
                                };
                            }
                            Ok(_) => {}
                        }
                    }
                }
                for (bo, bc) in detect_all_block_comment_delims(rt) {
                    let wrapped =
                        format!("{bo} kayo-fmt: off {bc}\n{messy}\n{bo} kayo-fmt: on {bc}\n");
                    let p = parse_grammar_cst_with_runtime(rt, &wrapped, false);
                    if p.is_ok() {
                        probes += 1;
                        match verify_metamorphic_candidate(
                            rt,
                            policy,
                            &wrapped,
                            &p,
                            verify_kayo_parser,
                        ) {
                            Err(err) => {
                                return MetamorphicOpResult {
                                    id: ID,
                                    probes,
                                    not_applicable: false,
                                    failure: Some(format!(
                                        "verbatim fmt-off ({bo}..{bc}) failed oracle: {err}"
                                    )),
                                };
                            }
                            Ok(det) if !det.formatted.contains(messy.trim()) => {
                                return MetamorphicOpResult {
                                    id: ID,
                                    probes,
                                    not_applicable: false,
                                    failure: Some(format!(
                                        "verbatim fmt-off ({bo}..{bc}) silently reformatted messy payload"
                                    )),
                                };
                            }
                            Ok(_) => {}
                        }
                    }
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

fn widen_token_gaps(parsed: &GrammarCstResult, src: &str) -> String {
    let mut out = String::with_capacity(src.len() + 32);
    let mut pos = 0usize;
    let mut widened = 0usize;
    for tok in &parsed.arena.tokens {
        let s = tok.text_start as usize;
        let e = s + tok.text_len as usize;
        if tok.text_len == 0 || e > src.len() || s < pos {
            continue;
        }
        let gap = &src[pos..s];
        if widened < 4 && gap == " " {
            out.push_str("   ");
            widened += 1;
        } else {
            out.push_str(gap);
        }
        out.push_str(&src[s..e]);
        pos = e;
    }
    if pos < src.len() {
        out.push_str(&src[pos..]);
    }
    out
}

/// Operator 3: Declaration-isolation monotonicity (`fmt(A + "\n\n" + B)` preserves isolated
/// `fmt(A)` and `fmt(B)` when neither declaration belongs to a compact `group` family).
///
/// When no pair of declarations parses on its own, the pairs are checked inside the header and
/// suffix of the corpus document that they come from.
#[expect(
    clippy::too_many_lines,
    reason = "checks both clean and interior-commented declaration isolation monotonicity"
)]
fn op_decl_isolation_monotonicity(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
    verify_kayo_parser: bool,
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::decl-isolation-monotonicity";
    let mut probes = 0usize;
    let mut parsed_any = false;
    let mut decls: Vec<String> = Vec::new();
    for &src in sources.iter().take(6) {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !parsed.is_ok() {
            continue;
        }
        parsed_any = true;
        let mut items = Vec::new();
        collect_top_decls(&parsed, parsed.arena.root, &mut items);
        for nid in items {
            let n = parsed.arena.node(nid);
            if n.has_comments() || n.full_len == 0 {
                continue;
            }
            let s = n.full_start as usize;
            let e = s + n.full_len as usize;
            let Some(slice) = src.get(s..e) else {
                continue;
            };
            let trimmed = slice.trim();
            if trimmed.is_empty() || trimmed.len() > 512 {
                continue;
            }
            // Skip group-directive declarations (e.g. `import`, `const`), which intentionally
            // collapse blank lines between adjacent members of the same group.
            if policy
                .prod_info_for(n.kind)
                .is_some_and(|(_, pf)| pf.group_mask != 0)
            {
                continue;
            }
            let p_single = parse_grammar_cst_with_runtime(rt, trimmed, false);
            if !p_single.is_ok() {
                continue;
            }
            if let Ok(det) = format_parsed_with_runtime(rt, policy, trimmed, &p_single, None, false) {
                decls.push(det.formatted);
                if decls.len() >= 4 {
                    break;
                }
            }
        }
        if decls.len() >= 4 {
            break;
        }
    }

    // Also synthesize one interior-commented variant of `decls[0]` (injecting a comment before an
    // interior `;` or `}` token inside a clean decl) so comment-induced cross-declaration state
    // leaks are caught without slicing comments from original file headers!
    if let (Some(lp), Some(first_decl)) = (detect_line_comment_prefix(rt), decls.first().cloned())
        && let Some(commented) = inject_interior_comment(rt, &first_decl, 0..first_decl.len(), lp)
    {
        let pc = parse_grammar_cst_with_runtime(rt, &commented, false);
        if pc.is_ok()
            && let Ok(det) = format_parsed_with_runtime(rt, policy, &commented, &pc, None, false)
        {
            // Insert at index 0 so the interior-commented decl is tested in position A
            // (before clean decl B) — catching forward cross-declaration state leaks!
            decls.insert(0, det.formatted);
        }
    }

    for i in 0..decls.len() {
        for j in (i + 1)..decls.len() {
            let a = decls[i].trim_end_matches('\n');
            let b = decls[j].trim_end_matches('\n');
            let combined = format!("{a}\n\n{b}\n");
            let parsed = parse_grammar_cst_with_runtime(rt, &combined, false);
            if !parsed.is_ok() {
                continue;
            }
            probes += 1;
            match verify_metamorphic_candidate(rt, policy, &combined, &parsed, verify_kayo_parser) {
                Err(err) => {
                    return MetamorphicOpResult {
                        id: ID,
                        probes,
                        not_applicable: false,
                        failure: Some(format!("combined decl pair ({i}, {j}) failed: {err}")),
                    };
                }
                Ok(det) => {
                    let expected_blank = format!("{a}\n\n{b}\n");
                    let expected_line = format!("{a}\n{b}\n");
                    if det.formatted != expected_blank && det.formatted != expected_line {
                        return MetamorphicOpResult {
                            id: ID,
                            probes,
                            not_applicable: false,
                            failure: Some(format!(
                                "declaration pair ({i}, {j}) broke isolation monotonicity"
                            )),
                        };
                    }
                }
            }
        }
    }

    let mut failure = None;
    if probes == 0 {
        (probes, failure) = headered_decl_isolation(rt, policy, sources, verify_kayo_parser);
    }
    MetamorphicOpResult {
        id: ID,
        probes,
        not_applicable: probes == 0 && parsed_any && !has_reachable_list(rt),
        failure,
    }
}

/// `src` with a line comment before the first `;` or `}` token of `span` that neither starts
/// `span` nor ends `src`.
fn inject_interior_comment(
    rt: &CompiledGrammarRuntime,
    src: &str,
    span: std::ops::Range<usize>,
    line_prefix: &str,
) -> Option<String> {
    let parsed = parse_grammar_cst_with_runtime(rt, src, false);
    if !parsed.is_ok() {
        return None;
    }
    parsed.arena.tokens.iter().find_map(|tok| {
        let s = tok.text_start as usize;
        let e = s + tok.text_len as usize;
        (s > span.start && e <= span.end && e < src.len() && matches!(src.get(s..e), Some(";" | "}"))).then(|| {
            format!(
                "{}\n{line_prefix} interior-isolation-probe\n{}",
                &src[..s],
                &src[s..]
            )
        })
    })
}

/// Whether the grammar has a separator-free recursive-list production reachable from its start
/// symbol.
fn has_reachable_list(rt: &CompiledGrammarRuntime) -> bool {
    let is_decl_list =
        |m: &GrammarProdMeta| m.is_recursive_list && m.default_sep.is_none();
    let cfg = &rt.table.cfg;
    if cfg.prods.len() != rt.prod_meta.len() {
        return rt.prod_meta.iter().any(is_decl_list);
    }
    let mut seen = std::collections::BTreeSet::from([0usize]);
    let mut pending = vec![0usize];
    while let Some(nt) = pending.pop() {
        for (prod, meta) in cfg.prods.iter().zip(rt.prod_meta.iter()) {
            if prod.lhs != nt {
                continue;
            }
            if is_decl_list(meta) {
                return true;
            }
            for sym in &prod.rhs {
                if let CfgSym::NonTerm(next) = sym
                    && seen.insert(*next)
                {
                    pending.push(*next);
                }
            }
        }
    }
    false
}

/// A separator-free declaration list of a document.
struct DeclList {
    /// Position among the lists of the same document node.
    ordinal: usize,
    nonterm: String,
    /// Kind and trimmed source span of each declaration, in order.
    items: Vec<(kayo_lang_core::lang::syntax_tree::SyntaxKind, std::ops::Range<usize>)>,
}

/// Lists directly under the outermost node of `cst` that has any, whose text is only
/// declarations and whitespace.
fn top_decl_lists(cst: &GrammarCstResult, src: &str) -> Vec<DeclList> {
    let child_nodes = |node: NodeId| {
        cst.arena
            .node_children(node)
            .iter()
            .filter_map(|el| el.as_node())
            .collect::<Vec<_>>()
    };
    let list_meta = |node: NodeId| {
        cst.prod_info(cst.arena.node(node).kind)
            .filter(|m| m.is_recursive_list)
    };
    let mut doc = cst.arena.root;
    let children = loop {
        let children = child_nodes(doc);
        match children.as_slice() {
            [only] if list_meta(*only).is_none() => doc = *only,
            _ => break children,
        }
    };
    let lists = children.into_iter().filter(|&n| list_meta(n).is_some());
    let mut out = Vec::new();
    for (ordinal, list) in lists.enumerate() {
        let Some(meta) = list_meta(list).filter(|m| m.default_sep.is_none()) else {
            continue;
        };
        let mut items = Vec::new();
        let mut pending = vec![list];
        while let Some(node) = pending.pop() {
            let continues = node == list
                || list_meta(node).is_some_and(|m| {
                    m.nonterm == meta.nonterm
                        || (m.ebnf_list == EbnfListKind::Many
                            && meta.ebnf_list == EbnfListKind::Many)
                });
            if continues {
                pending.extend(child_nodes(node).into_iter().rev());
                continue;
            }
            let n = cst.arena.node(node);
            let start = n.full_start as usize;
            let Some(text) = src.get(start..start + n.full_len as usize) else {
                continue;
            };
            let trimmed = text.trim();
            if !trimmed.is_empty() {
                let start = start + (text.len() - text.trim_start().len());
                items.push((n.kind, start..start + trimmed.len()));
            }
        }
        let n = cst.arena.node(list);
        let mut pos = n.full_start as usize;
        let end = pos + n.full_len as usize;
        let mut only_items = true;
        for (_, span) in &items {
            only_items &= src.get(pos..span.start).is_some_and(|gap| gap.trim().is_empty());
            pos = span.end;
        }
        if only_items && src.get(pos..end).is_some_and(|gap| gap.trim().is_empty()) {
            out.push(DeclList {
                ordinal,
                nonterm: meta.nonterm.clone(),
                items,
            });
        }
    }
    out
}

/// A declaration formatted as the only one of its document.
struct FramedDecl {
    text: String,
    /// Whitespace before the declaration on its first line, empty when other text precedes it.
    indent: String,
}

/// Whether `gap`, the text between two adjacent declarations, is a separation that leaks nothing
/// into either: `indent` is the indentation that the second one has in isolation.
fn is_isolated_gap(gap: &str, indent: &str) -> bool {
    match gap.strip_prefix('\n') {
        Some(rest) => rest.strip_prefix('\n').unwrap_or(rest) == indent,
        None => indent.is_empty() && matches!(gap, "" | " "),
    }
}

/// The part of a document around one declaration list.
#[derive(PartialEq, Eq)]
struct DeclFrame {
    prefix: String,
    suffix: String,
    ordinal: usize,
    nonterm: String,
}

impl DeclFrame {
    /// Document that holds only `decls` in the list, and the span of `decls` in it.
    fn document(&self, decls: &str) -> (String, std::ops::Range<usize>) {
        let mut doc = self.prefix.clone();
        if !doc.is_empty() {
            doc.push_str("\n\n");
        }
        let start = doc.len();
        doc.push_str(decls);
        let span = start..doc.len();
        doc.push('\n');
        doc.push_str(&self.suffix);
        (doc, span)
    }

    /// Spans of the declarations of the list in the document `src`.
    fn decl_spans(
        &self,
        rt: &CompiledGrammarRuntime,
        src: &str,
    ) -> Option<Vec<std::ops::Range<usize>>> {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !parsed.is_ok() {
            return None;
        }
        top_decl_lists(&parsed, src)
            .into_iter()
            .find(|l| l.ordinal == self.ordinal && l.nonterm == self.nonterm)
            .map(|l| l.items.into_iter().map(|(_, span)| span).collect())
    }

    /// Canonical form of the only declaration of the document `src`, whose CST is `parsed`.
    fn format_single(
        &self,
        rt: &CompiledGrammarRuntime,
        policy: &CompiledFormatPolicy,
        src: &str,
        parsed: &GrammarCstResult,
    ) -> Option<FramedDecl> {
        if !parsed.is_ok() {
            return None;
        }
        let formatted = format_parsed_with_runtime(rt, policy, src, parsed, None, false)
            .ok()?
            .formatted;
        let spans = self.decl_spans(rt, &formatted)?;
        let [span] = spans.as_slice() else {
            return None;
        };
        let line = formatted[..span.start].rfind('\n').map_or(0, |at| at + 1);
        let lead = &formatted[line..span.start];
        let indented = lead.bytes().all(|b| matches!(b, b' ' | b'\t'));
        Some(FramedDecl {
            text: formatted[span.clone()].to_owned(),
            indent: if indented { lead } else { "" }.to_owned(),
        })
    }
}

/// Collect up to 4 canonical declarations for each comment-free frame of `sources`, each formatted
/// as the only declaration of its frame.
fn collect_framed_decls(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
) -> Vec<(DeclFrame, Vec<FramedDecl>)> {
    let mut frames: Vec<(DeclFrame, Vec<FramedDecl>)> = Vec::new();
    for &src in sources.iter().take(12) {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !parsed.is_ok() {
            continue;
        }
        for list in top_decl_lists(&parsed, src) {
            let (Some((_, first)), Some((_, last))) = (list.items.first(), list.items.last())
            else {
                continue;
            };
            let frame = DeclFrame {
                prefix: src[..first.start].trim_end().to_owned(),
                suffix: src[last.end..].trim_start().to_owned(),
                ordinal: list.ordinal,
                nonterm: list.nonterm,
            };
            let index = frames
                .iter()
                .position(|(known, _)| *known == frame)
                .unwrap_or_else(|| {
                    frames.push((frame, Vec::new()));
                    frames.len() - 1
                });
            let (frame, decls) = &mut frames[index];
            for (kind, span) in list.items {
                if decls.len() >= 4 {
                    break;
                }
                let grouped = policy
                    .prod_info_for(kind)
                    .is_some_and(|(_, pf)| pf.group_mask != 0);
                if grouped || span.len() > 512 {
                    continue;
                }
                let (doc, _) = frame.document(&src[span]);
                let single = parse_grammar_cst_with_runtime(rt, &doc, false);
                if !single.is_ok() || single.arena.node(single.arena.root).has_comments() {
                    continue;
                }
                decls.extend(frame.format_single(rt, policy, &doc, &single));
            }
        }
    }
    frames
}

/// Check declaration isolation on pairs of declarations inside the frame of their document.
fn headered_decl_isolation(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
    verify_kayo_parser: bool,
) -> (usize, Option<String>) {
    let mut probes = 0usize;
    let line_prefix = detect_line_comment_prefix(rt);
    for (frame, mut decls) in collect_framed_decls(rt, policy, sources) {
        let commented = line_prefix.and_then(|lp| {
            decls.iter().find_map(|decl| {
                let (doc, span) = frame.document(&decl.text);
                let doc = inject_interior_comment(rt, &doc, span, lp)?;
                let parsed = parse_grammar_cst_with_runtime(rt, &doc, false);
                frame.format_single(rt, policy, &doc, &parsed)
            })
        });
        if let Some(commented) = commented {
            decls.insert(0, commented);
        }
        for (i, a) in decls.iter().enumerate() {
            for (j, b) in decls.iter().enumerate().skip(i + 1) {
                let (combined, _) = frame.document(&format!("{}\n\n{}", a.text, b.text));
                let parsed = parse_grammar_cst_with_runtime(rt, &combined, false);
                if !parsed.is_ok() {
                    continue;
                }
                probes += 1;
                let det = match verify_metamorphic_candidate(
                    rt,
                    policy,
                    &combined,
                    &parsed,
                    verify_kayo_parser,
                ) {
                    Ok(det) => det,
                    Err(err) => {
                        let detail = format!("headered decl pair ({i}, {j}) failed: {err}");
                        return (probes, Some(detail));
                    }
                };
                let isolated = frame
                    .decl_spans(rt, &det.formatted)
                    .is_some_and(|spans| match spans.as_slice() {
                        [fa, fb] => {
                            det.formatted[fa.clone()] == *a.text
                                && det.formatted[fb.clone()] == *b.text
                                && is_isolated_gap(&det.formatted[fa.end..fb.start], &b.indent)
                        }
                        _ => false,
                    });
                if !isolated {
                    let detail =
                        format!("headered declaration pair ({i}, {j}) broke isolation monotonicity");
                    return (probes, Some(detail));
                }
            }
        }
    }
    (probes, None)
}

fn collect_top_decls(cst: &GrammarCstResult, node: NodeId, out: &mut Vec<NodeId>) {
    for &el in cst.arena.node_children(node) {
        if let Some(child) = el.as_node() {
            let cn = cst.arena.node(child);
            let is_wrapper = cst.prod_info(cn.kind).is_some_and(|m| {
                m.is_recursive_list
                    || (node == cst.arena.root
                        && cn.child_len <= 2
                        && cst.arena.node_children(child).iter().any(|&gc| {
                            gc.as_node().is_some_and(|gcn| {
                                cst.prod_info(cst.arena.node(gcn).kind)
                                    .is_some_and(|gm| gm.is_recursive_list)
                            })
                        }))
            });
            if is_wrapper {
                collect_top_decls(cst, child, out);
            } else if cn.full_len > 0 {
                out.push(child);
            }
        }
    }
}

fn build_parent_kind_map(arena: &kayo_lang_core::lang::syntax_tree::SyntaxArena) -> Vec<u16> {
    let mut parent_kind = vec![0u16; arena.nodes.len()];
    for (p_idx, p_node) in arena.nodes.iter().enumerate() {
        let pid = NodeId(u32::try_from(p_idx).unwrap_or(0));
        for &ch in arena.node_children(pid) {
            if let Some(cid) = ch.as_node() {
                let c_idx = cid.0 as usize;
                if c_idx < parent_kind.len() {
                    parent_kind[c_idx] = p_node.kind.0;
                }
            }
        }
    }
    parent_kind
}

fn find_steerable_break_point(
    parsed: &GrammarCstResult,
    src: &str,
    first_tok: kayo_lang_core::lang::syntax_tree::TokenId,
    last_tok: kayo_lang_core::lang::syntax_tree::TokenId,
    sep: &str,
) -> Option<(bool, usize, Option<String>)> {
    for tid_u32 in first_tok.0..=last_tok.0 {
        let tid = kayo_lang_core::lang::syntax_tree::TokenId(tid_u32);
        if parsed.arena.token_text(tid) == sep {
            let t = parsed.arena.token(tid);
            let pos = (t.text_start + t.text_len) as usize;
            if pos < src.len() && src.is_char_boundary(pos) {
                return Some((false, pos, None));
            }
        }
    }
    // Cardinality-1 delimited probe: break right after immediately preceding open delim!
    let prev_idx = first_tok.0.checked_sub(1)?;
    let open_tid = kayo_lang_core::lang::syntax_tree::TokenId(prev_idx);
    if !matches!(parsed.arena.token_text(open_tid), "(" | "[" | "{" | "<") {
        return None;
    }
    let ot = parsed.arena.token(open_tid);
    let pos = (ot.text_start + ot.text_len) as usize;
    if pos >= src.len() || !src.is_char_boundary(pos) {
        return None;
    }
    let head = prev_idx
        .checked_sub(1)
        .map_or("", |hi| {
            parsed
                .arena
                .token_text(kayo_lang_core::lang::syntax_tree::TokenId(hi))
        })
        .to_owned();
    Some((true, pos, Some(head)))
}

/// Operator 5 (upgraded in `FMT-29a`): All-Steerable-List Multiline Sweep — discovers every
/// distinct `(parent_kind, list_kind, is_single_elem)` across corpus sources, forces BOTH
/// multi-element lists (breaking after `sep`) AND 1-element delimited lists (breaking right after
/// `open_delim` `(`/`[`/`{`/`<`, catching `Option::Some(x,)`, `assert(cond,)`, `Bytes::take(n,)`)
/// multi-line, and runs the full oracle (including `parse_program` + `canon_surface` for
/// `kayo-lang`!).
fn op_steerable_multiline_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
    verify_kayo_parser: bool,
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::steerable-multiline-sweep";
    let mut probes = 0usize;
    let mut parsed_any = false;
    let mut seen_contexts: std::collections::BTreeSet<(u16, u16, bool)> =
        std::collections::BTreeSet::new();
    let mut seen_single_heads: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();

    for &src in sources {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !parsed.is_ok() {
            continue;
        }
        parsed_any = true;
        let parent_kind = build_parent_kind_map(&parsed.arena);

        for (nid_idx, nd) in parsed.arena.nodes.iter().enumerate() {
            let Some((_, pf)) = policy.prod_info_for(nd.kind) else {
                continue;
            };
            if (pf.flags & PF_MAYBE_STEERABLE) == 0
                || nd.has_any_newline()
                || nd.full_len == 0
            {
                continue;
            }
            let nid = NodeId(u32::try_from(nid_idx).unwrap_or(0));
            let (Some(first_tok), Some(last_tok)) =
                (parsed.arena.first_token(nid), parsed.arena.last_token(nid))
            else {
                continue;
            };
            let sep = pf.sep_str.as_deref().unwrap_or(",");
            let Some((is_single, break_pos, single_head)) =
                find_steerable_break_point(&parsed, src, first_tok, last_tok, sep)
            else {
                continue;
            };

            let ctx_key = (parent_kind[nid_idx], nd.kind.0, is_single);
            let new_ctx = !seen_contexts.contains(&ctx_key);
            let new_head = single_head.as_ref().is_some_and(|h| {
                !h.is_empty() && seen_single_heads.len() < 16 && !seen_single_heads.contains(h)
            });
            // Uncapped across all distinct `(parent_kind, list_kind, is_single)` contexts
            // (`FMT-30b`), with `new_head` separately bounded to 16 extra probes!
            if !new_ctx && !new_head {
                continue;
            }

            let mut candidate = String::with_capacity(src.len() + 2);
            candidate.push_str(&src[..break_pos]);
            candidate.push('\n');
            candidate.push_str(&src[break_pos..]);
            let p_cand = parse_grammar_cst_with_runtime(rt, &candidate, false);
            if !p_cand.is_ok() {
                continue;
            }
            seen_contexts.insert(ctx_key);
            if let Some(h) = single_head
                && !h.is_empty()
            {
                seen_single_heads.insert(h);
            }
            probes += 1;
            if let Err(err) =
                verify_metamorphic_candidate(rt, policy, &candidate, &p_cand, verify_kayo_parser)
            {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!(
                        "multiline steerable `{}` (single_elem={is_single}) failed oracle: {err}",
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

/// Operator 4: `format_range` boundary sweep over valid, `fmt: off`, and broken inputs.
#[expect(
    clippy::too_many_lines,
    reason = "sweeps range bounds, canonical full-range parity, fmt-off protection, and broken files"
)]
fn op_format_range_boundary_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::format-range-boundary-sweep";
    let mut probes = 0usize;
    let line_prefix = detect_line_comment_prefix(rt);

    for &src in sources.iter().take(4) {
        if let Ok(det) = format_parsed_with_runtime(rt, policy, src, &parse_grammar_cst_with_runtime(rt, src, false), None, false) {
            let canon = det.formatted;
            let p_canon = parse_grammar_cst_with_runtime(rt, &canon, false);
            probes += 1;
            if let Some(edit) = format_range_from_parsed(rt, policy, &canon, &p_canon, 0, canon.len())
            {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!(
                        "format_range(0..len) disagreed with full-file canonical format: {edit:?}"
                    )),
                };
            }
        }
        let mut cases: Vec<(&str, String, bool)> = vec![("valid", src.to_owned(), true)];
        let perturbed = src.replace("  ", "   ").replace(" = ", "   =   ");
        if perturbed != src {
            cases.push(("perturbed", perturbed, true));
        }
        let half = src.len() / 2;
        let cut = (0..=half)
            .rev()
            .find(|&i| src.is_char_boundary(i))
            .unwrap_or(0);
        if cut > 0 {
            cases.push(("truncated", src[..cut].to_owned(), false));
        }
        if let Some(lp) = line_prefix {
            cases.push((
                "with-fmt-off",
                format!("{lp} kayo-fmt: off\n{src}\n{lp} kayo-fmt: on\n"),
                true,
            ));
        }

        for (label, text, expect_valid) in cases {
            let parsed = parse_grammar_cst_with_runtime(rt, &text, false);
            let mid = (0..=(text.len() / 2))
                .rev()
                .find(|&i| text.is_char_boundary(i))
                .unwrap_or(0);
            let ranges = [
                (0usize, 0usize),
                (0, mid),
                (mid, text.len()),
                (0, text.len()),
                (mid, mid),
                (text.len(), text.len()),
            ];
            for (rs, re) in ranges {
                probes += 1;
                if let Some((s, e, repl)) =
                    format_range_from_parsed(rt, policy, &text, &parsed, rs, re)
                {
                    if s > e || e > text.len() || !text.is_char_boundary(s) || !text.is_char_boundary(e)
                    {
                        return MetamorphicOpResult {
                            id: ID,
                            probes,
                            not_applicable: false,
                            failure: Some(format!(
                                "invalid edit span ({s}..{e}) for len {} in `{label}`",
                                text.len()
                            )),
                        };
                    }
                    if label == "with-fmt-off" {
                        return MetamorphicOpResult {
                            id: ID,
                            probes,
                            not_applicable: false,
                            failure: Some(
                                "format_range modified content inside `kayo-fmt: off` region"
                                    .to_owned(),
                            ),
                        };
                    }
                    if expect_valid && parsed.is_ok() {
                        let mut edited = String::with_capacity(text.len() + repl.len());
                        edited.push_str(&text[..s]);
                        edited.push_str(&repl);
                        edited.push_str(&text[e..]);
                        let after = parse_grammar_cst_with_runtime(rt, &edited, false);
                        if !after.is_ok() {
                            return MetamorphicOpResult {
                                id: ID,
                                probes,
                                not_applicable: false,
                                failure: Some(format!(
                                    "format_range edit broke valid parse in `{label}`"
                                )),
                            };
                        }
                        if let Err(err) = check_comment_attachment_fidelity_arena(
                            &parsed.arena,
                            &after.arena,
                            policy.separators(),
                        ) {
                            return MetamorphicOpResult {
                                id: ID,
                                probes,
                                not_applicable: false,
                                failure: Some(format!(
                                    "format_range broke comment fidelity in `{label}`: {err}"
                                )),
                            };
                        }
                    }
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

/// Operator 6: Adversarial non-C synthetic DSL suite (`#`/`--` comments, `{- -}` non-C block
/// comments, `|`/`:`/`.` separators, 3-token `FloatLit` + `<->` literal merge hazards, non-C
/// production names, nested same-delimiter productions). Grammars are compiled once via
/// `OnceLock` (`FMT-29c`/`FMT-29e`).
#[expect(clippy::too_many_lines, reason = "exercises four distinct synthetic non-C grammars end-to-end")]
fn op_adversarial_non_c_synthetic_suite() -> MetamorphicOpResult {
    const ID: &str = "metamorphic::adversarial-non-c-dsls";
    type SyntheticEntry = (&'static str, kayo_lang_core::lang::core_ir::CoreGrammar, &'static str);
    static SYNTHETIC_GRAMMARS: OnceLock<Result<Vec<SyntheticEntry>, String>> = OnceLock::new();

    let compiled_entries = SYNTHETIC_GRAMMARS.get_or_init(|| {
        let specs: &[(&str, &str, &str, &str)] = &[
            (
                "hash-pipe-dsl",
                r##"
enum Row { Pair(Str, Str) }
enum RowSeq { One(Row), More(Row, RowSeq) }
enum Sheet { Rows(RowSeq) }
tokens PipeLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] HashComment = "#[^\n]*",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
    Num: Str = "[0-9]+",
}
grammar PipeLang: PipeLex <-> Sheet {
    Sheet -> Sheet {
        rs:RowSeq <-> Sheet::Rows(rs);
    }
    RowSeq -> RowSeq {
        r:Row <-> RowSeq::One(r);
        r:Row "|" rest:RowSeq <-> RowSeq::More(r, rest);
    }
    Row -> Row {
        Ident(k) ":" Num(v) <-> Row::Pair(k, v);
    }
    format {
        tight_before ":";
        space_after ":";
        steerable(no_trailing_sep) RowSeq;
    }
}
"##,
                "PipeLang",
                "# header comment\na : 1 | b : 2\n# trailing eof\n",
            ),
            (
                "dash-dot-nested-dsl",
                r#"
enum DExpr { Atom(Str), Wrap(DExpr), Dot(DExpr, Str) }
tokens DotLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] DashComment = "--[^\n]*",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
grammar DotLang: DotLex <-> DExpr {
    Ident(x) <-> DExpr::Atom(x);
    "(" inner:DExpr ")" <-> DExpr::Wrap(inner);
    lhs:DExpr "." Ident(rhs) <-> DExpr::Dot(lhs, rhs);
    format {
        tight_around ".";
        tight_inside "(" ")";
    }
}
"#,
                "DotLang",
                "-- nested same-delimiter check\n( ( foo . bar ) . baz )\n",
            ),
            (
                "ocaml-comment-and-3tok-float-merge-dsl",
                r#"
enum OExpr { Num(Str), Flt(Str), Star(OExpr), Wrap(OExpr), Dot(OExpr, OExpr) }
tokens OLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] BlockComment = "\(\*([^*]|\*[^)])*\*\)",
    FloatLit: Str = "[0-9]+\.[0-9]+",
    IntLit: Str = "[0-9]+",
}
grammar OLang: OLex <-> OExpr {
    IntLit(n) <-> OExpr::Num(n);
    FloatLit(f) <-> OExpr::Flt(f);
    "*" e:OExpr <-> OExpr::Star(e);
    "(" e:OExpr ")" <-> OExpr::Wrap(e);
    a:OExpr "." b:OExpr <-> OExpr::Dot(a, b);
    format {
        tight_around ".";
        tight_after "*";
        tight_inside "(" ")";
    }
}
"#,
                "OLang",
                // Exercises BOTH `(*` comment-opener AND `0. 1` (adjacent `0.` + spaced `1`) 3-token merge!
                "(* ocaml block *) ( * 1. 0. 2 )\n",
            ),
            (
                "haskell-comment-and-3tok-lit-merge-dsl",
                r#"
enum HExpr { Var(Str), Neg(HExpr), Angle(HExpr), Bi(HExpr, HExpr) }
tokens HLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] CurlComment = "\{-([^-]|-[^}])*\-\}",
    Ident: Str = "[a-z]+",
}
grammar HLang: HLex <-> HExpr {
    Ident(x) <-> HExpr::Var(x);
    "-" e:HExpr <-> HExpr::Neg(e);
    "<" e:HExpr ">" <-> HExpr::Angle(e);
    a:HExpr "<->" b:HExpr <-> HExpr::Bi(a, b);
    format {
        tight_after "-";
        tight_inside "<" ">";
    }
}
"#,
                "HLang",
                // Exercises `{- -}` non-C block comment (no `*`, no `block` in name) + `<` + `-` + `>` 3-token literal merge!
                "{- haskell\nblock -} < - a > <-> b\n",
            ),
            (
                "whitespace-prefixed-comment-dsl",
                r#"
enum WItem { Id(Str) }
enum WProg { Block(List<WItem>) }
tokens WLex {
    #[skip] Nl = "[\r\n]+",
    #[skip] SpHash = " #[^\n]*",
    #[skip] Sp = "[ \t]+",
    Ident: Str = "[a-z]+",
}
grammar WLang: WLex <-> WProg {
    WProg -> WProg {
        "{" xs:WItem+ "}" <-> WProg::Block(xs);
    }
    WItem -> WItem {
        Ident(x) <-> WItem::Id(x);
    }
    format {
        block WProg::Block;
        line WProg::Block.xs;
    }
}
"#,
                "WLang",
                // Exercises whitespace-prefixed `#[skip] SpHash = " #[^\n]*"` both inline and on own line INSIDE an indented block (`ind = 1`).
                "{\nfoo # keep inline\n # keep own\nbar\n}\n",
            ),
            (
                "ws-overlapping-comment-dsl",
                r#"
enum OItem { Id(Str) }
enum OProg { Items(List<OItem>) }
tokens OOverlapLex {
    #[skip] Nl = "[\r\n]+",
    #[skip] OptSpHash = " ?#[^\n]*",
    #[skip] Sp = "[ \t]+",
    Ident: Str = "[a-z]+",
}
grammar OOverlapLang: OOverlapLex <-> OProg {
    OProg -> OProg {
        xs:OItem+ <-> OProg::Items(xs);
    }
    OItem -> OItem {
        Ident(x) <-> OItem::Id(x);
    }
    format {
        line OProg::Items.xs;
    }
}
"#,
                "OOverlapLang",
                // Exercises `ws_skips` vs `comment_skips` longest-match parity on BOTH own-line
                // (`"   # keep"`) AND trailing (`"foo#trailing"`, `"bar  # two spaces"`) comments.
                "   # keep\nfoo#trailing\n  # second\nbar  # two spaces\n",
            ),
            (
                "opt-space-comment-dsl",
                r#"
enum OptItem { Id(Str) }
enum OptProg { Items(List<OptItem>) }
tokens OptLex {
    #[skip] Sp = "[ \t]+",
    #[skip] Nl = "[\r\n]+",
    #[skip] OptCmt = " (#[^\n]*)?",
    Ident: Str = "[a-z]+",
}
grammar OptSpaceLang: OptLex <-> OptProg {
    OptProg -> OptProg {
        xs:OptItem+ <-> OptProg::Items(xs);
    }
    OptItem -> OptItem {
        Ident(x) <-> OptItem::Id(x);
    }
    format {
        line OptProg::Items.xs;
    }
}
"#,
                "OptSpaceLang",
                // Exercises pure-whitespace tie-break (`" "` between `a` and `b` must NOT become
                // `LineComment(" ")`) alongside real `" # hello"` comments.
                "a b\n # hello\nc\n",
            ),
            (
                "newline-ws-overlapping-comment-dsl",
                r#"
enum NlItem { Id(Str) }
enum NlProg { Items(List<NlItem>) }
tokens NlLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] OptSpHash = " ?#[^\n]*",
    Ident: Str = "[a-z]+",
}
grammar NlOverlapLang: NlLex <-> NlProg {
    NlProg -> NlProg {
        xs:NlItem+ <-> NlProg::Items(xs);
    }
    NlItem -> NlItem {
        Ident(x) <-> NlItem::Id(x);
    }
    format {
        line NlProg::Items.xs;
    }
}
"#,
                "NlOverlapLang",
                // Exercises newline/tab-spanning `Ws = "[ \t\r\n]+"` starting on bytes outside
                // `comment_start_bytes` (`\n` and `\t` before `" #"`).
                "a\n # hello\nb\t # tab\nc\n",
            ),
            (
                "combined-ws-or-comment-dsl",
                r#"
enum CombItem { Id(Str) }
enum CombProg { Items(List<CombItem>) }
tokens CombLex {
    #[skip] Nl = "[\r\n]+",
    #[skip] WsOrCmt = "[ \t]+(#[^\n]*)?",
    #[skip] Block = "/\\*[^*]*\\*/",
    Ident: Str = "[a-z]+",
}
grammar CombSkipLang: CombLex <-> CombProg {
    CombProg -> CombProg {
        xs:CombItem+ <-> CombProg::Items(xs);
    }
    CombItem -> CombItem {
        Ident(x) <-> CombItem::Id(x);
    }
    format {
        line CombProg::Items.xs;
    }
}
"#,
                "CombSkipLang",
                // Exercises pure-ASCII-whitespace matches winning `comment_m > ws_m` (0) under
                // `WsOrCmt = "[ \t]+(#[^\n]*)?"` without ever becoming `LineComment(" ")`, plus
                // inline `/* kayo-fmt: off */ ... /* kayo-fmt: on */` before a ws-prefixed comment.
                "a b\n # keep\n/* kayo-fmt: off */ c /* kayo-fmt: on */ # after\nd\n",
            ),
            (
                "bare-cr-and-trailing-sep-eof-blank-dsl",
                r#"
enum BItem { Id(Str) }
enum BList { Arr(List<BItem>) }
tokens BLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\r\n]*",
    Ident: Str = "[a-z]+",
}
grammar BLang: BLex <-> BList {
    BList -> BList {
        "[" xs:{BItem ","?}+ "]" <-> BList::Arr(xs);
    }
    BItem -> BItem {
        Ident(x) <-> BItem::Id(x);
    }
    format {
        tight_before ",";
        tight_inside "[" "]";
        steerable BList::Arr.xs;
    }
}
"#,
                "BLang",
                // Compound 2-axis probe: bare `\r` line endings + trailing separator + EOF blank lines!
                "[\r a , // keep bare cr\rb , \r]\r\n\r\n",
            ),
            (
                "fmt-on-doc-and-block-close-dsl",
                r#"
enum DStmt { Val(Str) }
enum DDecl { Fn(Str, List<DStmt>) }
enum DProg { Decls(List<DDecl>) }
tokens DLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Ident: Str = "[a-z]+",
}
grammar DLang: DLex <-> DProg {
    DProg -> DProg {
        ds:DDecl+ <-> DProg::Decls(ds);
    }
    DDecl -> DDecl {
        "fn" Ident(name) "(" ")" "{" body:DStmt+ "}" <-> DDecl::Fn(name, body);
    }
    DStmt -> DStmt {
        Ident(x) ";" <-> DStmt::Val(x);
    }
    format {
        blank_line DProg::Decls.ds;
        block DDecl::Fn;
        line DDecl::Fn.body;
        tight_before ";";
        tight_before "(";
        tight_inside "(" ")";
    }
}
"#,
                "DLang",
                // Compound 2-axis probe: `fmt: on` immediately before doc comment AND immediately before `}`!
                "// kayo-fmt: off\nfn a(){x;}\n// kayo-fmt: on\n// doc stays attached\nfn b() {\n// kayo-fmt: off\ny;\n// kayo-fmt: on\n}\n",
            ),
        ];

        let mut out = Vec::with_capacity(specs.len());
        for &(label, spec_src, grammar_name, sample_input) in specs {
            let parsed_prog = kayo_lang_core::lang::parser::parse_program(spec_src)
                .map_err(|e| format!("synthetic DSL `{label}` failed to parse: {e}"))?;
            let compiled = kayo_lang_core::lang::check::check_and_elaborate(&parsed_prog)
                .map_err(|e| format!("synthetic DSL `{label}` failed to elaborate: {e}"))?;
            let g = compiled
                .grammars
                .iter()
                .find(|g| g.name == grammar_name)
                .cloned()
                .ok_or_else(|| format!("grammar `{grammar_name}` missing in `{label}`"))?;
            out.push((label, g, sample_input));
        }
        Ok(out)
    });

    let entries = match compiled_entries {
        Ok(v) => v,
        Err(err) => {
            return MetamorphicOpResult {
                id: ID,
                probes: 1,
                not_applicable: false,
                failure: Some(err.clone()),
            };
        }
    };

    let mut probes = 0usize;
    for (label, g, sample_input) in entries {
        probes += 1;
        let formatted = match format_grammar_source(g, sample_input) {
            Ok(f) => f,
            Err(e) => {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!("synthetic DSL `{label}` format failed: {e}")),
                };
            }
        };
        if *label == "fmt-on-doc-and-block-close-dsl" {
            if !formatted.contains("// kayo-fmt: on\n\n// doc stays attached\nfn b()") {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!(
                        "synthetic DSL `{label}` detached doc comment after `kayo-fmt: on`:\n{formatted}"
                    )),
                };
            }
            if formatted.contains("// kayo-fmt: on\n\n}") {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!(
                        "synthetic DSL `{label}` injected blank line before `}}` after `kayo-fmt: on`:\n{formatted}"
                    )),
                };
            }
        }
        // Resilient & range formatting + lint parity must also succeed cleanly on non-C DSLs.
        let rt = g.runtime_cache.runtime(g);
        let policy = super::generic::cached_format_policy_for(g);
        let p_fmt = parse_grammar_cst_with_runtime(&rt, &formatted, false);
        let fast_lints = lint_arena_smashed_lines(&rt, &p_fmt, &policy, &formatted);
        let (_, _, full_lints) = format_grammar_cst_once(&rt, &p_fmt, &policy, &formatted, None, false);
        if fast_lints != full_lints {
            return MetamorphicOpResult {
                id: ID,
                probes,
                not_applicable: false,
                failure: Some(format!("synthetic DSL `{label}` lint parity drifted")),
            };
        }
        let cut = sample_input.len() / 2;
        let cut = (0..=cut)
            .rev()
            .find(|&i| sample_input.is_char_boundary(i))
            .unwrap_or(0);
        let r1 = format_grammar_resilient(g, &sample_input[..cut]);
        let r2 = format_grammar_resilient(g, &r1.formatted);
        if r1.formatted != r2.formatted {
            return MetamorphicOpResult {
                id: ID,
                probes,
                not_applicable: false,
                failure: Some(format!(
                    "synthetic DSL `{label}` resilient formatter not idempotent"
                )),
            };
        }
        match format_grammar_range(g, &formatted, 0, formatted.len()) {
            Ok(None) => {}
            Ok(Some(edit)) => {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!(
                        "synthetic DSL `{label}` format_grammar_range(0..len) disagreed with full format: {edit:?}"
                    )),
                };
            }
            Err(err) => {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    not_applicable: false,
                    failure: Some(format!(
                        "synthetic DSL `{label}` format_grammar_range failed: {err}"
                    )),
                };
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

#[cfg(test)]
mod tests {
    use super::*;

    fn op(probes: usize, failure: Option<&str>) -> MetamorphicOpResult {
        MetamorphicOpResult {
            id: "metamorphic::test-op",
            probes,
            not_applicable: false,
            failure: failure.map(str::to_owned),
        }
    }

    #[test]
    fn zero_probe_operator_and_empty_suite_are_inconclusive() {
        assert_eq!(op(0, None).verdict(), MetamorphicVerdict::Inconclusive);
        assert_eq!(op(1, None).verdict(), MetamorphicVerdict::Pass);
        assert_eq!(op(0, Some("bad")).verdict(), MetamorphicVerdict::Fail);

        let empty = MetamorphicSuiteResult::default();
        assert_eq!(empty.verdict(), MetamorphicVerdict::Inconclusive);

        let mut suite = MetamorphicSuiteResult {
            results: vec![op(3, None), op(0, None)],
        };
        assert_eq!((suite.passed(), suite.total()), (1, 2));
        assert_eq!(suite.verdict(), MetamorphicVerdict::Inconclusive);
        assert_eq!(
            suite.inconclusive(),
            ["metamorphic::test-op: inconclusive: 0 probes evaluated"]
        );
        suite.results.push(op(2, Some("bad")));
        assert_eq!(suite.verdict(), MetamorphicVerdict::Fail);
        suite.results.truncate(1);
        assert_eq!(suite.verdict(), MetamorphicVerdict::Pass);
        assert!(suite.failures().is_empty() && suite.inconclusive().is_empty());

        let na = MetamorphicOpResult {
            id: "metamorphic::na-op",
            probes: 0,
            not_applicable: true,
            failure: None,
        };
        assert_eq!(na.verdict(), MetamorphicVerdict::NotApplicable);
        let na_only = MetamorphicSuiteResult { results: vec![na.clone()] };
        assert_eq!(na_only.total(), 0);
        assert_eq!(na_only.verdict(), MetamorphicVerdict::Inconclusive);
        let mixed = MetamorphicSuiteResult { results: vec![op(2, None), na] };
        assert_eq!((mixed.passed(), mixed.total()), (1, 1));
        assert_eq!(mixed.verdict(), MetamorphicVerdict::Pass);
        assert!(mixed.inconclusive().is_empty());
    }

    #[test]
    fn suite_without_usable_corpus_sources_does_not_pass() {
        for corpus in [Vec::new(), vec![" \n".to_owned()], vec!["}{".to_owned()]] {
            let suite = crate::run_kayo_metamorphic_suite(&corpus);
            assert_ne!(suite.verdict(), MetamorphicVerdict::Pass, "{corpus:?}");
            assert!(suite.passed() < suite.total(), "{corpus:?}: {suite:?}");
            for id in [
                "metamorphic::trivia-product-injection",
                "metamorphic::decl-isolation-monotonicity",
                "metamorphic::steerable-multiline-sweep",
            ] {
                let r = suite.results.iter().find(|r| r.id == id).expect("operator");
                assert_eq!(r.verdict(), MetamorphicVerdict::Inconclusive, "{r:?}");
                assert!(suite.inconclusive().iter().any(|f| f.starts_with(id)));
            }
        }
    }

    fn isolation(spec: &str, sources: &[&str]) -> MetamorphicOpResult {
        let core = kayo_lang_core::lang::elaborate_spec(spec).expect("grammar");
        let g = &core.grammars[0];
        let rt = g.runtime_cache.runtime(g);
        let policy = crate::generic::cached_format_policy_for(g);
        op_decl_isolation_monotonicity(&rt, &policy, sources, false)
    }

    const HEADERED: &str = r#"
enum Doc { Doc(List<Str>, List<Item>) }
enum Item { Item(Str, List<Str>) }
tokens HLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Ident: Str = "[a-z]+",
}
grammar Headered: HLex <-> Doc {
    Doc { "[" attrs:{Ident ","}* "]" items:Item+ SUFFIX <-> Doc::Doc(attrs, items); }
    Item { "item" Ident(n) "{" xs:{Ident ","}* "}" <-> Item::Item(n, xs); }
    format { blank_line Doc::Doc.items; }
}
"#;

    #[test]
    fn headered_declarations_are_checked_inside_their_document() {
        for (suffix, tail) in [("", ""), ("\"end\"", "end")] {
            let spec = HEADERED.replace("SUFFIX", suffix);
            let pair = format!("[x,y]item a{{p,q}}\n item b{{}}{tail}");
            let r = isolation(&spec, &[&pair]);
            assert_eq!((r.probes, r.not_applicable), (3, false), "{r:?}");
            assert_eq!(r.failure, None);

            let one = format!("[]item a{{}} {tail}");
            let other = format!("[]\nitem b{{}} {tail}");
            let r = isolation(&spec, &[&one, &other]);
            assert_eq!((r.probes, r.failure), (3, None));

            let commented = format!("// header\n{pair}");
            let r = isolation(&spec, &[&commented]);
            assert_eq!(r.verdict(), MetamorphicVerdict::Inconclusive, "{r:?}");
        }
    }

    #[test]
    fn header_only_probes_compare_the_commented_declaration() {
        let spec = HEADERED.replace("SUFFIX", "");
        let core = kayo_lang_core::lang::elaborate_spec(&spec).expect("grammar");
        let g = &core.grammars[0];
        let rt = g.runtime_cache.runtime(g);
        let policy = crate::generic::cached_format_policy_for(g);
        let frames = collect_framed_decls(&rt, &policy, &["[x] item a{p} item b{}"]);
        let [(frame, decls)] = frames.as_slice() else {
            panic!("one frame");
        };
        assert_eq!((frame.prefix.as_str(), decls.len()), ("[x]", 2));
        let (doc, span) = frame.document(&decls[0].text);
        let doc = inject_interior_comment(&rt, &doc, span, "//").expect("closing brace");
        let parsed = parse_grammar_cst_with_runtime(&rt, &doc, false);
        let commented = frame
            .format_single(&rt, &policy, &doc, &parsed)
            .expect("formatted")
            .text;
        assert!(commented.starts_with("item a"), "{commented}");
        assert!(commented.contains("// interior-isolation-probe"), "{commented}");
    }

    #[test]
    fn leaked_whitespace_between_declarations_is_rejected() {
        for gap in ["", " ", "\n", "\n\n"] {
            assert!(is_isolated_gap(gap, ""), "{gap:?}");
        }
        for gap in ["\n    ", "\n\n    "] {
            assert!(is_isolated_gap(gap, "    "), "{gap:?}");
        }
        for gap in ["\n\n    ", "\n ", "  \n\n", " \n", "\t", "  ", "\n\n\n", "\n \n"] {
            assert!(!is_isolated_gap(gap, ""), "{gap:?}");
        }
        for gap in ["", " ", "    ", "\n\n", "\n  ", "\n\n        ", "  \n\n    "] {
            assert!(!is_isolated_gap(gap, "    "), "{gap:?}");
        }
    }

    #[test]
    fn indented_declarations_keep_their_isolated_indentation() {
        let spec = r#"
enum Doc { Doc(Str, List<Item>) }
enum Item { Item(Str, List<Str>) }
tokens HLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Ident: Str = "[a-z]+",
}
grammar Nested: HLex <-> Doc {
    Doc { "module" Ident(n) "{" items:Item+ "}" <-> Doc::Doc(n, items); }
    Item { "item" Ident(n) "{" xs:{Ident ","}* "}" <-> Item::Item(n, xs); }
    format { blank_line Doc::Doc.items; }
}
"#;
        let src = "module m { item a{p} item b{} }";
        let core = kayo_lang_core::lang::elaborate_spec(spec).expect("grammar");
        let g = &core.grammars[0];
        let rt = g.runtime_cache.runtime(g);
        let policy = crate::generic::cached_format_policy_for(g);
        let frames = collect_framed_decls(&rt, &policy, &[src]);
        let [(_, decls)] = frames.as_slice() else {
            panic!("one frame");
        };
        assert_eq!(decls.len(), 2);
        for decl in decls {
            assert_eq!(decl.indent, "    ", "{}", decl.text);
        }
        let r = isolation(spec, &[src]);
        assert_eq!((r.probes, r.failure), (3, None));
    }

    #[test]
    fn separator_only_grammar_is_not_applicable() {
        let spec = r#"
enum Json { Arr(List<Json>), Word(Str) }
tokens JLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar Arrays: JLex <-> Json {
    "[" xs:{Arrays ","}* "]" <-> Json::Arr(xs);
    Ident(x) <-> Json::Word(x);
}
"#;
        let r = isolation(spec, &["[a, [b, c]]"]);
        assert_eq!(r.verdict(), MetamorphicVerdict::NotApplicable, "{r:?}");
        let r = isolation(spec, &["[a,"]);
        assert_eq!(r.verdict(), MetamorphicVerdict::Inconclusive, "{r:?}");
    }

    #[test]
    fn grammar_without_a_repeatable_declaration_is_not_applicable() {
        let spec = r#"
enum E { Neg(E), Var(Str) }
tokens ELex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar Single: ELex <-> E {
    "neg" "(" e:E ")" "." <-> E::Neg(e);
    Ident(x) <-> E::Var(x);
}
"#;
        let r = isolation(spec, &["neg(x)."]);
        assert_eq!(r.verdict(), MetamorphicVerdict::NotApplicable, "{r:?}");
        let r = isolation(spec, &["neg("]);
        assert_eq!(r.verdict(), MetamorphicVerdict::Inconclusive, "{r:?}");
    }
}
