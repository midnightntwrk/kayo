#![forbid(unsafe_code)]
//! Deterministic, self-checking CST-native source formatter and anti-smashing lint for `kayo-lang`
//! and all user-defined `grammar` DSLs (`FMT-21`).
//!
//! Powered by ONE single unified compiled engine (`syntax.kayo` -> AOT static tables -> flat
//! [`SyntaxArena`] -> integer-indexed [`generic::CompiledFormatPolicy`]):
//! - Zero hand-written shadow parser or duplicate formatter (`parser/cst.rs`, `fmt/kayo.rs`, and
//!   `fmt/spacing.rs` retired).
//! - Verifies all five preservation & idempotence invariants before returning modified output
//!   (with an `O(1)` fast path when already canonical and the Parser-Determinism Fast Oracle when
//!   only whitespace changed).

mod cleanups;
mod corpus_exclude;
pub mod generic;
#[doc(hidden)]
pub mod kayo_tables;
#[doc(hidden)]
pub mod lint;
pub mod metamorphic;
mod metrics;
mod oracle;
pub(crate) mod purdom;

#[cfg(test)]
mod tests;

use thiserror::Error;

pub use cleanups::{expand_smashed_lines, sort_imports};
pub use corpus_exclude::{
    CorpusFilesResolver, SourceCorpusExclusionCache, is_source_corpus_excluded,
};

/// Computes the canonical hub-interface waiver digest using embedded `kayo-lang` formatter tables.
#[must_use]
pub fn hub_interface_digest(
    program: &kayo_lang_core::lang::core_ir::CoreProgram,
    family: &str,
    target: &str,
) -> String {
    kayo_lang_core::lang::core_hash::hub_interface_digest_with_kayo_fmt(
        program,
        family,
        target,
        &kayo_lang_tables_digest(),
        fmt_policy_blake3(),
    )
}
pub use generic::{
    FmtDirectiveKind, FmtTriviaShape, FormatCowOutput, GenericFmtCoverage, GenericFmtMutantKind,
    GenericFormatDetailed, expand_grammar_smashed_lines, format_grammar_range,
    format_grammar_resilient, format_grammar_source, format_grammar_source_cow_with_lints,
    format_grammar_source_detailed, format_grammar_source_detailed_with_lr_hits,
    format_grammar_source_with_lints, format_grammar_source_with_mutant, grammar_directive_trivia_pairs,
    grammar_formable_merge_hazards, grammar_format_directive_keys, grammar_lr_conflict_skeletons,
    grammar_lr_spacing_boundaries, grammar_observed_spacing_boundaries,
    grammar_observed_terminal_pairs, grammar_positive_resolved_conflicts, grammar_production_labels,
    lint_grammar_smashed_lines, reachable_terminal_pairs,
    try_format_grammar_source_detailed_with_lr_hits,
};
pub use lint::{LintTextEdit, SmashedLineLint};
pub use metamorphic::{MetamorphicOpResult, MetamorphicSuiteResult};
pub use metrics::LintRule;
pub use oracle::{synthesize_crlf, synthesize_crlf_from_arena};

use generic::{
    applicable_directive_trivia_pairs, format_grammar_cst_cow, format_range_from_parsed,
    format_resilient_from_parsed, lint_arena_smashed_lines, observed_spacing_boundaries,
    reachable_lr_spacing_boundaries, verify_grammar_cst_idempotent,
};
use kayo_tables::kayo_lang_engine;
use oracle::{
    check_comment_attachment_fidelity_arena, check_token_spelling_fidelity_arena,
};

use std::collections::BTreeSet;

use kayo_lang_core::lang::cst::{
    GrammarCstResult, parse_grammar_cst_with_runtime, parse_grammar_cst_with_runtime_and_lr_hits,
};
use kayo_lang_core::lang::hash::canon_surface;
use kayo_lang_core::lang::parser::parse_program;
use kayo_lang_core::lang::span::{LangError, Span};

/// Parses a `.kayo` source string using the AOT precompiled `syntax.kayo` flat-arena CST engine
/// (`wasm32`-clean, zero cold start, `arena.full_text() == src` unconditionally).
#[must_use]
pub fn parse_kayo_cst(src: &str) -> GrammarCstResult {
    let eng = kayo_lang_engine();
    parse_grammar_cst_with_runtime(&eng.runtime, src, false)
}

/// Parses a `.kayo` source string while recording any resolved `LR(1)` precedence/associativity
/// conflict cells exercised during parsing into `lr_hits`.
#[must_use]
pub fn parse_kayo_cst_with_lr_hits(
    src: &str,
    lr_hits: &mut BTreeSet<String>,
) -> GrammarCstResult {
    let eng = kayo_lang_engine();
    parse_grammar_cst_with_runtime_and_lr_hits(&eng.runtime, src, false, Some(lr_hits))
}

/// Returns all positive (Shift/Reduce, excluding `non_assoc`) resolved `LR(1)` conflict keys
/// in `syntax.kayo`.
#[must_use]
pub fn kayo_lang_positive_resolved_conflicts() -> Vec<String> {
    kayo_lang_engine().runtime.positive_resolved_conflict_keys()
}

/// Synthesizes shortest LALR(1) BFS token skeletons (`<prefix> · <lookahead>`) for uncovered
/// positive resolved `LR(1)` conflict keys in `syntax.kayo`.
#[must_use]
pub fn kayo_lang_lr_conflict_skeletons(
    wanted_keys: &BTreeSet<String>,
) -> std::collections::BTreeMap<String, String> {
    kayo_lang_engine()
        .runtime
        .synthesize_lr_conflict_skeletons(wanted_keys)
}

/// Returns all formable multi-character token merge hazards in `syntax.kayo`.
#[must_use]
pub fn kayo_lang_formable_merge_hazards() -> Vec<String> {
    let eng = kayo_lang_engine();
    generic::formable_merge_hazards_for_policy(&eng.runtime, &eng.policy)
}

/// Maps each `syntax.kayo` production coverage key to its AST constructor label (`Enum::Variant`).
#[must_use]
pub fn kayo_lang_production_ctor_map() -> std::collections::BTreeMap<String, String> {
    generic::production_ctor_map(&kayo_lang_engine().runtime)
}

/// Returns all applicable `(FmtDirectiveKind, FmtTriviaShape)` 2D obligations for `syntax.kayo`.
#[must_use]
pub fn kayo_lang_directive_trivia_pairs() -> Vec<(FmtDirectiveKind, FmtTriviaShape)> {
    applicable_directive_trivia_pairs(&kayo_lang_engine().declared_directive_keys)
}

/// Returns `LR(1)`-reachable 2D spacing boundary pairs for `syntax.kayo`'s spacing directives.
#[must_use]
pub fn kayo_lang_lr_spacing_boundaries() -> Vec<(String, String)> {
    let eng = kayo_lang_engine();
    reachable_lr_spacing_boundaries(&eng.runtime, &eng.declared_directive_keys)
}

/// Maps observed `(prev_tid, next_tid)` terminal-ID pairs from `syntax.kayo` formatting into 2D
/// spacing boundary pairs.
#[must_use]
pub fn kayo_lang_observed_spacing_boundaries(
    term_pairs: &BTreeSet<(u16, u16)>,
) -> BTreeSet<(String, String)> {
    let eng = kayo_lang_engine();
    observed_spacing_boundaries(&eng.runtime, term_pairs, &eng.declared_directive_keys)
}

/// Runs all 6 universal metamorphic formatter operators over `syntax.kayo` and `corpus_sources`,
/// enforcing the full `parse_program` + `canon_surface` oracle + `lint_arena_smashed_lines` parity
/// on every metamorphic candidate (`FMT-29a`/`FMT-29b`).
#[must_use]
pub fn run_kayo_metamorphic_suite(corpus_sources: &[String]) -> MetamorphicSuiteResult {
    let eng = kayo_lang_engine();
    metamorphic::run_metamorphic_suite(&eng.runtime, &eng.policy, corpus_sources, true)
}

/// Runs all 6 universal metamorphic formatter operators over any user-defined `CoreGrammar`.
#[must_use]
pub fn run_grammar_metamorphic_suite(
    g: &kayo_lang_core::lang::core_ir::CoreGrammar,
    corpus_sources: &[String],
) -> MetamorphicSuiteResult {
    let rt = g.runtime_cache.runtime(g);
    let policy = generic::cached_format_policy_for(g);
    metamorphic::run_metamorphic_suite(&rt, &policy, corpus_sources, false)
}

/// Computes the deterministic World-2 BLAKE3 policy digest of `syntax.kayo`'s active formatting
/// specification (used for `O(1)` clean-index & CAS invalidation — zero table decode!).
#[must_use]
pub fn fmt_policy_blake3() -> &'static str {
    kayo_tables::kayo_lang_fmt_policy_blake3_header()
}

/// Returns the freshness digest of the embedded static `syntax.kayo` tables (zero table decode!).
#[must_use]
pub fn kayo_lang_tables_digest() -> [u8; 32] {
    kayo_tables::kayo_lang_tables_digest_header()
}

/// Returns all user-declared production labels in `syntax.kayo` (for `hillclimb` completeness).
#[must_use]
pub fn kayo_lang_production_labels() -> &'static [String] {
    &kayo_lang_engine().user_prod_labels
}

/// Returns all declared `format { ... }` directive keys in `syntax.kayo`.
#[must_use]
pub fn kayo_lang_directive_keys() -> &'static [String] {
    &kayo_lang_engine().declared_directive_keys
}

/// Returns the precompiled `syntax.kayo` formatting policy (used by host `[[fmt_pattern]]`).
#[doc(hidden)]
#[must_use]
pub fn kayo_lang_policy() -> &'static generic::CompiledFormatPolicy {
    &kayo_lang_engine().policy
}

/// Returns all reachable adjacent terminal-class pairs in `syntax.kayo`.
#[must_use]
pub fn kayo_lang_reachable_pairs() -> &'static [(String, String)] {
    &kayo_lang_engine().reachable_pairs
}

/// Errors returned by [`format_source`] and related `kayo-lang` formatting entry points.
#[derive(Debug, Error)]
pub enum FormatError {
    /// Input failed to lex or parse.
    #[error("input parse error: {0}")]
    InputParse(#[from] LangError),
    /// Formatted output failed to re-parse (internal formatter bug; file is never overwritten).
    #[error("formatter self-check failed: formatted output did not re-parse: {0}")]
    ReparseFailed(String),
    /// Formatted output altered non-trivia token spelling (e.g. hex literal or `|>` erasure).
    #[error("formatter self-check failed: token spelling drifted ({detail})")]
    TokenSpellingMismatch {
        /// First differing token diagnostic.
        detail: String,
    },
    /// Formatted output changed the canonical surface AST digest.
    #[error("formatter self-check failed: canon_surface digest drifted ({before} != {after})")]
    AstDigestMismatch {
        /// Original surface digest.
        before: String,
        /// Formatted surface digest.
        after: String,
    },
    /// Formatted output dropped, duplicated, reordered, or teleported comments across slots.
    #[error("formatter self-check failed: comment attachment changed ({detail})")]
    CommentMismatch {
        /// Comment divergence diagnostic.
        detail: String,
    },
    /// Formatted output modified text inside a `kayo-fmt: off .. on` verbatim region.
    #[error("formatter self-check failed: verbatim region drifted ({detail})")]
    VerbatimMismatch {
        /// Verbatim divergence diagnostic.
        detail: String,
    },
    /// A second pass over the formatted output did not produce identical bytes.
    #[error("formatter self-check failed: output is not idempotent on second pass ({detail})")]
    NotIdempotent {
        /// First differing line diagnostic.
        detail: String,
    },
    /// The `syntax.kayo` CST parser accepted input that the compiler parser rejects.
    #[error("parser parity violation: the formatter grammar accepted input the compiler rejects ({detail})")]
    ParserParity {
        /// Compiler parse error for the accepted input.
        detail: String,
    },
}

/// Detailed formatting output including coverage counters and structural anti-smashing lints.
#[derive(Debug, Clone)]
pub struct FormatDetailed {
    /// Canonical formatted source text.
    pub formatted: String,
    /// `true` if `formatted == input` (already canonical fixed point).
    pub unchanged: bool,
    /// Generic production, directive, and terminal-pair coverage recorded when requested.
    pub coverage: GenericFmtCoverage,
    /// Structural anti-smashing lint warnings in original input `src` byte coordinates (Pass 1).
    pub before_lints: Vec<SmashedLineLint>,
    /// Structural anti-smashing lint warnings over the formatted CST.
    pub lints: Vec<SmashedLineLint>,
}

/// Result of resilient formatting over a potentially broken `.kayo` or user-DSL file (`FMT-4`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResilientFormatResult {
    /// Formatted source text with healthy declarations formatted and error subtrees preserved verbatim.
    pub formatted: String,
    /// `true` if the input contained parse errors.
    pub had_errors: bool,
    /// Number of error subtrees/declarations passed through verbatim.
    pub preserved_error_nodes: usize,
}

/// Formats a `.kayo` source string using the compiled `syntax.kayo` engine and verifies all
/// preservation and idempotence invariants before returning.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source(src: &str) -> Result<String, FormatError> {
    let parsed = parse_kayo_cst(src);
    format_parsed_detailed(src, &parsed, false).map(|d| d.formatted)
}

/// Fast production entry point returning `Cow::Borrowed(src)` on already-canonical inputs
/// (zero output allocation) along with `(before_lints, post_lints)` without collecting coverage.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source_cow_with_lints(
    src: &str,
) -> Result<generic::FormatCowOutput<'_>, FormatError> {
    let parsed = parse_kayo_cst(src);
    let (cow, _, _, before_lints, lints) =
        format_parsed_cow_with_mutant(src, &parsed, None, false)?;
    Ok((cow, before_lints, lints))
}

/// Fast production entry point returning formatted text + lints WITHOUT collecting coverage sets.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source_with_lints(src: &str) -> Result<FormatDetailed, FormatError> {
    let parsed = parse_kayo_cst(src);
    format_parsed_detailed(src, &parsed, false)
}

/// Formats a `.kayo` source string, returning the formatted text together with
/// [`GenericFmtCoverage`] and [`SmashedLineLint`] diagnostics (used by `kayo hillclimb`).
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source_detailed(src: &str) -> Result<FormatDetailed, FormatError> {
    let parsed = parse_kayo_cst(src);
    format_parsed_detailed(src, &parsed, true)
}

/// Extracts structural `smashed-line` lints directly from an already-parsed `kayo-lang` CST
/// (reused by `kayo lsp` without re-parsing).
#[must_use]
pub fn lint_kayo_smashed_lines(src: &str, cst: &GrammarCstResult) -> Vec<SmashedLineLint> {
    let eng = kayo_lang_engine();
    lint_arena_smashed_lines(&eng.runtime, cst, &eng.policy, src)
}

/// Formats an already-parsed [`GrammarCstResult`] using the compiled `syntax.kayo` engine,
/// optionally skipping coverage collection for maximum production CLI/LSP throughput.
///
/// # Errors
/// Returns [`FormatError`] if `before` had parse errors or if any self-check invariant fails.
pub fn format_parsed_detailed(
    src: &str,
    before: &GrammarCstResult,
    collect_coverage: bool,
) -> Result<FormatDetailed, FormatError> {
    format_parsed_detailed_with_mutant(src, before, None, collect_coverage)
}

/// Produces the CST of `formatted` and whether its token stream is identical to `before`'s.
///
/// Pure trivia-gap rewrites (no mutant) are rebuilt from `before` in `O(n)` without running the LR
/// driver; any other output, including trailing-separator edits, is fully reparsed and its token
/// spelling checked against `before`.
fn reparse_formatted(
    before: &GrammarCstResult,
    formatted: &str,
    mutant: Option<GenericFmtMutantKind>,
) -> Result<(GrammarCstResult, bool), FormatError> {
    let eng = kayo_lang_engine();
    if mutant.is_none()
        && let Some(after) =
            kayo_lang_core::lang::cst::rebuild_cst_for_trivia_rewrite(&eng.runtime, before, formatted)
    {
        return Ok((after, true));
    }
    let after = parse_grammar_cst_with_runtime(&eng.runtime, formatted, false);
    if !after.is_ok() {
        let msg = after
            .diagnostics
            .first()
            .map_or_else(|| "unknown re-parse error".to_owned(), |d| d.message.clone());
        return Err(FormatError::ReparseFailed(msg));
    }
    let tokens_identical =
        check_token_spelling_fidelity_arena(&before.arena, &after.arena, eng.policy.separators())
            .map_err(|detail| FormatError::TokenSpellingMismatch { detail })?;
    Ok((after, tokens_identical))
}

fn format_parsed_detailed_with_mutant(
    src: &str,
    before: &GrammarCstResult,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> Result<FormatDetailed, FormatError> {
    let (formatted, unchanged, coverage, before_lints, lints) =
        format_parsed_cow_with_mutant(src, before, mutant, collect_coverage)?;
    Ok(FormatDetailed {
        formatted: formatted.into_owned(),
        unchanged,
        coverage,
        before_lints,
        lints,
    })
}

#[expect(
    clippy::type_complexity,
    reason = "internal tuple shared between Cow and FormatDetailed wrappers"
)]
fn format_parsed_cow_with_mutant<'a>(
    src: &'a str,
    before: &GrammarCstResult,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> Result<
    (
        std::borrow::Cow<'a, str>,
        bool,
        GenericFmtCoverage,
        Vec<SmashedLineLint>,
        Vec<SmashedLineLint>,
    ),
    FormatError,
> {
    let eng = kayo_lang_engine();
    if !before.is_ok() {
        let err = parse_program(src).err().unwrap_or_else(|| {
            let msg = before
                .diagnostics
                .first()
                .map_or_else(|| "parse failed".to_owned(), |d| d.message.clone());
            let span = before.diagnostics.first().map_or(Span::new(0, 0, 1, 1), |d| {
                Span::new(
                    d.span.start,
                    d.span.end,
                    u32::try_from(d.span.line).unwrap_or(1),
                    u32::try_from(d.span.col).unwrap_or(1),
                )
            });
            LangError::parse(span, msg)
        });
        return Err(FormatError::InputParse(err));
    }

    let (formatted_cow, coverage, before_lints) =
        format_grammar_cst_cow(&eng.runtime, before, &eng.policy, src, mutant, collect_coverage);

    // O(1) fast path: when already canonical (and no mutant injected), all 5 invariants hold trivially!
    let is_unchanged = matches!(&formatted_cow, std::borrow::Cow::Borrowed(_))
        || formatted_cow.as_ref() == src;
    if mutant.is_none() && is_unchanged {
        return Ok((
            std::borrow::Cow::Borrowed(src),
            true,
            coverage,
            before_lints.clone(),
            before_lints,
        ));
    }
    let formatted = formatted_cow.into_owned();

    let (after, tokens_identical) = reparse_formatted(before, &formatted, mutant)?;

    if let Err(detail) = check_comment_attachment_fidelity_arena(
        &before.arena,
        &after.arena,
        eng.policy.separators(),
    ) {
        return Err(FormatError::CommentMismatch { detail });
    }
    if let Err(detail) =
        oracle::check_verbatim_regions_fidelity_arena(&before.arena, &after.arena)
    {
        return Err(FormatError::VerbatimMismatch { detail });
    }

    // Parser-Determinism Fast Oracle: when `tokens_identical` is true, two deterministic parses
    // over identical token streams produce identical ASTs; run full `canon_surface` whenever
    // trailing commas changed (or to cross-check surface parser parity!).
    if !tokens_identical {
        let prog_before = parse_program(src).map_err(|e| FormatError::ParserParity {
            detail: e.to_string(),
        })?;
        let prog_after = parse_program(&formatted)
            .map_err(|e| FormatError::ReparseFailed(e.to_string()))?;
        let digest_before = canon_surface(&prog_before);
        let digest_after = canon_surface(&prog_after);
        if digest_before != digest_after {
            return Err(FormatError::AstDigestMismatch {
                before: digest_before.to_string(),
                after: digest_after.to_string(),
            });
        }
    }

    let after_lints =
        verify_grammar_cst_idempotent(&eng.runtime, &after, &eng.policy, &formatted, mutant)
            .map_err(|detail| FormatError::NotIdempotent { detail })?;

    let unchanged = formatted == src;
    Ok((
        std::borrow::Cow::Owned(formatted),
        unchanged,
        coverage,
        before_lints,
        after_lints,
    ))
}

/// Formats a `.kayo` source string even when syntax errors are present: healthy sibling
/// declarations format cleanly while CPCT+ `Error` subtrees pass through verbatim.
#[must_use]
pub fn format_source_resilient(src: &str) -> ResilientFormatResult {
    let parsed = parse_kayo_cst(src);
    format_kayo_resilient_from_parsed(src, &parsed)
}

/// Resilient formatting reusing an already-parsed `kayo-lang` CST (zero re-parse in `kayo lsp`!).
///
/// Verifies all 4 resilient invariants (lossless CST, non-gluing token preservation, comment
/// preservation, and idempotence) on a `.kayo` source string (used by `kayo hillclimb` fuzzing
/// of syntax-corrupted inputs — `FMT-30b`).
///
/// # Errors
/// Returns a concise diagnostic if any resilient formatting invariant fails.
pub fn verify_kayo_resilient_invariants(src: &str) -> Result<(), String> {
    let eng = kayo_lang_engine();
    metamorphic::check_resilient_invariants(&eng.runtime, &eng.policy, src)
}

/// Resilient formatting reusing an already-parsed `kayo-lang` CST (zero re-parse in `kayo lsp`!).
///
/// Enforces the exact same full `syntax.kayo` + `parse_program`/`canon_surface` oracle as
/// [`format_parsed_detailed`] whenever `parsed.is_ok()`, falling back safely to `src` instead of
/// silently bypassing `parse_program` (`FMT-29a`).
#[must_use]
pub fn format_kayo_resilient_from_parsed(
    src: &str,
    parsed: &GrammarCstResult,
) -> ResilientFormatResult {
    if parsed.is_ok() {
        return match format_parsed_detailed(src, parsed, false) {
            Ok(det) => ResilientFormatResult {
                formatted: det.formatted,
                had_errors: false,
                preserved_error_nodes: 0,
            },
            Err(_) => ResilientFormatResult {
                formatted: src.to_owned(),
                had_errors: false,
                preserved_error_nodes: 0,
            },
        };
    }
    let eng = kayo_lang_engine();
    format_resilient_from_parsed(&eng.runtime, &eng.policy, src, parsed)
}

/// Formats only the top-level declaration(s) intersecting `[start_byte, end_byte]`, honoring
/// enclosing `// kayo-fmt: off` regions and skipping error subtrees.
///
/// # Errors
/// Returns [`FormatError`] only if range verification fails.
pub fn format_range(
    src: &str,
    start_byte: usize,
    end_byte: usize,
) -> Result<Option<(usize, usize, String)>, FormatError> {
    let parsed = parse_kayo_cst(src);
    format_kayo_range_from_parsed(src, &parsed, start_byte, end_byte)
}

/// Range formatting reusing an already-parsed `kayo-lang` CST (zero re-parse in `kayo lsp`!).
///
/// Enforces the exact same `parse_program` + `canon_surface` oracle as [`format_parsed_detailed`]
/// whenever `parsed.is_ok()` (`FMT-29a`).
///
/// # Errors
/// Returns [`FormatError`] only if range verification fails.
pub fn format_kayo_range_from_parsed(
    src: &str,
    parsed: &GrammarCstResult,
    start_byte: usize,
    end_byte: usize,
) -> Result<Option<(usize, usize, String)>, FormatError> {
    let eng = kayo_lang_engine();
    let Some((s, e, repl)) = format_range_from_parsed(
        &eng.runtime,
        &eng.policy,
        src,
        parsed,
        start_byte,
        end_byte,
    ) else {
        return Ok(None);
    };
    if parsed.is_ok()
        && let Ok(prog_before) = parse_program(src)
    {
        let mut candidate = String::with_capacity(src.len() + repl.len());
        candidate.push_str(&src[..s]);
        candidate.push_str(&repl);
        candidate.push_str(&src[e..]);
        let Ok(prog_after) = parse_program(&candidate) else {
            return Ok(None);
        };
        if canon_surface(&prog_before) != canon_surface(&prog_after) {
            return Ok(None);
        }
    }
    Ok(Some((s, e, repl)))
}

/// Runs the compiled `syntax.kayo` formatter with a deliberate [`GenericFmtMutantKind`] fault
/// injected (used by `kayo hillclimb` to verify `corpus/fmt/` + the 5-part CST oracle kills 100%
/// of formatter regressions).
///
/// # Errors
/// Returns [`FormatError`] when parsing fails or the self-check oracle kills the mutant.
pub fn format_source_with_mutant(
    src: &str,
    mutant: GenericFmtMutantKind,
) -> Result<String, FormatError> {
    let eng = kayo_lang_engine();
    let before = parse_grammar_cst_with_runtime(&eng.runtime, src, false);
    format_parsed_detailed_with_mutant(src, &before, Some(mutant), false).map(|r| r.formatted)
}
