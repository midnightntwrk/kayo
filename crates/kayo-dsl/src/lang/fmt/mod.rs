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
pub(crate) mod kayo_tables;
mod lint;
mod metrics;
mod oracle;
mod trivia_emit;

#[cfg(test)]
mod tests;

use thiserror::Error;

pub use cleanups::{expand_smashed_lines, sort_imports};
pub use corpus_exclude::{SourceCorpusExclusionCache, is_source_corpus_excluded};
pub use generic::{
    GenericFmtCoverage, GenericFmtMutantKind, GenericFormatDetailed, expand_grammar_smashed_lines,
    format_grammar_range, format_grammar_resilient, format_grammar_source,
    format_grammar_source_detailed, format_grammar_source_with_lints,
    format_grammar_source_with_mutant, grammar_format_directive_keys, grammar_production_labels,
    reachable_terminal_pairs,
};
pub use lint::{LintTextEdit, SmashedLineLint};
pub use metrics::LintRule;
pub use oracle::{synthesize_crlf, synthesize_crlf_from_arena};

use generic::{
    format_grammar_cst_once, format_range_from_parsed, format_resilient_from_parsed,
};
use kayo_tables::kayo_lang_engine;
use oracle::{
    check_comment_attachment_fidelity_arena, check_token_spelling_fidelity_arena, first_diff_line,
};

use crate::lang::cst::{GrammarCstResult, parse_grammar_cst_with_runtime};
use crate::lang::hash::canon_surface;
use crate::lang::parser::parse_program;
use crate::lang::span::{LangError, Span};

/// Parses a `.kayo` source string using the AOT precompiled `syntax.kayo` flat-arena CST engine
/// (`wasm32`-clean, zero cold start, `arena.full_text() == src` unconditionally).
#[must_use]
pub fn parse_kayo_cst(src: &str) -> GrammarCstResult {
    let eng = kayo_lang_engine();
    parse_grammar_cst_with_runtime(&eng.runtime, src, false)
}

/// Computes the deterministic World-2 BLAKE3 policy digest of `syntax.kayo`'s active formatting
/// specification (used for `O(1)` clean-index & CAS invalidation).
#[must_use]
pub fn fmt_policy_blake3() -> &'static str {
    &kayo_lang_engine().fmt_policy_blake3
}

/// Returns the freshness digest of the embedded static `syntax.kayo` tables.
#[must_use]
pub fn kayo_lang_tables_digest() -> [u8; 32] {
    kayo_lang_engine().syntax_digest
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
    /// A second pass over the formatted output did not produce identical bytes.
    #[error("formatter self-check failed: output is not idempotent on second pass ({detail})")]
    NotIdempotent {
        /// First differing line diagnostic.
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
    let (_, _, lints) = format_grammar_cst_once(cst, &eng.policy, src, None, false);
    lints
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

    let (formatted, coverage, lints) =
        format_grammar_cst_once(before, &eng.policy, src, None, collect_coverage);

    // O(1) fast path: when already canonical, all 5 invariants hold trivially!
    if formatted == src {
        return Ok(FormatDetailed {
            formatted,
            unchanged: true,
            coverage,
            lints,
        });
    }

    let after = parse_grammar_cst_with_runtime(&eng.runtime, &formatted, false);
    if !after.is_ok() {
        let msg = after
            .diagnostics
            .first()
            .map_or_else(|| "unknown re-parse error".to_owned(), |d| d.message.clone());
        return Err(FormatError::ReparseFailed(msg));
    }

    let tokens_identical = check_token_spelling_fidelity_arena(
        &before.arena,
        &after.arena,
        eng.policy.separators(),
    )
    .map_err(|detail| FormatError::TokenSpellingMismatch { detail })?;

    if let Err(detail) = check_comment_attachment_fidelity_arena(&before.arena, &after.arena) {
        return Err(FormatError::CommentMismatch { detail });
    }

    // Parser-Determinism Fast Oracle: when `tokens_identical` is true, two deterministic parses
    // over identical token streams produce identical ASTs; run full `canon_surface` whenever
    // trailing commas changed (or to cross-check surface parser parity!).
    if !tokens_identical
        && let Ok(prog_before) = parse_program(src)
    {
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

    let (second, _, after_lints) =
        format_grammar_cst_once(&after, &eng.policy, &formatted, None, false);
    if second != formatted {
        return Err(FormatError::NotIdempotent {
            detail: first_diff_line(&formatted, &second),
        });
    }

    Ok(FormatDetailed {
        formatted,
        unchanged: false,
        coverage,
        lints: after_lints,
    })
}

/// Formats a `.kayo` source string even when syntax errors are present: healthy sibling
/// declarations format cleanly while CPCT+ `Error` subtrees pass through verbatim.
#[must_use]
pub fn format_source_resilient(src: &str) -> ResilientFormatResult {
    let parsed = parse_kayo_cst(src);
    format_kayo_resilient_from_parsed(src, &parsed)
}

/// Resilient formatting reusing an already-parsed `kayo-lang` CST (zero re-parse in `kayo lsp`!).
#[must_use]
pub fn format_kayo_resilient_from_parsed(
    src: &str,
    parsed: &GrammarCstResult,
) -> ResilientFormatResult {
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
/// # Errors
/// Returns [`FormatError`] only if range verification fails.
pub fn format_kayo_range_from_parsed(
    src: &str,
    parsed: &GrammarCstResult,
    start_byte: usize,
    end_byte: usize,
) -> Result<Option<(usize, usize, String)>, FormatError> {
    let eng = kayo_lang_engine();
    Ok(format_range_from_parsed(
        &eng.runtime,
        &eng.policy,
        src,
        parsed,
        start_byte,
        end_byte,
    ))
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
    if !before.is_ok() {
        return Err(FormatError::InputParse(LangError::parse(
            Span::new(0, 0, 1, 1),
            "parse failed",
        )));
    }
    let (formatted, _, _) = format_grammar_cst_once(&before, &eng.policy, src, Some(mutant), false);
    let after = parse_grammar_cst_with_runtime(&eng.runtime, &formatted, false);
    if !after.is_ok() {
        return Err(FormatError::ReparseFailed("mutant broke parse".to_owned()));
    }
    check_token_spelling_fidelity_arena(&before.arena, &after.arena, eng.policy.separators())
        .map_err(|detail| FormatError::TokenSpellingMismatch { detail })?;
    check_comment_attachment_fidelity_arena(&before.arena, &after.arena)
        .map_err(|detail| FormatError::CommentMismatch { detail })?;
    let (second, _, _) = format_grammar_cst_once(&after, &eng.policy, &formatted, Some(mutant), false);
    if second != formatted {
        return Err(FormatError::NotIdempotent {
            detail: first_diff_line(&formatted, &second),
        });
    }
    Ok(formatted)
}
