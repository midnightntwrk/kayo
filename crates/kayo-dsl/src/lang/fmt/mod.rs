#![forbid(unsafe_code)]
//! Deterministic, self-checking CST-native source formatter and anti-smashing lint for `kayo-lang`
//! and user-defined `grammar` DSLs.
//!
//! Formats `.kayo` files directly over the unified lossless Green/Red CST ([`parse_cst`]) using
//! `zig fmt`-style non-destructive steerable layout (zero `max_width` reflow solver):
//! - Raw token slices (`0xA5`, `|>`, string escapes, bigint literals, parens) are emitted verbatim.
//! - Roslyn/Biome token-attached trivia keeps leading and same-line trailing comments anchored to
//!   their owning tokens without teleportation.
//! - Delimited lists (`BraceLit`, `ParenGroup`, `BracketGroup`, `ImportList`) expand to multi-line
//!   with canonical trailing commas whenever `has_trailing_comma || has_newline || has_line_comment`,
//!   and stay compact single-line otherwise.
//! - Verifies five native invariants before returning modified output (with an $O(1)$ fast path
//!   when already canonical):
//!   1. Formatted output re-parses cleanly with zero errors.
//!   2. Non-trivia token spelling is preserved verbatim (allowing only canonical trailing `,` on
//!      steered multi-line delimited lists).
//!   3. Exact comment text sequence AND `(Leading | Trailing)` attachment slots are preserved.
//!   4. [`canon_surface`] AST digest matches bit-for-bit.
//!   5. Formatting is idempotent (`format_cst(after) == formatted`).

mod cleanups;
mod corpus_exclude;
pub mod generic;
mod kayo;
mod lint;
mod metrics;
mod oracle;
mod spacing;
mod trivia_emit;

#[cfg(test)]
mod tests;

use std::sync::Arc;

use thiserror::Error;

pub use cleanups::{expand_smashed_lines, sort_imports};
pub use corpus_exclude::{SourceCorpusExclusionCache, is_source_corpus_excluded};
pub use generic::{
    GenericFmtCoverage, GenericFmtMutantKind, GenericFormatDetailed, expand_grammar_smashed_lines,
    format_grammar_source, format_grammar_source_detailed, format_grammar_source_with_mutant,
    grammar_format_directive_keys, grammar_production_labels, reachable_terminal_pairs,
};
pub use lint::{SmashedLineLint, lint_smashed_lines};
pub use metrics::{FmtCoverage, FmtMutantKind, FmtSlot, FmtTokenPair, LintRule};
pub use oracle::{synthesize_crlf, synthesize_crlf_from_cst};

use kayo::{ErrorMode, KayoFormatRun, format_cst_once, format_single_node};
use lint::collect_fmt_off_byte_ranges_cst;
use oracle::{
    check_comment_attachment_fidelity, check_token_spelling_fidelity, first_diff_line,
};
use spacing::{contains_error_node, count_error_nodes};

use crate::lang::hash::canon_surface;
use crate::lang::parser::cst::{CstParseResult, KayoSyntaxKind, parse_cst};
use crate::lang::span::{LangError, Span};
use crate::lang::syntax_tree::{GreenElement, GreenNode};

/// Version tag hashed into [`fmt_policy_blake3`] so CAS `--check` entries automatically
/// invalidate whenever canonical formatting policy evolves.
pub const FMT_POLICY_VERSION: &str = "kayo-fmt:cst:v2";

/// Options controlling [`format_source_with_options`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FormatOptions {
    /// Spaces per indentation level (default `4`).
    pub indent_width: usize,
}

impl Default for FormatOptions {
    fn default() -> Self {
        Self { indent_width: 4 }
    }
}

/// Computes the deterministic BLAKE3 digest of the active `kayo fmt` policy & options
/// (used for `O(1)` CAS-accelerated `kayo fmt --check`).
#[must_use]
pub fn fmt_policy_blake3(options: FormatOptions) -> String {
    let mut h = blake3::Hasher::new();
    h.update(FMT_POLICY_VERSION.as_bytes());
    h.update(b"\0indent=");
    h.update(&options.indent_width.to_le_bytes());
    h.finalize().to_hex().to_string()
}

/// Errors returned by [`format_source`] and [`format_source_with_options`].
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
    /// CST node & trivia-slot coverage recorded during formatting.
    pub coverage: FmtCoverage,
    /// Structural anti-smashing lint warnings over the formatted CST.
    pub lints: Vec<SmashedLineLint>,
}

/// Result of resilient formatting over a potentially broken `.kayo` file (`FMT-4`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResilientFormatResult {
    /// Formatted source text with healthy declarations formatted and error subtrees preserved verbatim.
    pub formatted: String,
    /// `true` if the input contained parse errors.
    pub had_errors: bool,
    /// Number of error subtrees/declarations passed through verbatim.
    pub preserved_error_nodes: usize,
}

/// Formats a `.kayo` source string using default [`FormatOptions`] and verifies all five CST
/// preservation and idempotence invariants before returning.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source(src: &str) -> Result<String, FormatError> {
    format_source_with_options(src, FormatOptions::default())
}

/// Formats a `.kayo` source string with explicit [`FormatOptions`] and verifies all five CST
/// preservation and idempotence invariants before returning.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source_with_options(
    src: &str,
    options: FormatOptions,
) -> Result<String, FormatError> {
    let parsed = parse_cst(src);
    format_parsed_detailed(src, &parsed, options, false).map(|d| d.formatted)
}

/// Formats a `.kayo` source string, returning the formatted text together with [`FmtCoverage`]
/// and [`SmashedLineLint`] diagnostics after verifying all five self-check invariants.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source_detailed(
    src: &str,
    options: FormatOptions,
) -> Result<FormatDetailed, FormatError> {
    let parsed = parse_cst(src);
    format_parsed_detailed(src, &parsed, options, true)
}

/// Formats an already-parsed [`CstParseResult`] without re-lexing or re-parsing `src`, optionally
/// disabling coverage collection for the fast CLI/LSP path.
///
/// # Errors
/// Returns [`FormatError`] if `before` had parse errors or if any self-check invariant fails.
pub fn format_parsed_detailed(
    src: &str,
    before: &CstParseResult,
    options: FormatOptions,
    collect_coverage: bool,
) -> Result<FormatDetailed, FormatError> {
    let Some(program_before) = before.program() else {
        let err = before
            .errors
            .first()
            .cloned()
            .unwrap_or_else(|| LangError::parse(Span::new(0, 0, 1, 1), "parse failed"));
        return Err(FormatError::InputParse(err));
    };

    let run = KayoFormatRun {
        options,
        mutant: None,
        error_mode: ErrorMode::Strict,
        error_spans: &[],
        collect_coverage,
        initial_indent: 0,
    };
    let (formatted, mut coverage) = format_cst_once(&before.root, run);

    // O(1) fast path: when formatting is already a byte-for-byte fixed point, all 5 invariants
    // hold trivially without re-lexing or re-parsing.
    if formatted == src {
        let lints = lint_smashed_lines(&formatted, &before.root);
        if collect_coverage && !lints.is_empty() {
            coverage.hit_slot(FmtSlot::SmashedLineLint);
            coverage.hit_lint(LintRule::SmashedLine);
        }
        return Ok(FormatDetailed {
            formatted,
            unchanged: true,
            coverage,
            lints,
        });
    }

    let after = parse_cst(&formatted);
    let Some(program_after) = after.program() else {
        let msg = after
            .errors
            .first()
            .map_or_else(|| "unknown re-parse error".to_owned(), ToString::to_string);
        return Err(FormatError::ReparseFailed(msg));
    };

    if let Err(detail) = check_token_spelling_fidelity(&before.root, &after.root) {
        return Err(FormatError::TokenSpellingMismatch { detail });
    }
    if let Err(detail) = check_comment_attachment_fidelity(&before.root, &after.root) {
        return Err(FormatError::CommentMismatch { detail });
    }
    let digest_before = canon_surface(program_before);
    let digest_after = canon_surface(program_after);
    if digest_before != digest_after {
        return Err(FormatError::AstDigestMismatch {
            before: digest_before.to_string(),
            after: digest_after.to_string(),
        });
    }

    let (second, _) = format_cst_once(
        &after.root,
        KayoFormatRun {
            collect_coverage: false,
            ..run
        },
    );
    if second != formatted {
        return Err(FormatError::NotIdempotent {
            detail: first_diff_line(&formatted, &second),
        });
    }

    let lints = lint_smashed_lines(&formatted, &after.root);
    if collect_coverage && !lints.is_empty() {
        coverage.hit_slot(FmtSlot::SmashedLineLint);
        coverage.hit_lint(LintRule::SmashedLine);
    }

    Ok(FormatDetailed {
        formatted,
        unchanged: false,
        coverage,
        lints,
    })
}

/// Formats a `.kayo` source string even when syntax errors are present (Ruff/Biome style):
/// healthy sibling declarations are formatted normally while any `Error` subtree OR top-level
/// declaration overlapping `parsed.error_spans` is emitted verbatim, verified for comment
/// preservation and pass-2 idempotence (failing safe to `src`).
#[must_use]
pub fn format_source_resilient(src: &str, options: FormatOptions) -> ResilientFormatResult {
    let parsed = parse_cst(src);
    if parsed.is_ok() {
        return match format_parsed_detailed(src, &parsed, options, false) {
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

    let preserved_decls = count_preserved_error_regions(&parsed.root, &parsed.error_spans);
    let run = KayoFormatRun {
        options,
        mutant: None,
        error_mode: ErrorMode::Resilient,
        error_spans: &parsed.error_spans,
        collect_coverage: false,
        initial_indent: 0,
    };
    let (formatted, _) = format_cst_once(&parsed.root, run);
    if formatted == src {
        return ResilientFormatResult {
            formatted,
            had_errors: true,
            preserved_error_nodes: preserved_decls,
        };
    }

    // Verify comment fidelity, token-spelling fidelity, and pass-2 idempotence on resilient output
    // (fail-safe to original `src` if anything ever drifts!).
    let after = parse_cst(&formatted);
    let ok_comments = check_comment_attachment_fidelity(&parsed.root, &after.root).is_ok();
    let ok_tokens = check_token_spelling_fidelity(&parsed.root, &after.root).is_ok();
    let (second, _) = format_cst_once(
        &after.root,
        KayoFormatRun {
            error_spans: &after.error_spans,
            ..run
        },
    );
    if !ok_comments || !ok_tokens || second != formatted {
        return ResilientFormatResult {
            formatted: src.to_owned(),
            had_errors: true,
            preserved_error_nodes: preserved_decls,
        };
    }

    ResilientFormatResult {
        formatted,
        had_errors: true,
        preserved_error_nodes: preserved_decls,
    }
}

fn count_preserved_error_regions(root: &GreenNode, error_spans: &[Span]) -> usize {
    let direct_errors = count_error_nodes(root);
    let mut byte_pos = 0usize;
    let mut decl_overlaps = 0usize;
    for el in &root.children {
        let len = el.text_len();
        let start = byte_pos;
        let end = byte_pos + len;
        byte_pos = end;
        if let GreenElement::Node(n) = el
            && (contains_error_node(n)
                || error_spans
                    .iter()
                    .any(|sp| sp.start < end && sp.end.max(sp.start + 1) > start))
        {
            decl_overlaps += 1;
        }
    }
    direct_errors.max(decl_overlaps)
}

/// Formats the narrowest enclosing declaration or block-item range intersecting
/// `[start_byte, end_byte]` (`FMT-4`), honoring enclosing `// kayo-fmt: off` regions and running
/// the 5-part CST oracle + range idempotence on the spliced document.
///
/// Returns `Ok(Some((edit_start, edit_end, replacement)))` when changes are needed or `Ok(None)`
/// when the range is already formatted or inside `// kayo-fmt: off`.
///
/// # Errors
/// Returns [`FormatError`] only if formatting a valid range triggers a self-check error.
pub fn format_range(
    src: &str,
    start_byte: usize,
    end_byte: usize,
    options: FormatOptions,
) -> Result<Option<(usize, usize, String)>, FormatError> {
    let clamped_start = start_byte.min(src.len());
    let clamped_end = end_byte.max(clamped_start).min(src.len());
    let parsed = parse_cst(src);

    // Respect enclosing `// kayo-fmt: off` .. `// kayo-fmt: on` regions.
    let off_ranges = collect_fmt_off_byte_ranges_cst(&parsed.root);
    if off_ranges
        .iter()
        .any(|(os, oe)| clamped_start >= *os && clamped_end <= *oe)
    {
        return Ok(None);
    }

    let Some((edit_start, edit_end, base_indent, nodes)) =
        snap_range_nodes(&parsed.root, clamped_start, clamped_end)
    else {
        return Ok(None);
    };

    // If any selected node's trimmed token range overlaps an `off_range`, leave it untouched
    // (checking trimmed ranges ensures a preceding `// kayo-fmt: on` in the first node's leading
    // trivia does not falsely block formatting the healthy declaration below it).
    let trimmed_overlaps_off = nodes.iter().any(|(ns, _, node)| {
        let (ts, te) = trivia_emit::node_trimmed_range(node, *ns);
        off_ranges.iter().any(|(os, oe)| ts < *oe && te > *os)
    });
    if trimmed_overlaps_off {
        return Ok(None);
    }

    let original_slice = &src[edit_start..edit_end];
    let replacement = render_range_nodes(&nodes, base_indent, &parsed.error_spans, options);
    let final_trimmed = preserve_range_edge_newlines(original_slice, replacement);

    if final_trimmed == original_slice {
        return Ok(None);
    }

    if !verify_range_candidate(src, &parsed, edit_start, edit_end, &final_trimmed) {
        return Ok(None);
    }

    Ok(Some((edit_start, edit_end, final_trimmed)))
}

fn render_range_nodes(
    nodes: &[(usize, usize, Arc<GreenNode>)],
    base_indent: usize,
    error_spans: &[Span],
    options: FormatOptions,
) -> String {
    let mut replacement = String::new();
    for (idx, (ns, ne, node)) in nodes.iter().enumerate() {
        if idx > 0 {
            let prev_kind = KayoSyntaxKind::from_syntax_kind(nodes[idx - 1].2.kind);
            let cur_kind = KayoSyntaxKind::from_syntax_kind(node.kind);
            if !replacement.ends_with('\n') {
                replacement.push('\n');
            }
            let want_blank = base_indent == 0
                && !(prev_kind == Some(KayoSyntaxKind::ImportDecl)
                    && cur_kind == Some(KayoSyntaxKind::ImportDecl));
            if want_blank && !replacement.ends_with("\n\n") {
                replacement.push('\n');
            }
        }
        let overlaps_err = error_spans
            .iter()
            .any(|sp| sp.start < *ne && sp.end.max(sp.start + 1) > *ns);
        if contains_error_node(node) || overlaps_err {
            node.write_full_text(&mut replacement);
        } else {
            let piece = format_single_node(
                node,
                KayoFormatRun {
                    options,
                    mutant: None,
                    error_mode: ErrorMode::Strict,
                    error_spans: &[],
                    collect_coverage: false,
                    initial_indent: base_indent,
                },
            );
            replacement.push_str(&piece);
        }
    }
    replacement
}

fn preserve_range_edge_newlines(original_slice: &str, replacement: String) -> String {
    let leading_ws_len = original_slice
        .bytes()
        .take_while(|b| matches!(b, b'\n' | b'\r'))
        .count();
    let with_lead = if leading_ws_len > 0
        && !replacement.starts_with(&original_slice[..leading_ws_len])
    {
        format!(
            "{}{}",
            &original_slice[..leading_ws_len],
            replacement.trim_start_matches(['\n', '\r'])
        )
    } else {
        replacement
    };
    if original_slice.ends_with('\n') {
        with_lead
    } else {
        with_lead.trim_end_matches('\n').to_owned()
    }
}

fn verify_range_candidate(
    src: &str,
    parsed: &CstParseResult,
    edit_start: usize,
    edit_end: usize,
    replacement: &str,
) -> bool {
    let Some(prog_before) = parsed.program() else {
        return true;
    };
    let mut candidate = String::with_capacity(src.len() + replacement.len());
    candidate.push_str(&src[..edit_start]);
    candidate.push_str(replacement);
    candidate.push_str(&src[edit_end..]);

    let after = parse_cst(&candidate);
    let Some(prog_after) = after.program() else {
        return false;
    };
    check_token_spelling_fidelity(&parsed.root, &after.root).is_ok()
        && check_comment_attachment_fidelity(&parsed.root, &after.root).is_ok()
        && canon_surface(prog_before) == canon_surface(prog_after)
}

type SnappedRange = (usize, usize, usize, Vec<(usize, usize, Arc<GreenNode>)>);

/// Snaps `[start, end]` to overlapping top-level declarations, descending into a single
/// `MachineDecl` or `GrammarDecl` block when the user selected a specific inner item.
fn snap_range_nodes(root: &GreenNode, start: usize, end: usize) -> Option<SnappedRange> {
    let mut top = collect_overlapping_child_nodes(root, 0, start, end);
    if top.is_empty() {
        return None;
    }
    if top.len() == 1 {
        let (ts, te, ref node) = top[0];
        let kind = KayoSyntaxKind::from_syntax_kind(node.kind);
        if matches!(
            kind,
            Some(KayoSyntaxKind::MachineDecl | KayoSyntaxKind::GrammarDecl)
        ) && start > ts
            && end < te
            && let Some(inner) = snap_inside_container_block(node, ts, start, end)
        {
            return Some(inner);
        }
    }
    let edit_start = top.first()?.0;
    let edit_end = top.last()?.1;
    let nodes = std::mem::take(&mut top);
    Some((edit_start, edit_end, 0, nodes))
}

fn snap_inside_container_block(
    decl: &GreenNode,
    decl_start: usize,
    start: usize,
    end: usize,
) -> Option<SnappedRange> {
    let mut cur = decl_start;
    for el in &decl.children {
        let len = el.text_len();
        if let GreenElement::Node(block) = el
            && KayoSyntaxKind::from_syntax_kind(block.kind) == Some(KayoSyntaxKind::Block)
            && start >= cur
            && end <= cur + len
        {
            let inner = collect_overlapping_child_nodes(block, cur, start, end);
            if !inner.is_empty() {
                let edit_start = inner.first()?.0;
                let edit_end = inner.last()?.1;
                return Some((edit_start, edit_end, 1, inner));
            }
        }
        cur += len;
    }
    None
}

fn collect_overlapping_child_nodes(
    parent: &GreenNode,
    parent_start: usize,
    start: usize,
    end: usize,
) -> Vec<(usize, usize, Arc<GreenNode>)> {
    let mut out = Vec::new();
    let mut cur = parent_start;
    for el in &parent.children {
        let len = el.text_len();
        let cs = cur;
        let ce = cur + len;
        cur = ce;
        if let GreenElement::Node(n) = el
            && ce > start
            && cs <= end
        {
            out.push((cs, ce, Arc::clone(n)));
        }
    }
    out
}

/// Runs the formatter with a deliberate [`FmtMutantKind`] fault injected (used by `kayo hillclimb`
/// formatter mutation killing to verify `corpus/fmt/` + the 5-part CST oracle kills every regression).
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if the mutated formatter triggers one of the
/// 5 self-check invariants (which counts as a killed mutant!).
pub fn format_source_with_mutant(
    src: &str,
    options: FormatOptions,
    mutant: FmtMutantKind,
) -> Result<String, FormatError> {
    let before = parse_cst(src);
    let Some(program_before) = before.program() else {
        let err = before
            .errors
            .first()
            .cloned()
            .unwrap_or_else(|| LangError::parse(Span::new(0, 0, 1, 1), "parse failed"));
        return Err(FormatError::InputParse(err));
    };
    let run = KayoFormatRun {
        options,
        mutant: Some(mutant),
        error_mode: ErrorMode::Strict,
        error_spans: &[],
        collect_coverage: false,
        initial_indent: 0,
    };
    let (formatted, _) = format_cst_once(&before.root, run);
    let after = parse_cst(&formatted);
    let Some(program_after) = after.program() else {
        let msg = after
            .errors
            .first()
            .map_or_else(|| "unknown re-parse error".to_owned(), ToString::to_string);
        return Err(FormatError::ReparseFailed(msg));
    };
    if let Err(detail) = check_token_spelling_fidelity(&before.root, &after.root) {
        return Err(FormatError::TokenSpellingMismatch { detail });
    }
    if let Err(detail) = check_comment_attachment_fidelity(&before.root, &after.root) {
        return Err(FormatError::CommentMismatch { detail });
    }
    let digest_before = canon_surface(program_before);
    let digest_after = canon_surface(program_after);
    if digest_before != digest_after {
        return Err(FormatError::AstDigestMismatch {
            before: digest_before.to_string(),
            after: digest_after.to_string(),
        });
    }
    let (second, _) = format_cst_once(&after.root, run);
    if second != formatted {
        return Err(FormatError::NotIdempotent {
            detail: first_diff_line(&formatted, &second),
        });
    }
    Ok(formatted)
}
