#![forbid(unsafe_code)]
//! Self-checking, resilient, range, and cleanup entry points for the generic CST formatter.

use std::collections::BTreeSet;

use super::coverage::{GenericFmtCoverage, GenericFmtMutantKind};
use super::lower::items_in_same_group_family;
use super::policy::{CompiledFormatPolicy, cached_format_policy};
use super::print::{
    format_grammar_cst_cow, format_grammar_cst_once, format_node_ir, lint_arena_smashed_lines,
    verify_grammar_cst_idempotent,
};
use kayo_lang_core::lang::core_ir::CoreGrammar;
use kayo_lang_core::lang::cst::{
    GrammarCstResult, parse_grammar_cst_resilient, parse_grammar_cst_with_options,
    rebuild_cst_for_trivia_rewrite,
};
use kayo_lang_core::lang::cst_runtime::CompiledGrammarRuntime;
use crate::ResilientFormatResult;
use crate::lint::{SmashedLineLint, collect_fmt_off_byte_ranges_arena};
use crate::oracle::{
    check_comment_attachment_fidelity_arena, check_resilient_token_preservation_arena,
    check_token_spelling_fidelity_arena,
};
use kayo_lang_core::lang::syntax_tree::{NodeId, SyntaxArena};
use kayo_lang_core::lang::trivia::TriviaKind;

/// Detailed result of formatting a user-defined [`CoreGrammar`] source string.
#[derive(Debug, Clone)]
pub struct GenericFormatDetailed {
    /// Canonical formatted source text.
    pub formatted: String,
    /// `true` if `formatted == input` (already a fixed point).
    pub unchanged: bool,
    /// Coverage recorded across productions, `format { ... }` directives, and terminal pairs.
    pub coverage: GenericFmtCoverage,
    /// Generic `smashed-line` lints in original input `src` byte coordinates (from Pass 1).
    pub before_lints: Vec<SmashedLineLint>,
    /// Generic `smashed-line` lints emitted for crammed single-line steerable lists (in formatted coordinates).
    pub lints: Vec<SmashedLineLint>,
}


/// Single-parse entry point returning `None` if `src` fails to parse (distinguishing input parse
/// errors from formatter self-check failures without parsing twice!), and `Some(Ok(..))` /
/// `Some(Err(..))` otherwise.
pub fn try_format_grammar_source_detailed_with_lr_hits(
    g: &CoreGrammar,
    src: &str,
    lr_hits: &mut BTreeSet<String>,
) -> Option<Result<GenericFormatDetailed, String>> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let parsed =
        kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime_and_lr_hits(&rt, src, false, Some(lr_hits));
    if !parsed.is_ok() {
        return None;
    }
    Some(format_parsed_with_runtime(&rt, &policy, src, &parsed, None, true))
}

/// Formats `src` under `g` while recording both detailed formatter coverage and any resolved
/// `LR(1)` precedence/associativity conflict cells exercised during parsing.
///
/// # Errors
/// Returns an error message if `src` fails to parse or fails any preservation/idempotence check.
pub fn format_grammar_source_detailed_with_lr_hits(
    g: &CoreGrammar,
    src: &str,
    lr_hits: &mut BTreeSet<String>,
) -> Result<GenericFormatDetailed, String> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let parsed =
        kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime_and_lr_hits(&rt, src, false, Some(lr_hits));
    format_parsed_with_runtime(&rt, &policy, src, &parsed, None, true)
}

/// Topiary-inspired generic self-checking CST formatter for any user-defined [`CoreGrammar`]
/// (`FMT-1`).
///
/// # Errors
/// Returns an error message if `src` fails to parse or if the self-check oracle disagrees.
pub fn format_grammar_source(g: &CoreGrammar, src: &str) -> Result<String, String> {
    format_grammar_internal(g, src, None, false).map(|d| d.formatted)
}

/// Formatted output (`Cow::Borrowed(src)` when unchanged) paired with `(before_lints, post_lints)`.
pub type FormatCowOutput<'a> = (
    std::borrow::Cow<'a, str>,
    Vec<SmashedLineLint>,
    Vec<SmashedLineLint>,
);

/// Fast production entry point returning `Cow::Borrowed(src)` on already-canonical inputs
/// (zero output allocation) along with `(before_lints, post_lints)` without collecting coverage.
///
/// # Errors
/// Returns an error message if `src` fails to parse or fails any preservation/idempotence check.
pub fn format_grammar_source_cow_with_lints<'a>(
    g: &CoreGrammar,
    src: &'a str,
) -> Result<FormatCowOutput<'a>, String> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let before = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(&rt, src, false);
    let (cow, _, _, before_lints, lints) =
        format_parsed_cow_with_runtime(&rt, &policy, src, &before, None, false)?;
    Ok((cow, before_lints, lints))
}

/// Fast production entry point returning formatted text + lints WITHOUT collecting coverage sets
/// (eliminates 2 `String` allocations per token boundary in `kayo fmt --spec`).
///
/// # Errors
/// Returns an error message if `src` fails to parse or fails any preservation/idempotence check.
pub fn format_grammar_source_with_lints(
    g: &CoreGrammar,
    src: &str,
) -> Result<GenericFormatDetailed, String> {
    format_grammar_internal(g, src, None, false)
}

/// Extracts structural `smashed-line` lints directly in `src` byte coordinates for any
/// [`CoreGrammar`] (used by `--check --json` on dirty files and `kayo lsp`).
#[must_use]
pub fn lint_grammar_smashed_lines(g: &CoreGrammar, src: &str) -> Vec<SmashedLineLint> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let parsed = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(&rt, src, false);
    if !parsed.is_ok() {
        return Vec::new();
    }
    lint_arena_smashed_lines(&rt, &parsed, &policy, src)
}

/// Formats `src` under `g`, returning formatted output together with [`GenericFmtCoverage`] and
/// generic `smashed-line` lints (`FMT-1`/`FMT-2`).
///
/// # Errors
/// Returns an error message if `src` fails to parse or fails any preservation/idempotence check.
pub fn format_grammar_source_detailed(
    g: &CoreGrammar,
    src: &str,
) -> Result<GenericFormatDetailed, String> {
    format_grammar_internal(g, src, None, true)
}

/// Formats an already-parsed [`GrammarCstResult`] using precompiled runtime/policy tables
/// (used by both [`format_grammar_internal`] and the static `syntax.kayo` engine in `FMT-21`).
///
/// # Errors
/// Returns an error message if `before` failed to parse or any self-check invariant drifts.
pub(crate) fn format_parsed_with_runtime(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    before: &GrammarCstResult,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> Result<GenericFormatDetailed, String> {
    let (formatted, unchanged, coverage, before_lints, lints) =
        format_parsed_cow_with_runtime(rt, policy, src, before, mutant, collect_coverage)?;
    Ok(GenericFormatDetailed {
        formatted: formatted.into_owned(),
        unchanged,
        coverage,
        before_lints,
        lints,
    })
}

#[expect(
    clippy::type_complexity,
    reason = "internal tuple shared between Cow and GenericFormatDetailed wrappers"
)]
fn format_parsed_cow_with_runtime<'a>(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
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
    String,
> {
    if !before.is_ok() {
        let first = before
            .diagnostics
            .first()
            .map_or_else(|| "parse failed".to_owned(), |d| d.message.clone());
        return Err(first);
    }
    let (formatted_cow, coverage, before_lints) =
        format_grammar_cst_cow(rt, before, policy, src, mutant, collect_coverage);
    let is_unchanged = matches!(&formatted_cow, std::borrow::Cow::Borrowed(_))
        || formatted_cow.as_ref() == src;
    if is_unchanged && mutant.is_none() {
        return Ok((
            std::borrow::Cow::Borrowed(src),
            true,
            coverage,
            before_lints.clone(),
            before_lints,
        ));
    }
    let formatted = formatted_cow.into_owned();
    let trivia_only = if mutant.is_none() {
        rebuild_cst_for_trivia_rewrite(rt, before, &formatted)
    } else {
        None
    };
    let after = if let Some(after) = trivia_only {
        after
    } else {
        reparse_and_check_tokens(rt, policy, src, before, &formatted)?
    };
    if let Err(detail) =
        check_comment_attachment_fidelity_arena(&before.arena, &after.arena, policy.separators())
    {
        return Err(format!(
            "generic formatter self-check failed: comments changed ({detail})"
        ));
    }
    if let Err(detail) =
        crate::oracle::check_verbatim_regions_fidelity_arena(&before.arena, &after.arena)
    {
        return Err(format!(
            "generic formatter self-check failed: verbatim region drifted ({detail})"
        ));
    }
    let after_lints = verify_grammar_cst_idempotent(rt, &after, policy, &formatted, mutant)
        .map_err(|detail| {
            format!("generic formatter self-check failed: output is not idempotent ({detail})")
        })?;
    let unchanged = formatted == src;
    Ok((
        std::borrow::Cow::Owned(formatted),
        unchanged,
        coverage,
        before_lints,
        after_lints,
    ))
}

/// Full verification path: reparses `formatted` and checks token spelling, falling back to AST
/// equivalence when only steerable trailing separators were inserted or removed.
fn reparse_and_check_tokens(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    before: &GrammarCstResult,
    formatted: &str,
) -> Result<GrammarCstResult, String> {
    let after = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(rt, formatted, false);
    if !after.is_ok() {
        let diag = after
            .diagnostics
            .first()
            .map_or_else(|| "unknown".to_owned(), |d| d.message.clone());
        return Err(format!(
            "generic formatter self-check failed: output did not re-parse ({diag}):\n{formatted}"
        ));
    }
    let tokens_identical =
        check_token_spelling_fidelity_arena(&before.arena, &after.arena, &policy.separators)
            .map_err(|detail| {
                format!("generic formatter self-check failed: token spelling drifted ({detail})")
            })?;
    if !tokens_identical && !ast_valid_after_separator_change(rt, src, formatted) {
        return Err("generic formatter self-check failed: AST drifted".to_owned());
    }
    Ok(after)
}

/// Verifies AST equivalence when token spelling changed only in `policy.separators()` (only
/// invoked after `check_token_spelling_fidelity_arena` already proved all non-separator tokens are
/// identical, so grammars without user AST actions or with `(None, None)` ASTs pass in `O(1)`).
fn ast_valid_after_separator_change(
    rt: &CompiledGrammarRuntime,
    src: &str,
    formatted: &str,
) -> bool {
    let has_user_actions = rt.table.cfg.prods.iter().any(|p| {
        matches!(
            p.action,
            kayo_lang_core::lang::grammar_lr::CfgAction::UserRule { .. }
        )
    });
    if !has_user_actions {
        return true;
    }
    let before_ast = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(rt, src, true);
    let after_ast = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(rt, formatted, true);
    match (before_ast.ast.as_ref(), after_ast.ast.as_ref()) {
        (Some(b), Some(a)) => b == a || asts_equivalent_modulo_trailing_sep(Some(b), Some(a)),
        (None, None) => true,
        _ => false,
    }
}

/// Resilient generic CST formatter for LSP / mid-edit buffers: formats valid subtrees cleanly
/// while preserving CPCT+ `Error` subtrees verbatim, falling back to `src` if comments or pass-2
/// idempotence drift.
#[must_use]
pub fn format_grammar_resilient(g: &CoreGrammar, src: &str) -> ResilientFormatResult {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let parsed = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(&rt, src, false);
    format_resilient_from_parsed(&rt, &policy, src, &parsed)
}

#[doc(hidden)]
pub fn format_resilient_from_parsed(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    parsed: &GrammarCstResult,
) -> ResilientFormatResult {
    let had_errors = !parsed.is_ok();
    if !had_errors {
        return match format_parsed_with_runtime(rt, policy, src, parsed, None, false) {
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
    let (candidate, _, _) = format_grammar_cst_once(rt, parsed, policy, src, None, false);
    if candidate == src {
        return ResilientFormatResult {
            formatted: candidate,
            had_errors,
            preserved_error_nodes: parsed.diagnostics.len(),
        };
    }
    let reparsed = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(rt, &candidate, false);
    if check_resilient_token_preservation_arena(&parsed.arena, &reparsed.arena, &policy.separators)
        .is_ok()
        && check_comment_attachment_fidelity_arena(
            &parsed.arena,
            &reparsed.arena,
            policy.separators(),
        )
        .is_ok()
        && crate::oracle::check_verbatim_regions_fidelity_arena(
            &parsed.arena,
            &reparsed.arena,
        )
        .is_ok()
        && verify_grammar_cst_idempotent(rt, &reparsed, policy, &candidate, None).is_ok()
    {
        return ResilientFormatResult {
            formatted: candidate,
            had_errors,
            preserved_error_nodes: parsed.diagnostics.len(),
        };
    }
    ResilientFormatResult {
        formatted: src.to_owned(),
        had_errors,
        preserved_error_nodes: parsed.diagnostics.len(),
    }
}

/// Range-based generic CST formatter for LSP `textDocument/rangeFormatting`.
///
/// Uses strict half-open byte range overlap (`off < clamped_end && end > start_byte`), honors
/// enclosing `// kayo-fmt: off` regions, skips error subtrees, and verifies comment preservation +
/// re-parse before returning an edit.
///
/// # Errors
/// Returns an error message if range formatting fails verification.
pub fn format_grammar_range(
    g: &CoreGrammar,
    src: &str,
    start_byte: usize,
    end_byte: usize,
) -> Result<Option<(usize, usize, String)>, String> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let parsed = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(&rt, src, false);
    Ok(format_range_from_parsed(
        &rt,
        &policy,
        src,
        &parsed,
        start_byte,
        end_byte,
    ))
}

#[expect(
    clippy::too_many_lines,
    reason = "snaps byte range to top-level declarations, formats with line/blank_line mode, and runs all 6 oracle checks"
)]
#[doc(hidden)]
pub fn format_range_from_parsed(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    parsed: &GrammarCstResult,
    start_byte: usize,
    end_byte: usize,
) -> Option<(usize, usize, String)> {
    if src.is_empty() || start_byte >= end_byte || start_byte >= src.len() {
        return None;
    }
    let clamped_end = end_byte.min(src.len());
    let off_ranges = collect_fmt_off_byte_ranges_arena(&parsed.arena);
    if off_ranges
        .iter()
        .any(|&(os, oe)| start_byte >= os && clamped_end <= oe)
    {
        return None;
    }

    let mut items: Vec<(NodeId, TopLevelJoin)> = Vec::new();
    collect_top_level_items_with_mode(
        parsed,
        policy,
        parsed.arena.root,
        TopLevelJoin::Inline,
        &mut items,
    );
    let mut selected: Vec<(usize, usize, NodeId, TopLevelJoin)> = Vec::new();
    for (item, item_join) in items {
        let item_start = item_range_start(&parsed.arena, item);
        let item_end = item_range_end(&parsed.arena, item);
        if item_start < clamped_end && item_end > start_byte {
            let (ts, te) = parsed.arena.node_trimmed_range(item);
            if off_ranges.iter().any(|&(os, oe)| ts < oe && te > os) {
                return None;
            }
            if parsed.arena.node(item).has_error() {
                return None;
            }
            selected.push((item_start, item_end, item, item_join));
        }
    }
    if selected.is_empty() {
        return None;
    }
    let snap_start = selected[0].0;
    let snap_end = selected[selected.len() - 1].1;
    let orig_slice = src.get(snap_start..snap_end).unwrap_or("");
    let mut out = String::new();
    for (idx, &(_, _, item, item_join)) in selected.iter().enumerate() {
        if idx > 0 {
            let author_blank = parsed
                .arena
                .first_token(item)
                .is_some_and(|t| parsed.arena.token(t).has_leading_blank_line());
            let grouped = items_in_same_group_family(&parsed.arena, policy, selected[idx - 1].2, item);
            match item_join {
                TopLevelJoin::Inline => out.push(' '),
                TopLevelJoin::Line => {
                    if author_blank {
                        out.push_str("\n\n");
                    } else {
                        out.push('\n');
                    }
                }
                TopLevelJoin::BlankLine => {
                    if grouped && !author_blank {
                        out.push('\n');
                    } else {
                        out.push_str("\n\n");
                    }
                }
            }
        }
        let formatted_node = format_node_ir(rt, parsed, policy, src, item, &off_ranges);
        let chunk = formatted_node.trim_end_matches('\n');
        out.push_str(chunk);
    }
    if out == orig_slice {
        return None;
    }
    let mut candidate = String::with_capacity(src.len() + out.len());
    candidate.push_str(&src[..snap_start]);
    candidate.push_str(&out);
    candidate.push_str(&src[snap_end..]);
    let after = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(rt, &candidate, false);
    if parsed.is_ok() {
        if !after.is_ok() {
            return None;
        }
        match check_token_spelling_fidelity_arena(&parsed.arena, &after.arena, policy.separators())
        {
            Ok(true) => {}
            Ok(false) => {
                if !ast_valid_after_separator_change(rt, src, &candidate) {
                    return None;
                }
            }
            Err(_) => return None,
        }
    } else if check_resilient_token_preservation_arena(
        &parsed.arena,
        &after.arena,
        policy.separators(),
    )
    .is_err()
    {
        return None;
    }
    if check_comment_attachment_fidelity_arena(&parsed.arena, &after.arena, policy.separators())
        .is_err()
    {
        return None;
    }
    if crate::oracle::check_verbatim_regions_fidelity_arena(&parsed.arena, &after.arena)
        .is_err()
    {
        return None;
    }
    Some((snap_start, snap_end, out))
}

fn item_range_start(arena: &SyntaxArena, item: NodeId) -> usize {
    let (ts, _) = arena.node_trimmed_range(item);
    let Some(first) = arena.first_token(item) else {
        return ts;
    };
    let leading = arena.token_leading(first);
    if let Some(first_cmt_idx) = leading.iter().position(|tr| tr.is_comment()) {
        // Walk backwards across horizontal indentation on the first comment's own line,
        // without swallowing any preceding blank lines.
        let mut start_idx = first_cmt_idx;
        while start_idx > 0 && leading[start_idx - 1].kind == TriviaKind::Whitespace {
            start_idx -= 1;
        }
        return leading[start_idx].start as usize;
    }
    // No leading comments: include leading horizontal indentation on the item's own line
    // (after any preceding newline), without swallowing any blank lines above the item.
    let mut start_off = ts;
    for tr in leading.iter().rev() {
        if tr.kind == TriviaKind::Whitespace {
            start_off = tr.start as usize;
        } else {
            break;
        }
    }
    start_off
}

fn item_range_end(arena: &SyntaxArena, item: NodeId) -> usize {
    let (_, te) = arena.node_trimmed_range(item);
    let Some(last) = arena.last_token(item) else {
        return te;
    };
    let trailing = arena.token_trailing(last);
    if let Some(last_cmt) = trailing.iter().rev().find(|tr| tr.is_comment()) {
        return (last_cmt.start + last_cmt.len) as usize;
    }
    te
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TopLevelJoin {
    Inline,
    Line,
    BlankLine,
}

pub(super) fn collect_top_level_items(
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    out: &mut Vec<NodeId>,
) {
    let mut with_mode = Vec::new();
    collect_top_level_items_with_mode(cst, policy, node, TopLevelJoin::Inline, &mut with_mode);
    out.extend(with_mode.into_iter().map(|(id, _)| id));
}

fn collect_top_level_items_with_mode(
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    mut cur_join: TopLevelJoin,
    out: &mut Vec<(NodeId, TopLevelJoin)>,
) {
    let has_blocking_policy = |kind: kayo_lang_core::lang::syntax_tree::SyntaxKind| -> bool {
        policy.prod_info_for(kind).is_some_and(|(prod_idx, pf)| {
            (pf.flags
                & (super::policy::PF_MAYBE_STEERABLE
                    | super::policy::PF_VERBATIM
                    | super::policy::PF_INLINE
                    | super::policy::PF_TIGHT
                    | super::policy::PF_BLOCK))
                != 0
                || pf.scope_ids != [super::policy::NO_SCOPE, super::policy::NO_SCOPE]
                || policy
                    .prod_child_actions
                    .get(prod_idx)
                    .is_some_and(|acts| {
                        acts.iter()
                            .any(|&(a, _)| a == super::policy::ChildBindingAction::Indent)
                    })
        })
    };
    let is_unwrappable_list = |kind: kayo_lang_core::lang::syntax_tree::SyntaxKind| -> bool {
        if has_blocking_policy(kind) {
            return false;
        }
        cst.prod_info(kind).is_some_and(|m| {
            m.is_recursive_list
                && m.default_sep.is_none()
                && !matches!(
                    m.ebnf_list,
                    kayo_lang_core::lang::cst::EbnfListKind::Sep(_)
                        | kayo_lang_core::lang::cst::EbnfListKind::SepTrailing(_)
                )
        })
    };
    let node_kind = cst.arena.node(node).kind;
    if has_blocking_policy(node_kind) {
        if cst.arena.node(node).full_len > 0 {
            out.push((node, cur_join));
        }
        return;
    }
    if let Some((_, pf)) = policy.prod_info_for(node_kind)
        && (pf.flags & super::policy::PF_LINE_NT) != 0
    {
        cur_join = TopLevelJoin::Line;
    }
    for (ci, &el) in cst.arena.node_children(node).iter().enumerate() {
        if let Some(child) = el.as_node() {
            let cn = cst.arena.node(child);
            let is_wrapper = is_unwrappable_list(cn.kind)
                || (node == cst.arena.root
                    && !has_blocking_policy(cn.kind)
                    && cst
                        .arena
                        .node_children(child)
                        .iter()
                        .all(|&gc| gc.as_node().is_some())
                    && cst.arena.node_children(child).iter().any(|&gc| {
                        gc.as_node()
                            .is_some_and(|gcn| is_unwrappable_list(cst.arena.node(gcn).kind))
                    }));
            if is_wrapper {
                let mut child_join = cur_join;
                if let Some((prod_idx, _)) = policy.prod_info_for(node_kind)
                    && let Some(acts) = policy.prod_child_actions.get(prod_idx)
                {
                    match acts.get(ci).map(|&(a, _)| a) {
                        Some(super::policy::ChildBindingAction::Line) => {
                            child_join = TopLevelJoin::Line;
                        }
                        Some(super::policy::ChildBindingAction::BlankLine) => {
                            child_join = TopLevelJoin::BlankLine;
                        }
                        _ => {}
                    }
                }
                collect_top_level_items_with_mode(cst, policy, child, child_join, out);
            } else if cn.full_len > 0 {
                out.push((child, cur_join));
            }
        }
    }
}

/// Formats `src` under `g` with a deliberate [`GenericFmtMutantKind`] fault injected (`FMT-2`).
///
/// # Errors
/// Returns an error message when parsing fails or the self-check oracle kills the mutant.
pub fn format_grammar_source_with_mutant(
    g: &CoreGrammar,
    src: &str,
    mutant: GenericFmtMutantKind,
) -> Result<String, String> {
    format_grammar_internal(g, src, Some(mutant), false).map(|d| d.formatted)
}

/// Compiler-verified cleanup for any user-defined [`CoreGrammar`] (`FMT-13`): expands every
/// generic [`SmashedLineLint`] single-line steerable list to fixed point (handling nested and
/// undelimited steerable lists!) and verifies AST equality + re-parse + idempotence.
///
/// # Errors
/// Returns an error message on parse failure or AST drift.
pub fn expand_grammar_smashed_lines(g: &CoreGrammar, src: &str) -> Result<(String, usize), String> {
    let initial = format_grammar_source_with_lints(g, src)?;
    if initial.lints.is_empty() {
        return Ok((initial.formatted, 0));
    }
    let mut current = initial.formatted.clone();
    let mut total_expanded = 0usize;
    for _pass in 0..8 {
        let det = format_grammar_source_with_lints(g, &current)?;
        if det.lints.is_empty() {
            break;
        }
        let mut edited = det.formatted.clone();
        let mut edits: Vec<(usize, usize, String)> = det
            .lints
            .iter()
            .filter_map(|l| l.fix.as_ref().map(|f| (f.start, f.end, f.replacement.clone())))
            .collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.0));
        let mut pass_count = 0usize;
        for (s, e, repl) in edits {
            if s <= e
                && e <= edited.len()
                && edited.is_char_boundary(s)
                && edited.is_char_boundary(e)
            {
                edited.replace_range(s..e, &repl);
                pass_count += 1;
            }
        }
        if pass_count == 0 {
            break;
        }
        let next = format_grammar_source_with_lints(g, &edited)?.formatted;
        if next == current {
            break;
        }
        total_expanded += pass_count;
        current = next;
    }
    let before_cst = parse_grammar_cst_resilient(g, &initial.formatted);
    let after_cst = parse_grammar_cst_resilient(g, &current);
    if before_cst.ast != after_cst.ast
        && !asts_equivalent_modulo_trailing_sep(before_cst.ast.as_ref(), after_cst.ast.as_ref())
    {
        return Err("generic expand-smashed drifted AST".to_owned());
    }
    Ok((current, total_expanded))
}

fn format_grammar_internal(
    g: &CoreGrammar,
    src: &str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> Result<GenericFormatDetailed, String> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let before = parse_grammar_cst_with_options(g, src, false);
    format_parsed_with_runtime(&rt, &policy, src, &before, mutant, collect_coverage)
}


/// Compares two reduced grammar ASTs allowing structural trailing-separator list normalization
/// (any enum's 1-arg singleton constructor vs 2-arg cons onto a 0-arg nil constructor of the same
/// enum, without hardcoding variant names).
fn asts_equivalent_modulo_trailing_sep(
    a: Option<&kayo_lang_core::lang::val::Val>,
    b: Option<&kayo_lang_core::lang::val::Val>,
) -> bool {
    use kayo_lang_core::lang::val::{CtorVal, Val};
    fn eq(a: &Val, b: &Val) -> bool {
        if a == b {
            return true;
        }
        match (a, b) {
            (Val::List(xs), Val::List(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| eq(x, y))
            }
            (Val::Tuple(a1, a2), Val::Tuple(b1, b2)) => eq(a1, b1) && eq(a2, b2),
            (Val::Some(x), Val::Some(y)) => eq(x, y),
            (Val::Ctor(cv), Val::Ctor(cv2)) if cv.enum_name == cv2.enum_name => {
                let CtorVal { enum_name: e1, variant: v1, args: a1 } = &**cv;
                let CtorVal { variant: v2, args: a2, .. } = &**cv2;
                if v1 == v2 && a1.len() == a2.len() {
                    return a1.iter().zip(a2).all(|(x, y)| eq(x, y));
                }
                let is_cons_nil = |args: &[Val], single: &[Val]| {
                    args.len() == 2
                        && single.len() == 1
                        && matches!(&args[1], Val::Ctor(cv) if &cv.enum_name == e1 && cv.args.is_empty())
                        && eq(&args[0], &single[0])
                };
                is_cons_nil(a1, a2) || is_cons_nil(a2, a1)
            }
            _ => false,
        }
    }
    match (a, b) {
        (Some(va), Some(vb)) => eq(va, vb),
        (None, None) => true,
        _ => false,
    }
}
