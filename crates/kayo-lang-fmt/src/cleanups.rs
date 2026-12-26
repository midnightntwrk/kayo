#![forbid(unsafe_code)]
//! Compiler-verified optional cleanups (`FMT-8`, `FMT-19`/`FMT-21`): `--expand-smashed` and
//! `--sort-imports`, running directly over Wave B's unified flat [`SyntaxArena`].
//!
//! Both rewrites are strictly opt-in and guarded by semantic invariance verification so they can
//! never silently alter `canon_surface`, `world1_digest`, import multisets, or comments.

use super::lint::{arena_token_leading_fmt_toggle, update_fmt_off_from_arena_child};
use super::{FormatError, format_source, format_source_with_lints, parse_kayo_cst};
use kayo_lang_core::lang::ast::{Program, TopItem};
use kayo_lang_core::lang::cst::GrammarCstResult;
use kayo_lang_core::lang::hash::canon_surface;
use kayo_lang_core::lang::parser::parse_program;
use kayo_lang_core::lang::span::{LangError, Span};
use kayo_lang_core::lang::syntax_tree::{ArenaChild, NodeId, SyntaxArena};

/// Compiler-verified cleanup (`FMT-8` / Bug #13 fix): expands every [`super::SmashedLineLint`]
/// single-line steerable list to fixed point (supporting nested & undelimited steerable lists via
/// structured `LintTextEdit` fixes) and verifies `world1_digest` invariance.
///
/// # Errors
/// Returns [`FormatError`] on parse failure or semantic digest drift.
pub fn expand_smashed_lines(src: &str) -> Result<(String, usize), FormatError> {
    let initial = format_source_with_lints(src)?;
    if initial.lints.is_empty() {
        return Ok((initial.formatted, 0));
    }
    let mut current = initial.formatted.clone();
    let mut total_expanded = 0usize;
    for _pass in 0..8 {
        let det = format_source_with_lints(&current)?;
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
        let next = format_source(&edited)?;
        if next == current {
            break;
        }
        total_expanded += pass_count;
        current = next;
    }
    verify_world1_invariance(&initial.formatted, &current)?;
    Ok((current, total_expanded))
}

/// Compiler-verified cleanup (`FMT-8` / Bug #15 fixes): sorts contiguous runs of top-level
/// `import` declarations alphabetically by module path while preserving file-header comments,
/// blank-line group boundaries, `// kayo-fmt: off` regions (never swallowing post-`fmt_off` runs!),
/// multi-line & trailing-comma `ImportList` steering, and EOF `//` comments; sorts identifiers
/// inside comment-free `import m::{b, a};`; and verifies both `world1_digest` and unconditional
/// import-multiset + non-import-AST + comment-multiset invariance.
///
/// # Errors
/// Returns [`FormatError`] on parse failure or semantic/comment drift.
pub fn sort_imports(src: &str) -> Result<(String, bool), FormatError> {
    let parsed = parse_kayo_cst(src);
    if !parsed.is_ok() {
        let err = parse_program(src).err().unwrap_or_else(|| {
            LangError::parse(Span::new(0, 0, 1, 1), "parse failed")
        });
        return Err(FormatError::InputParse(err));
    }

    let mut top_items: Vec<NodeId> = Vec::new();
    collect_top_level_nodes(&parsed, parsed.arena.root, &mut top_items);
    let arena = &parsed.arena;

    let mut out = String::with_capacity(src.len() + 32);
    let mut cursor = 0usize;
    let mut i = 0usize;
    let mut changed = false;
    let mut fmt_off = false;

    while i < top_items.len() {
        let node = top_items[i];
        let (ns, ne) = arena.node_full_range(node);
        if ns > cursor {
            out.push_str(&src[cursor..ns]);
        }

        let is_import = is_import_top_item(&parsed, node);
        if !is_import {
            fmt_off = update_fmt_off_from_arena_child(arena, ArenaChild::node(node), fmt_off);
            out.push_str(&src[ns..ne]);
            cursor = ne;
            i += 1;
            continue;
        }

        // Bug #15 fix: if already inside `fmt_off` OR this import opens `fmt_off`, emit it
        // verbatim and advance one item at a time so post-`fmt_on` runs are NEVER swallowed!
        let lead_toggle = arena
            .first_token(node)
            .and_then(|t| arena_token_leading_fmt_toggle(arena, t));
        if lead_toggle == Some(false) {
            fmt_off = false;
        }
        if fmt_off || lead_toggle == Some(true) {
            fmt_off = update_fmt_off_from_arena_child(arena, ArenaChild::node(node), true);
            out.push_str(&src[ns..ne]);
            cursor = ne;
            i += 1;
            continue;
        }

        // Collect a contiguous active run of `Import` items, stopping on blank lines or `fmt_off`.
        let run_start = i;
        let mut emitted_verbatim = false;
        while i < top_items.len() {
            let cand = top_items[i];
            if !is_import_top_item(&parsed, cand) {
                break;
            }
            if i > run_start
                && arena
                    .first_token(cand)
                    .is_some_and(|t| arena.token(t).has_leading_blank_line())
            {
                break;
            }
            let cand_lead = arena
                .first_token(cand)
                .and_then(|t| arena_token_leading_fmt_toggle(arena, t));
            if cand_lead == Some(true) {
                break;
            }
            let after_cand =
                update_fmt_off_from_arena_child(arena, ArenaChild::node(cand), false);
            let has_internal_fmt_off = node_contains_fmt_off_toggle(arena, cand);
            if after_cand || has_internal_fmt_off {
                // This import enters `// kayo-fmt: off` (trailing or mid-import); stop before
                // including it if we already have items, or emit it verbatim.
                if i == run_start {
                    fmt_off = after_cand;
                    emitted_verbatim = true;
                    let (cs, ce) = arena.node_full_range(cand);
                    out.push_str(&src[cs..ce]);
                    cursor = ce;
                    i += 1;
                }
                break;
            }
            i += 1;
        }

        if i > run_start && !emitted_verbatim && !fmt_off {
            if emit_sorted_import_run(&parsed, &top_items[run_start..i], run_start == 0, &mut out) {
                changed = true;
            }
            let (_, last_end) = arena.node_full_range(top_items[i - 1]);
            cursor = last_end;
        }
    }

    if cursor < src.len() {
        out.push_str(&src[cursor..]);
    }

    let formatted = format_source(&out)?;
    if changed {
        verify_world1_invariance(src, &formatted)?;
        let after_parsed = parse_kayo_cst(&formatted);
        verify_import_sort_invariance(src, &parsed, &formatted, &after_parsed)?;
    }
    let did_change = changed || formatted != src;
    Ok((formatted, did_change))
}

fn node_contains_fmt_off_toggle(arena: &SyntaxArena, node: NodeId) -> bool {
    let nd = arena.node(node);
    if !nd.has_comments() || nd.first_tok == kayo_lang_core::lang::syntax_tree::ARENA_NO_TOKEN {
        return false;
    }
    let src = arena.source();
    for idx in (nd.first_tok as usize)..=(nd.last_tok as usize) {
        let tid = kayo_lang_core::lang::syntax_tree::TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
        if arena
            .token_leading(tid)
            .iter()
            .chain(arena.token_trailing(tid))
            .any(|tr| tr.is_comment() && super::lint::comment_toggles_fmt(tr.text(src)) == Some(true))
        {
            return true;
        }
    }
    false
}

fn collect_top_level_nodes(cst: &GrammarCstResult, node: NodeId, out: &mut Vec<NodeId>) {
    for &el in cst.arena.node_children(node) {
        if let Some(child) = el.as_node() {
            let cn = cst.arena.node(child);
            let is_wrapper = cst.prod_info(cn.kind).is_some_and(|m| {
                m.is_recursive_list || m.nonterm == "KProgram" || m.nonterm.starts_with("__many")
            });
            if is_wrapper {
                collect_top_level_nodes(cst, child, out);
            } else if cn.full_len > 0 {
                out.push(child);
            }
        }
    }
}

fn is_import_top_item(cst: &GrammarCstResult, node: NodeId) -> bool {
    cst.prod_info(cst.arena.node(node).kind)
        .and_then(|m| m.ctor.as_deref())
        == Some("KTopItem::Import")
}

fn emit_sorted_import_run(
    cst: &GrammarCstResult,
    run: &[NodeId],
    at_file_start: bool,
    out: &mut String,
) -> bool {
    let arena = &cst.arena;
    let mut changed = false;
    let other_has_leading_comment = run[1..].iter().any(|&item| {
        arena
            .first_token(item)
            .is_some_and(|t| arena.token(t).has_leading_comment())
    });
    let (run_prefix, first_strip_len) = extract_pinned_header_prefix(
        arena,
        run[0],
        at_file_start,
        at_file_start && !other_has_leading_comment,
    );
    out.push_str(&run_prefix);

    let mut entries: Vec<(String, String, String)> = Vec::with_capacity(run.len());
    for (offset_in_run, &item) in run.iter().enumerate() {
        let raw_full = arena.node_full_text(item);
        let strip = if offset_in_run == 0 {
            first_strip_len
        } else {
            0
        };
        let raw = &raw_full[strip.min(raw_full.len())..];
        let (mod_key, items_key, mut sorted_text) = sort_single_import_node(cst, item, raw, strip);
        if sorted_text != raw {
            changed = true;
        }
        if !sorted_text.ends_with('\n') {
            sorted_text.push('\n');
        }
        entries.push((mod_key, items_key, sorted_text));
    }

    let orig_order = entries.clone();
    // Bug #15 fix: sort by `(module_path, sorted_items_key)` — deterministic even for duplicate
    // module imports with different item lists or comments!
    entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    if entries != orig_order {
        changed = true;
    }
    for (_, _, text) in entries {
        out.push_str(&text);
    }
    changed
}

fn extract_pinned_header_prefix(
    arena: &SyntaxArena,
    node: NodeId,
    at_file_start: bool,
    pin_line1_header: bool,
) -> (String, usize) {
    let Some(first) = arena.first_token(node) else {
        return (String::new(), 0);
    };
    let src = arena.source();
    let mut byte_pos = 0usize;
    let mut last_blank_end = 0usize;
    let mut consecutive_newlines = 0usize;
    let mut saw_comment = false;
    let mut last_comment_line_end = 0usize;
    let mut pending_comment_nl = false;
    let mut last_fmt_toggle_end = 0usize;
    let mut pending_toggle_nl = false;

    for &tr in arena.token_leading(first) {
        byte_pos += tr.len as usize;
        if tr.is_newline() {
            consecutive_newlines += 1;
            if pending_comment_nl {
                last_comment_line_end = byte_pos;
                pending_comment_nl = false;
            }
            if pending_toggle_nl {
                last_fmt_toggle_end = byte_pos;
                pending_toggle_nl = false;
            }
            if (!at_file_start && !saw_comment && consecutive_newlines >= 1)
                || consecutive_newlines >= 2
            {
                last_blank_end = byte_pos;
            }
        } else if tr.is_comment() {
            saw_comment = true;
            consecutive_newlines = 0;
            pending_comment_nl = true;
            last_comment_line_end = byte_pos;
            if super::lint::comment_toggles_fmt(tr.text(src)).is_some() {
                pending_toggle_nl = true;
                last_fmt_toggle_end = byte_pos;
            }
        }
    }

    let cut = if last_fmt_toggle_end > last_blank_end {
        last_fmt_toggle_end
    } else if last_blank_end > 0 {
        last_blank_end
    } else if pin_line1_header && saw_comment {
        last_comment_line_end
    } else {
        0
    };
    if cut == 0 {
        return (String::new(), 0);
    }
    let mut prefix = String::with_capacity(cut);
    let mut rem = cut;
    for &tr in arena.token_leading(first) {
        if rem == 0 {
            break;
        }
        let txt = tr.text(src);
        let take = txt.len().min(rem);
        prefix.push_str(&txt[..take]);
        rem -= take;
    }
    (prefix, cut)
}

fn sort_single_import_node(
    cst: &GrammarCstResult,
    node: NodeId,
    raw: &str,
    strip_leading: usize,
) -> (String, String, String) {
    let arena = &cst.arena;
    let nd = arena.node(node);
    let mut mod_key = String::new();
    let mut items_key = String::new();
    if nd.first_tok != kayo_lang_core::lang::syntax_tree::ARENA_NO_TOKEN {
        let mut saw_import = false;
        let mut in_braces = false;
        for idx in (nd.first_tok as usize)..=(nd.last_tok as usize) {
            let txt = arena.token_text(kayo_lang_core::lang::syntax_tree::TokenId(
                u32::try_from(idx).unwrap_or(u32::MAX),
            ));
            if !saw_import {
                if txt == "import" {
                    saw_import = true;
                }
                continue;
            }
            if txt == "{" {
                in_braces = true;
                continue;
            }
            if txt == "}" || txt == ";" {
                break;
            }
            if in_braces {
                if txt != "," {
                    if !items_key.is_empty() {
                        items_key.push(',');
                    }
                    items_key.push_str(txt);
                }
            } else {
                mod_key.push_str(txt);
            }
        }
    }

    if let Some(stripped) = mod_key.strip_suffix("::") {
        mod_key.truncate(stripped.len());
    }

    // Locate optional `KOptImportList` (`:: { ... }`) child; if comment-free, sort its names
    // preserving multi-line layout AND trailing-comma steering (Bug #15 fix!).
    let mut opt_list_node = None;
    for &el in arena.node_children(node) {
        if let Some(cid) = el.as_node()
            && cst
                .prod_info(arena.node(cid).kind)
                .is_some_and(|m| m.nonterm == "KOptImportList")
            && !arena.node(cid).has_comments()
        {
            opt_list_node = Some(cid);
            break;
        }
    }

    let Some(list_node) = opt_list_node else {
        return (mod_key, items_key, raw.to_owned());
    };
    let Some((sorted_list_str, sorted_items_key)) = rebuild_sorted_opt_import_list(arena, list_node)
    else {
        return (mod_key, items_key, raw.to_owned());
    };

    let (node_start, _) = arena.node_full_range(node);
    let (list_start, list_end) = arena.node_full_range(list_node);
    let rel_start = list_start.saturating_sub(node_start + strip_leading);
    let rel_end = list_end.saturating_sub(node_start + strip_leading);
    if rel_start <= rel_end && rel_end <= raw.len() {
        let mut rebuilt = String::with_capacity(raw.len() + 8);
        rebuilt.push_str(&raw[..rel_start]);
        rebuilt.push_str(&sorted_list_str);
        rebuilt.push_str(&raw[rel_end..]);
        return (mod_key, sorted_items_key, rebuilt);
    }
    (mod_key, items_key, raw.to_owned())
}

fn rebuild_sorted_opt_import_list(
    arena: &SyntaxArena,
    list_node: NodeId,
) -> Option<(String, String)> {
    let nd = arena.node(list_node);
    if nd.first_tok == kayo_lang_core::lang::syntax_tree::ARENA_NO_TOKEN {
        return None;
    }
    let first = nd.first_tok as usize;
    let last = nd.last_tok as usize;

    let mut open_idx = None;
    let mut close_idx = None;
    let mut names: Vec<&str> = Vec::new();
    for idx in first..=last {
        let tid = kayo_lang_core::lang::syntax_tree::TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
        let txt = arena.token_text(tid);
        if txt == "{" && open_idx.is_none() {
            open_idx = Some(idx);
        } else if txt == "}" {
            close_idx = Some(idx);
            break;
        } else if open_idx.is_some() && txt != "," && !txt.is_empty() {
            names.push(txt);
        }
    }
    let (open_idx, close_idx) = (open_idx?, close_idx?);
    if names.len() <= 1 {
        return None;
    }
    names.sort_unstable();
    let sorted_items_key = names.join(",");

    let raw_full = arena.node_full_text(list_node);
    let is_multiline = raw_full.contains('\n');
    let has_trailing_comma = close_idx > open_idx + 1
        && arena.token_text(kayo_lang_core::lang::syntax_tree::TokenId(
            u32::try_from(close_idx - 1).unwrap_or(u32::MAX),
        )) == ",";

    let (node_start, _) = arena.node_full_range(list_node);
    let open_tid = kayo_lang_core::lang::syntax_tree::TokenId(u32::try_from(open_idx).unwrap_or(u32::MAX));
    let close_tid = kayo_lang_core::lang::syntax_tree::TokenId(u32::try_from(close_idx).unwrap_or(u32::MAX));
    let (_, open_text_end) = arena.token_trimmed_range(open_tid);
    let (close_text_start, _) = arena.token_trimmed_range(close_tid);
    let (_, close_full_end) = arena.token_full_range(close_tid);

    let mut out = String::with_capacity(raw_full.len() + 8);
    // Everything before and including `{` text (`:: {`).
    out.push_str(&arena.source()[node_start..open_text_end]);
    if is_multiline || has_trailing_comma {
        out.push('\n');
        for (idx, name) in names.iter().enumerate() {
            out.push_str("    ");
            out.push_str(name);
            if idx + 1 < names.len() || has_trailing_comma {
                out.push(',');
            }
            out.push('\n');
        }
    } else {
        out.push_str(&names.join(", "));
    }
    // Closing `}` text + its trailing trivia.
    out.push_str(&arena.source()[close_text_start..close_full_end]);
    Some((out, sorted_items_key))
}

fn verify_world1_invariance(before_src: &str, after_src: &str) -> Result<(), FormatError> {
    if let Ok(c_before) = kayo_lang_core::lang::elaborate_spec(before_src) {
        let c_after = kayo_lang_core::lang::elaborate_spec(after_src).map_err(|err| {
            FormatError::ReparseFailed(format!("cleanup broke elaboration: {err}"))
        })?;
        let d_before = kayo_lang_core::lang::core_hash::compute_digest_table(&c_before).world1_digest;
        let d_after = kayo_lang_core::lang::core_hash::compute_digest_table(&c_after).world1_digest;
        if d_before != d_after {
            return Err(FormatError::AstDigestMismatch {
                before: d_before.to_string(),
                after: d_after.to_string(),
            });
        }
    }
    Ok(())
}

fn verify_import_sort_invariance(
    before_src: &str,
    before: &GrammarCstResult,
    after_src: &str,
    after: &GrammarCstResult,
) -> Result<(), FormatError> {
    let Ok(prog_before) = parse_program(before_src) else {
        return Ok(());
    };
    let prog_after = parse_program(after_src).map_err(|e| {
        FormatError::ReparseFailed(format!("sort_imports output failed to re-parse: {e}"))
    })?;

    let imp_before = extract_import_multiset(&prog_before);
    let imp_after = extract_import_multiset(&prog_after);
    if imp_before != imp_after {
        return Err(FormatError::AstDigestMismatch {
            before: format!("imports({imp_before:?})"),
            after: format!("imports({imp_after:?})"),
        });
    }

    let stripped_before = strip_imports_for_digest(&prog_before);
    let stripped_after = strip_imports_for_digest(&prog_after);
    let db = canon_surface(&stripped_before);
    let da = canon_surface(&stripped_after);
    if db != da {
        return Err(FormatError::AstDigestMismatch {
            before: db.to_string(),
            after: da.to_string(),
        });
    }

    let mut cb: Vec<String> = before
        .arena
        .comment_attachments()
        .into_iter()
        .map(|c| c.text)
        .collect();
    let mut ca: Vec<String> = after
        .arena
        .comment_attachments()
        .into_iter()
        .map(|c| c.text)
        .collect();
    cb.sort();
    ca.sort();
    if cb != ca {
        return Err(FormatError::CommentMismatch {
            detail: format!("sort_imports altered comments: {} -> {}", cb.len(), ca.len()),
        });
    }
    Ok(())
}

fn extract_import_multiset(prog: &Program) -> Vec<(String, Option<String>)> {
    let mut out = Vec::new();
    for item in &prog.items {
        if let TopItem::Import { module, names, .. } = item {
            if names.is_empty() {
                out.push((module.clone(), None));
            } else {
                for name in names {
                    out.push((module.clone(), Some(name.clone())));
                }
            }
        }
    }
    out.sort();
    out
}

fn strip_imports_for_digest(prog: &Program) -> Program {
    Program {
        items: prog
            .items
            .iter()
            .filter(|it| !matches!(it, TopItem::Import { .. }))
            .cloned()
            .collect(),
        tests: prog.tests.clone(),
        modules: prog.modules.clone(),
        decl_modules: prog.decl_modules.clone(),
        pub_decls: prog.pub_decls.clone(),
    }
}
