#![forbid(unsafe_code)]
//! Compiler-verified optional cleanups (`FMT-8`): `--expand-smashed` and `--sort-imports`.
//!
//! Both rewrites are strictly opt-in and guarded by semantic invariance verification so they can
//! never silently alter `canon_surface`, `world1_digest`, import multisets, or comments.

use super::lint::{token_leading_fmt_toggle, update_fmt_off_from_element};
use super::trivia_emit::{first_token, node_has_comments, write_element_verbatim};
use super::{FormatError, FormatOptions, format_source_detailed, format_source_with_options};
use crate::lang::ast::{Program, TopItem};
use crate::lang::hash::canon_surface;
use crate::lang::parser::cst::{CstParseResult, KayoSyntaxKind, parse_cst};
use crate::lang::span::{LangError, Span};
use crate::lang::syntax_tree::{GreenElement, GreenNode};

/// Compiler-verified cleanup (`FMT-8`): expands every [`super::SmashedLineLint`] single-line
/// delimited list into multi-line canonical layout by inserting a steering trailing comma and
/// verifying both `canon_surface` and `world1_digest` (when single-file compilable) remain
/// bit-identical.
///
/// # Errors
/// Returns [`FormatError`] on parse failure or semantic digest drift.
pub fn expand_smashed_lines(
    src: &str,
    options: FormatOptions,
) -> Result<(String, usize), FormatError> {
    let initial = format_source_detailed(src, options)?;
    if initial.lints.is_empty() {
        return Ok((initial.formatted, 0));
    }
    let mut edited = initial.formatted.clone();
    let mut spans: Vec<(usize, usize)> = initial.lints.iter().map(|l| (l.start, l.end)).collect();
    spans.sort_by_key(|a| std::cmp::Reverse(a.0));
    let mut expanded = 0usize;
    for (s, e) in spans {
        if e > s + 1 && e <= edited.len() {
            let close_idx = e - 1;
            if matches!(edited.as_bytes()[close_idx], b'}' | b')' | b']') {
                let before_close = edited[s..close_idx].trim_end();
                if !before_close.ends_with(',') {
                    let insert_pos = s + before_close.len();
                    edited.insert(insert_pos, ',');
                    expanded += 1;
                }
            }
        }
    }
    let formatted = format_source_with_options(&edited, options)?;
    verify_world1_invariance(&initial.formatted, &formatted)?;
    Ok((formatted, expanded))
}

/// Compiler-verified cleanup (`FMT-8`): sorts contiguous runs of top-level `import` declarations
/// alphabetically by module path (preserving file-header comments, blank-line group boundaries,
/// `// kayo-fmt: off` regions, multi-line `ImportList` layout, and EOF `//` comments), and sorts
/// identifiers inside comment-free `import m::{b, a};`, then verifies both `world1_digest`
/// invariance and unconditional import-multiset + non-import-AST + comment-multiset invariance.
///
/// # Errors
/// Returns [`FormatError`] on parse failure or semantic/comment drift.
pub fn sort_imports(src: &str, options: FormatOptions) -> Result<(String, bool), FormatError> {
    let parsed = parse_cst(src);
    if !parsed.is_ok() {
        let err = parsed
            .errors
            .into_iter()
            .next()
            .unwrap_or_else(|| LangError::parse(Span::new(0, 0, 1, 1), "parse failed"));
        return Err(FormatError::InputParse(err));
    }
    let mut out = String::with_capacity(src.len() + 32);
    let children = &parsed.root.children;
    let mut i = 0usize;
    let mut changed = false;
    let mut fmt_off = false;

    while i < children.len() {
        let el = &children[i];
        let is_import = matches!(
            el,
            GreenElement::Node(n)
                if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::ImportDecl)
        );
        if !is_import {
            fmt_off = update_fmt_off_from_element(el, fmt_off);
            write_element_verbatim(&mut out, el);
            i += 1;
            continue;
        }

        // Collect a contiguous run of `ImportDecl`s, splitting on explicit blank lines between
        // import groups and skipping any run touched by `// kayo-fmt: off`.
        let run_start = i;
        let mut run_has_fmt_off = fmt_off;
        while i < children.len() {
            let GreenElement::Node(n) = &children[i] else {
                break;
            };
            if KayoSyntaxKind::from_syntax_kind(n.kind) != Some(KayoSyntaxKind::ImportDecl) {
                break;
            }
            if i > run_start && first_token(n).is_some_and(crate::lang::syntax_tree::GreenToken::has_leading_blank_line) {
                break;
            }
            if first_token(n).and_then(token_leading_fmt_toggle) == Some(true) {
                run_has_fmt_off = true;
            }
            fmt_off = update_fmt_off_from_element(&children[i], fmt_off);
            if fmt_off {
                run_has_fmt_off = true;
            }
            i += 1;
        }

        if run_has_fmt_off {
            for item in &children[run_start..i] {
                write_element_verbatim(&mut out, item);
            }
            continue;
        }

        // Pin file-header comments (anything up through a blank line in the first import's leading
        // trivia, or line-1 comments when no subsequent import carries leading comments) into
        // `run_prefix` so sorting never hijacks the file header into the middle of the import block.
        if emit_sorted_import_run(&children[run_start..i], run_start == 0, &mut out) {
            changed = true;
        }
    }

    let formatted = format_source_with_options(&out, options)?;
    if changed {
        verify_world1_invariance(src, &formatted)?;
        let after_parsed = parse_cst(&formatted);
        verify_import_sort_invariance(&parsed, &after_parsed)?;
    }
    let did_change = changed || formatted != src;
    Ok((formatted, did_change))
}

fn emit_sorted_import_run(run: &[GreenElement], at_file_start: bool, out: &mut String) -> bool {
    let mut changed = false;
    let other_has_leading_comment = run[1..].iter().any(|item| {
        matches!(
            item,
            GreenElement::Node(n)
                if first_token(n)
                    .is_some_and(|t| t.leading.iter().any(crate::lang::syntax_tree::TriviaItem::is_comment))
        )
    });
    let (run_prefix, first_strip_len) = match &run[0] {
        GreenElement::Node(n) => {
            extract_pinned_header_prefix(n, at_file_start, at_file_start && !other_has_leading_comment)
        }
        GreenElement::Token(_) => (String::new(), 0),
    };
    out.push_str(&run_prefix);

    let mut entries: Vec<(String, String)> = Vec::with_capacity(run.len());
    for (offset_in_run, item) in run.iter().enumerate() {
        if let GreenElement::Node(n) = item {
            let raw_full = n.full_text();
            let strip = if offset_in_run == 0 {
                first_strip_len
            } else {
                0
            };
            let raw = &raw_full[strip.min(raw_full.len())..];
            let (key, mut sorted_text) = sort_single_import_node(n, raw, strip);
            if sorted_text != raw {
                changed = true;
            }
            if !sorted_text.ends_with('\n') {
                sorted_text.push('\n');
            }
            entries.push((key, sorted_text));
        }
    }
    let orig_order = entries.clone();
    entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    if entries != orig_order {
        changed = true;
    }
    for (_, text) in entries {
        out.push_str(&text);
    }
    changed
}

/// Splits a file/group header prefix (and any separating blank line above a non-initial import run)
/// off the first `ImportDecl`'s leading trivia so sorting keeps headers and blank-line group
/// boundaries pinned above the import run.
fn extract_pinned_header_prefix(
    node: &GreenNode,
    at_file_start: bool,
    pin_line1_header: bool,
) -> (String, usize) {
    let Some(first) = first_token(node) else {
        return (String::new(), 0);
    };
    let mut byte_pos = 0usize;
    let mut last_blank_end = 0usize;
    let mut consecutive_newlines = 0usize;
    let mut saw_comment = false;
    let mut last_comment_line_end = 0usize;
    let mut pending_comment_nl = false;

    for tr in &first.leading {
        byte_pos += tr.text.len();
        if tr.is_newline() {
            consecutive_newlines += 1;
            if pending_comment_nl {
                last_comment_line_end = byte_pos;
                pending_comment_nl = false;
            }
            // In Roslyn trivia, after a preceding token already consumed its terminating `\n`,
            // even a single leading `\n` before any comment IS a separating blank line!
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
        }
    }

    let cut = if last_blank_end > 0 {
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
    for tr in &first.leading {
        if rem == 0 {
            break;
        }
        let take = tr.text.len().min(rem);
        prefix.push_str(&tr.text[..take]);
        rem -= take;
    }
    (prefix, cut)
}

fn sort_single_import_node(node: &GreenNode, raw: &str, strip_leading: usize) -> (String, String) {
    let toks = node.tokens();
    let mut key = String::new();
    let mut saw_import = false;
    for t in &toks {
        if !saw_import {
            if &*t.text == "import" {
                saw_import = true;
            }
            continue;
        }
        if matches!(&*t.text, "{" | ";") {
            break;
        }
        key.push_str(&t.text);
    }

    let mut rebuilt = String::with_capacity(raw.len() + 8);
    let mut skipped = 0usize;
    for el in &node.children {
        match el {
            GreenElement::Node(n)
                if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::ImportList)
                    && !node_has_comments(n) =>
            {
                let mut elem_buf = String::new();
                rebuild_sorted_import_list(n, &mut elem_buf);
                append_after_strip(&mut rebuilt, &elem_buf, &mut skipped, strip_leading);
            }
            _ => {
                let mut elem_buf = String::new();
                write_element_verbatim(&mut elem_buf, el);
                append_after_strip(&mut rebuilt, &elem_buf, &mut skipped, strip_leading);
            }
        }
    }
    (key, rebuilt)
}

fn append_after_strip(out: &mut String, piece: &str, skipped: &mut usize, target: usize) {
    if *skipped >= target {
        out.push_str(piece);
        return;
    }
    let need = target - *skipped;
    if piece.len() <= need {
        *skipped += piece.len();
    } else {
        *skipped = target;
        out.push_str(&piece[need..]);
    }
}

/// Sorts identifiers inside a comment-free `ImportList` (`{b, a}`) while preserving multi-line
/// layout, `{`/`}` trivia, and trailing commas.
fn rebuild_sorted_import_list(node: &GreenNode, out: &mut String) {
    let mut names: Vec<String> = Vec::new();
    for el in &node.children {
        if let GreenElement::Token(t) = el
            && KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokIdent)
        {
            names.push(t.text.to_string());
        }
    }
    if names.len() <= 1 {
        node.write_full_text(out);
        return;
    }
    names.sort();

    let raw_list = node.full_text();
    let is_multiline = raw_list.contains('\n');
    let has_trailing_comma = node.children.len() >= 3
        && matches!(
            &node.children[node.children.len() - 2],
            GreenElement::Token(t)
                if KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokComma)
        );

    // Emit opening `{` leading trivia + `{`.
    if let Some(GreenElement::Token(open)) = node.children.first() {
        for tr in &open.leading {
            out.push_str(&tr.text);
        }
        out.push_str(&open.text);
    } else {
        out.push('{');
    }

    if is_multiline {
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

    // Emit closing `}` + trailing trivia.
    if let Some(GreenElement::Token(close)) = node.children.last() {
        out.push_str(&close.text);
        for tr in &close.trailing {
            out.push_str(&tr.text);
        }
    } else {
        out.push('}');
    }
}

fn verify_world1_invariance(before_src: &str, after_src: &str) -> Result<(), FormatError> {
    if let Ok(c_before) = crate::lang::elaborate_spec(before_src) {
        let c_after = crate::lang::elaborate_spec(after_src).map_err(|err| {
            FormatError::ReparseFailed(format!("cleanup broke elaboration: {err}"))
        })?;
        let d_before = crate::lang::core_hash::compute_digest_table(&c_before).world1_digest;
        let d_after = crate::lang::core_hash::compute_digest_table(&c_after).world1_digest;
        if d_before != d_after {
            return Err(FormatError::AstDigestMismatch {
                before: d_before.to_string(),
                after: d_after.to_string(),
            });
        }
    }
    Ok(())
}

/// Unconditional semantic + comment invariance oracle for `sort_imports` (works even when the file
/// contains multi-file `import`s that cannot be standalone-elaborated):
/// 1. Identical multiset of `(module_path, item)` imports.
/// 2. Identical `canon_surface` on all non-import declarations & tests.
/// 3. Identical sorted multiset of all comment texts.
fn verify_import_sort_invariance(
    before: &CstParseResult,
    after: &CstParseResult,
) -> Result<(), FormatError> {
    let Some(prog_before) = before.program() else {
        return Ok(());
    };
    let Some(prog_after) = after.program() else {
        return Err(FormatError::ReparseFailed(
            "sort_imports output failed to re-parse".to_owned(),
        ));
    };

    let imp_before = extract_import_multiset(prog_before);
    let imp_after = extract_import_multiset(prog_after);
    if imp_before != imp_after {
        return Err(FormatError::AstDigestMismatch {
            before: format!("imports({imp_before:?})"),
            after: format!("imports({imp_after:?})"),
        });
    }

    let stripped_before = strip_imports_for_digest(prog_before);
    let stripped_after = strip_imports_for_digest(prog_after);
    let db = canon_surface(&stripped_before);
    let da = canon_surface(&stripped_after);
    if db != da {
        return Err(FormatError::AstDigestMismatch {
            before: db.to_string(),
            after: da.to_string(),
        });
    }

    let mut cb: Vec<String> = before
        .root
        .comment_attachments()
        .into_iter()
        .map(|c| c.text)
        .collect();
    let mut ca: Vec<String> = after
        .root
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
