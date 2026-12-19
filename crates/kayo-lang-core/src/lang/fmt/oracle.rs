#![forbid(unsafe_code)]
//! Shared flat-arena CST preservation oracles & dynamic CRLF synthesis for `kayo fmt` and
//! `kayo hillclimb` (`FMT-20`).

use std::collections::BTreeSet;

use crate::lang::syntax_tree::{SyntaxArena, TokenId};
use crate::lang::trivia::TriviaKind;

/// Zero-recursion flat-arena token spelling fidelity check (`FMT-20`).
///
/// Returns `Ok(true)` when non-trivia token sequences are strictly identical (enabling the
/// Parser-Determinism Fast Oracle to skip AST re-parsing), `Ok(false)` when only allowed trailing
/// separators changed before closing delimiters (`}`, `)`, `]`).
pub(crate) fn check_token_spelling_fidelity_arena(
    before: &SyntaxArena,
    after: &SyntaxArena,
    allowed_seps: &BTreeSet<String>,
) -> Result<bool, String> {
    let a = before.non_trivia_token_texts();
    let b = after.non_trivia_token_texts();
    if a == b {
        return Ok(true);
    }
    let is_allowed_sep = |tok: &str| tok == "," || allowed_seps.contains(tok);
    let mut i = 0usize;
    let mut j = 0usize;
    while i < a.len() && j < b.len() {
        if a[i] == b[j] {
            i += 1;
            j += 1;
            continue;
        }
        if is_allowed_sep(b[j])
            && b.get(j + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]"))
        {
            j += 1;
            continue;
        }
        if is_allowed_sep(a[i])
            && a.get(i + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]"))
        {
            i += 1;
            continue;
        }
        return Err(format!(
            "token mismatch at ({i}, {j}): before=`{}` vs after=`{}`",
            a[i], b[j]
        ));
    }
    while i < a.len() {
        if is_allowed_sep(a[i])
            && a.get(i + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]"))
        {
            i += 1;
        } else {
            return Err(format!("dropped trailing token `{}`", a[i]));
        }
    }
    while j < b.len() {
        if is_allowed_sep(b[j])
            && b.get(j + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]"))
        {
            j += 1;
        } else {
            return Err(format!("inserted unexpected token `{}`", b[j]));
        }
    }
    Ok(false)
}

/// Zero-recursion flat-arena comment attachment fidelity check (`FMT-20`).
pub(crate) fn check_comment_attachment_fidelity_arena(
    before: &SyntaxArena,
    after: &SyntaxArena,
) -> Result<(), String> {
    if !before.node(before.root).has_comments() && !after.node(after.root).has_comments() {
        return Ok(());
    }
    let cb = before.comment_attachments();
    let ca = after.comment_attachments();
    if cb.len() != ca.len() {
        return Err(format!("comment count changed: {} -> {}", cb.len(), ca.len()));
    }
    for (idx, (b, a)) in cb.iter().zip(ca.iter()).enumerate() {
        if b.text != a.text {
            return Err(format!(
                "comment #{idx} text drifted: `{}` -> `{}`",
                b.text, a.text
            ));
        }
        if b.slot != a.slot && !b.text.starts_with("/*") && !b.text.contains('\n') {
            return Err(format!(
                "line comment #{idx} `{}` changed slot: {:?} -> {:?}",
                b.text, b.slot, a.slot
            ));
        }
    }
    Ok(())
}

/// Formats a concise first-differing-line diagnostic when two formatted outputs disagree.
#[must_use]
pub(crate) fn first_diff_line(a: &str, b: &str) -> String {
    let mut a_lines = a.lines();
    let mut b_lines = b.lines();
    let mut line_no = 1usize;
    loop {
        match (a_lines.next(), b_lines.next()) {
            (Some(la), Some(lb)) if la != lb => {
                return format!("line {line_no}: `{la}` vs `{lb}`");
            }
            (Some(la), None) => return format!("line {line_no}: `{la}` vs <EOF>"),
            (None, Some(lb)) => return format!("line {line_no}: <EOF> vs `{lb}`"),
            (None, None) => return format!("len {} vs {}", a.len(), b.len()),
            _ => line_no += 1,
        }
    }
}

/// Dynamically synthesizes a CRLF (`\r\n`) twin from a lossless [`SyntaxArena`] by replacing
/// ONLY [`TriviaKind::Newline`] `"\n"` pieces with `"\r\n"` — never mutating string literals or
/// multi-line block comments. Avoids fragile checked-in CRLF files in git (`core.autocrlf`).
#[must_use]
pub fn synthesize_crlf_from_arena(arena: &SyntaxArena) -> String {
    let src = arena.source();
    let mut out = String::with_capacity(src.len() + 64);
    for idx in 0..arena.tokens.len() {
        let tid = TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
        for tr in arena.token_leading(tid) {
            let txt = tr.text(src);
            if tr.kind == TriviaKind::Newline && txt == "\n" {
                out.push_str("\r\n");
            } else {
                out.push_str(txt);
            }
        }
        out.push_str(arena.token_text(tid));
        for tr in arena.token_trailing(tid) {
            let txt = tr.text(src);
            if tr.kind == TriviaKind::Newline && txt == "\n" {
                out.push_str("\r\n");
            } else {
                out.push_str(txt);
            }
        }
    }
    out
}

/// Dynamically synthesizes a CRLF (`\r\n`) twin of `.kayo` source using the lossless compiled
/// `syntax.kayo` CST so string literals and block comments are never corrupted.
#[must_use]
pub fn synthesize_crlf(src: &str) -> String {
    let parsed = super::parse_kayo_cst(src);
    synthesize_crlf_from_arena(&parsed.arena)
}
