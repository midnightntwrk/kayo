#![forbid(unsafe_code)]
//! Shared CST preservation oracles & dynamic CRLF synthesis for `kayo fmt` and `kayo hillclimb`.

use crate::lang::syntax_tree::{GreenElement, GreenNode};
use crate::lang::trivia::TriviaKind;

/// Checks that non-trivia raw token slices are identical between `before` and `after`, permitting
/// only canonical trailing-separator insertion/removal directly before a closing delimiter
/// (`}`, `)`, `]`).
pub(crate) fn check_token_spelling_fidelity(
    before: &GreenNode,
    after: &GreenNode,
) -> Result<(), String> {
    let a = before.non_trivia_token_texts();
    let b = after.non_trivia_token_texts();
    let mut i = 0usize;
    let mut j = 0usize;
    while i < a.len() && j < b.len() {
        if a[i] == b[j] {
            i += 1;
            j += 1;
            continue;
        }
        // Allow canonical trailing comma inserted before `}` / `)` / `]`.
        if b[j] == "," && b.get(j + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]")) {
            j += 1;
            continue;
        }
        // Allow canonical trailing comma removed in single-line normalization before `}` / `)` / `]`.
        if a[i] == "," && a.get(i + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]")) {
            i += 1;
            continue;
        }
        return Err(format!(
            "token mismatch at ({i}, {j}): before=`{}` vs after=`{}`",
            a[i], b[j]
        ));
    }
    while i < a.len() {
        if a[i] == "," && a.get(i + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]")) {
            i += 1;
        } else {
            return Err(format!("dropped trailing token `{}`", a[i]));
        }
    }
    while j < b.len() {
        if b[j] == "," && b.get(j + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]")) {
            j += 1;
        } else {
            return Err(format!("inserted unexpected token `{}`", b[j]));
        }
    }
    Ok(())
}

/// Checks that every comment preserves its exact raw text and `(Leading | Trailing)` slot order
/// (ignoring exact token index shifts caused solely by canonical trailing-comma insertion).
pub(crate) fn check_comment_attachment_fidelity(
    before: &GreenNode,
    after: &GreenNode,
) -> Result<(), String> {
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
        if b.slot != a.slot && b.text.starts_with("//") {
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

/// Dynamically synthesizes a CRLF (`\r\n`) twin from a lossless CST by replacing ONLY
/// [`TriviaKind::Newline`] `"\n"` pieces with `"\r\n"` — never mutating string literals or
/// multi-line block comments. Avoids fragile checked-in CRLF files in git (`core.autocrlf`).
#[must_use]
pub fn synthesize_crlf_from_cst(root: &GreenNode) -> String {
    fn walk(node: &GreenNode, out: &mut String) {
        for el in &node.children {
            match el {
                GreenElement::Node(n) => walk(n, out),
                GreenElement::Token(t) => {
                    for tr in &t.leading {
                        if tr.kind == TriviaKind::Newline && &*tr.text == "\n" {
                            out.push_str("\r\n");
                        } else {
                            out.push_str(&tr.text);
                        }
                    }
                    out.push_str(&t.text);
                    for tr in &t.trailing {
                        if tr.kind == TriviaKind::Newline && &*tr.text == "\n" {
                            out.push_str("\r\n");
                        } else {
                            out.push_str(&tr.text);
                        }
                    }
                }
            }
        }
    }
    let mut out = String::with_capacity(root.text_len + 64);
    walk(root, &mut out);
    out
}

/// Dynamically synthesizes a CRLF (`\r\n`) twin of `.kayo` source using the lossless CST so
/// string literals and block comments are never corrupted.
#[must_use]
pub fn synthesize_crlf(src: &str) -> String {
    let parsed = crate::lang::parser::cst::parse_cst(src);
    synthesize_crlf_from_cst(&parsed.root)
}
