#![forbid(unsafe_code)]
//! Shared structural anti-smashing lint and CST-backed `// kayo-fmt: off` / `on` helpers.

use std::sync::Arc;

use serde::{Deserialize, Serialize};

use super::trivia_emit::node_trimmed_range;
use crate::lang::parser::cst::KayoSyntaxKind;
use crate::lang::span::Span;
use crate::lang::syntax_tree::{GreenElement, GreenNode, GreenToken, offset_to_line_col};

/// Shared thresholds for the structural anti-smashing lint (`kayo-lang` & generic DSLs).
pub(crate) const SMASHED_LIST_MIN_ITEMS: usize = 4;
pub(crate) const SMASHED_LINE_MAX_CHARS: usize = 140;
pub(crate) const GIANT_ATOM_MIN_LEN: usize = 48;

/// Non-blocking structural anti-smashing lint warning (`smashed-line`).
///
/// Fires only on breakable constructs crammed onto a single long line (ignoring indivisible atoms
/// such as `U256`/bigint literals, string/regex literals, imports, and comments).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SmashedLineLint {
    /// Start byte offset of the crammed construct.
    pub start: usize,
    /// End byte offset of the crammed construct.
    pub end: usize,
    /// 1-based start line.
    pub line: u32,
    /// 1-based start column.
    pub col: u32,
    /// Construct kind (`BraceLit`, `ParenGroup`, `BracketGroup`, or generic nonterminal name).
    pub kind: String,
    /// Number of comma-separated elements.
    pub item_count: usize,
    /// Single-line character width of the construct.
    pub width: usize,
    /// Human-readable actionable hint.
    pub message: String,
}

impl SmashedLineLint {
    /// Returns the source [`Span`] of this lint.
    #[must_use]
    pub const fn span(&self) -> Span {
        Span::new(self.start, self.end, self.line, self.col)
    }
}

/// Parses a `// kayo-fmt: off` or `// kayo-fmt: on` directive comment with strict word-boundary
/// matching (so `// kayo-fmt: offset` or `// kayo-fmt: once` never falsely toggles formatting).
#[must_use]
pub(crate) fn comment_toggles_fmt(comment: &str) -> Option<bool> {
    let body = comment.trim().strip_prefix("//")?.trim();
    let rest = body.strip_prefix("kayo-fmt:")?.trim();
    if let Some(after) = rest.strip_prefix("off")
        && is_toggle_boundary(after)
    {
        return Some(true);
    }
    if let Some(after) = rest.strip_prefix("on")
        && is_toggle_boundary(after)
    {
        return Some(false);
    }
    None
}

fn is_toggle_boundary(after: &str) -> bool {
    match after.chars().next() {
        None => true,
        Some(c) => !c.is_ascii_alphanumeric() && c != '_',
    }
}

pub(crate) fn token_leading_fmt_toggle(tok: &GreenToken) -> Option<bool> {
    let mut state = None;
    for item in &tok.leading {
        if item.is_comment()
            && let Some(toggle) = comment_toggles_fmt(&item.text)
        {
            state = Some(toggle);
        }
    }
    state
}

pub(crate) fn update_fmt_off_from_token(tok: &GreenToken, mut state: bool) -> bool {
    for item in tok.leading.iter().chain(tok.trailing.iter()) {
        if item.is_comment()
            && let Some(toggle) = comment_toggles_fmt(&item.text)
        {
            state = toggle;
        }
    }
    state
}

pub(crate) fn update_fmt_off_from_node(node: &GreenNode, mut state: bool) -> bool {
    for el in &node.children {
        state = update_fmt_off_from_element(el, state);
    }
    state
}

pub(crate) fn update_fmt_off_from_element(el: &GreenElement, state: bool) -> bool {
    match el {
        GreenElement::Token(t) => update_fmt_off_from_token(t, state),
        GreenElement::Node(n) => update_fmt_off_from_node(n, state),
    }
}

/// Computes exact `(start_byte, end_byte)` ranges covered by `// kayo-fmt: off` .. `// kayo-fmt: on`
/// directly over CST [`GreenToken`] trivia (never fooled by strings or multi-line block comments,
/// and handles trailing `// kayo-fmt: off` comments cleanly).
#[must_use]
pub(crate) fn collect_fmt_off_byte_ranges_cst(root: &GreenNode) -> Vec<(usize, usize)> {
    fn walk(
        node: &GreenNode,
        offset: &mut usize,
        off_start: &mut Option<usize>,
        ranges: &mut Vec<(usize, usize)>,
    ) {
        for el in &node.children {
            match el {
                GreenElement::Node(n) => walk(n, offset, off_start, ranges),
                GreenElement::Token(tok) => {
                    for item in &tok.leading {
                        let start = *offset;
                        let end = start + item.text.len();
                        if item.is_comment()
                            && let Some(toggle) = comment_toggles_fmt(&item.text)
                        {
                            if toggle && off_start.is_none() {
                                *off_start = Some(start);
                            } else if !toggle
                                && let Some(s) = off_start.take()
                            {
                                ranges.push((s, end));
                            }
                        }
                        *offset = end;
                    }
                    *offset += tok.text.len();
                    for item in &tok.trailing {
                        let start = *offset;
                        let end = start + item.text.len();
                        if item.is_comment()
                            && let Some(toggle) = comment_toggles_fmt(&item.text)
                        {
                            if toggle && off_start.is_none() {
                                *off_start = Some(start);
                            } else if !toggle
                                && let Some(s) = off_start.take()
                            {
                                ranges.push((s, end));
                            }
                        }
                        *offset = end;
                    }
                }
            }
        }
    }

    let mut ranges = Vec::new();
    let mut offset = 0usize;
    let mut off_start = None;
    walk(root, &mut offset, &mut off_start, &mut ranges);
    if let Some(s) = off_start {
        ranges.push((s, root.text_len));
    }
    ranges
}

/// Runs the zero-allocation $O(N)$ structural anti-smashing lint directly over a `&GreenNode`.
///
/// Flags genuinely crammed breakable constructs (single-line delimited lists with `>= 4` elements
/// and width `> 140` chars), while ignoring indivisible atoms (`U256`/bigint literals, strings,
/// regexes, imports, comments, and `// kayo-fmt: off` regions).
#[must_use]
pub fn lint_smashed_lines(src: &str, root: &Arc<GreenNode>) -> Vec<SmashedLineLint> {
    let off_ranges = collect_fmt_off_byte_ranges_cst(root);
    let mut lints = Vec::new();
    collect_smashed_lints(src, root, 0, &off_ranges, &mut lints);
    lints
}

fn collect_smashed_lints(
    src: &str,
    node: &GreenNode,
    byte_start: usize,
    off_ranges: &[(usize, usize)],
    out: &mut Vec<SmashedLineLint>,
) {
    let Some(kind) = KayoSyntaxKind::from_syntax_kind(node.kind) else {
        return;
    };
    if matches!(kind, KayoSyntaxKind::ImportDecl | KayoSyntaxKind::TokensDecl) {
        return;
    }

    if matches!(
        kind,
        KayoSyntaxKind::BraceLit | KayoSyntaxKind::ParenGroup | KayoSyntaxKind::BracketGroup
    ) {
        let (ts, te) = node_trimmed_range(node, byte_start);
        if off_ranges.iter().any(|(os, oe)| ts >= *os && te <= *oe) {
            return;
        }
        let slice = src.get(ts..te).unwrap_or("");
        if !slice.contains('\n') && slice.len() > SMASHED_LINE_MAX_CHARS {
            let items = count_direct_commas(node) + 1;
            if items >= SMASHED_LIST_MIN_ITEMS && !has_giant_indivisible_atom(node) {
                let (line, col) = offset_to_line_col(src, ts);
                out.push(SmashedLineLint {
                    start: ts,
                    end: te,
                    line,
                    col,
                    kind: kind.name().to_owned(),
                    item_count: items,
                    width: slice.len(),
                    message: format!(
                        "{items}-item {} crammed onto one {}-char line; add a trailing comma to expand",
                        kind.name(),
                        slice.len()
                    ),
                });
                return;
            }
        }
    }

    let mut cur = byte_start;
    for el in &node.children {
        let len = el.text_len();
        if let GreenElement::Node(child) = el {
            collect_smashed_lints(src, child, cur, off_ranges, out);
        }
        cur += len;
    }
}

fn count_direct_commas(node: &GreenNode) -> usize {
    node.children
        .iter()
        .filter(|el| match el {
            GreenElement::Token(t) => {
                KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokComma)
            }
            GreenElement::Node(_) => false,
        })
        .count()
}

fn has_giant_indivisible_atom(node: &GreenNode) -> bool {
    node.children.iter().any(|el| match el {
        GreenElement::Node(n) => has_giant_indivisible_atom(n),
        GreenElement::Token(t) => {
            matches!(
                KayoSyntaxKind::from_syntax_kind(t.kind),
                Some(KayoSyntaxKind::TokStr | KayoSyntaxKind::TokBigInt)
            ) && t.text.len() >= GIANT_ATOM_MIN_LEN
        }
    })
}
