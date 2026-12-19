#![forbid(unsafe_code)]
//! Shared structural anti-smashing lint types and CST-backed `// kayo-fmt: off` / `on` helpers.

use serde::{Deserialize, Serialize};

use crate::lang::span::Span;
use crate::lang::syntax_tree::{ARENA_NO_TOKEN, ArenaChild, SyntaxArena, TokenId};

/// Shared thresholds for the structural anti-smashing lint (`kayo-lang` & generic DSLs).
pub(crate) const SMASHED_LIST_MIN_ITEMS: usize = 4;
pub(crate) const SMASHED_LINE_MAX_CHARS: usize = 140;
pub(crate) const GIANT_ATOM_MIN_LEN: usize = 48;

/// Structured byte-range replacement for machine-applicable lint quick-fixes (editors & AI agents).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LintTextEdit {
    /// Start byte offset in the input source.
    pub start: usize,
    /// End byte offset in the input source.
    pub end: usize,
    /// Replacement UTF-8 text.
    pub replacement: String,
}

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
    /// Construct kind (nonterminal name).
    pub kind: String,
    /// Number of separator-delimited elements.
    pub item_count: usize,
    /// Single-line character width of the construct (UTF-8 scalar chars).
    pub width: usize,
    /// Human-readable actionable hint.
    pub message: String,
    /// Optional structured byte replacement that expands this smashed construct.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fix: Option<LintTextEdit>,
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

/// Arena-native leading `kayo-fmt: off/on` toggle check (`O(1)` skip when token has no comments).
#[doc(hidden)]
#[must_use]
pub fn arena_token_leading_fmt_toggle(arena: &SyntaxArena, tok: TokenId) -> Option<bool> {
    if !arena.token(tok).has_leading_comment() {
        return None;
    }
    let src = arena.source();
    let mut state = None;
    for &item in arena.token_leading(tok) {
        if item.is_comment()
            && let Some(toggle) = comment_toggles_fmt(item.text(src))
        {
            state = Some(toggle);
        }
    }
    state
}

/// Arena-native trailing `kayo-fmt: off/on` toggle check (`O(1)` skip when token has no comments).
#[doc(hidden)]
#[must_use]
pub fn arena_token_trailing_fmt_toggle(arena: &SyntaxArena, tok: TokenId) -> Option<bool> {
    if !arena.token(tok).has_trailing_comment() {
        return None;
    }
    let src = arena.source();
    let mut state = None;
    for &item in arena.token_trailing(tok) {
        if item.is_comment()
            && let Some(toggle) = comment_toggles_fmt(item.text(src))
        {
            state = Some(toggle);
        }
    }
    state
}

/// Updates `fmt_off` state across an arena child (`O(1)` skip when subtree has no comments!).
pub(crate) fn update_fmt_off_from_arena_child(
    arena: &SyntaxArena,
    child: ArenaChild,
    mut state: bool,
) -> bool {
    let src = arena.source();
    if let Some(tid) = child.as_token() {
        let t = arena.token(tid);
        if !t.has_comments() {
            return state;
        }
        for &item in arena
            .token_leading(tid)
            .iter()
            .chain(arena.token_trailing(tid).iter())
        {
            if item.is_comment()
                && let Some(toggle) = comment_toggles_fmt(item.text(src))
            {
                state = toggle;
            }
        }
        return state;
    }
    if let Some(nid) = child.as_node() {
        let n = arena.node(nid);
        if !n.has_comments() || n.first_tok == ARENA_NO_TOKEN {
            return state;
        }
        let first = n.first_tok as usize;
        let last = n.last_tok as usize;
        for idx in first..=last {
            let tid = TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
            if !arena.token(tid).has_comments() {
                continue;
            }
            for &item in arena
                .token_leading(tid)
                .iter()
                .chain(arena.token_trailing(tid).iter())
            {
                if item.is_comment()
                    && let Some(toggle) = comment_toggles_fmt(item.text(src))
                {
                    state = toggle;
                }
            }
        }
    }
    state
}

/// Computes exact `(start_byte, end_byte)` `kayo-fmt: off .. on` ranges over a [`SyntaxArena`]
/// (`O(1)` empty return when the file has no comments!).
#[must_use]
pub(crate) fn collect_fmt_off_byte_ranges_arena(arena: &SyntaxArena) -> Vec<(usize, usize)> {
    if !arena.node(arena.root).has_comments() {
        return Vec::new();
    }
    let src = arena.source();
    let mut ranges = Vec::new();
    let mut off_start = None;
    for (idx, t) in arena.tokens.iter().enumerate() {
        if !t.has_comments() {
            continue;
        }
        let tid = TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
        for &item in arena
            .token_leading(tid)
            .iter()
            .chain(arena.token_trailing(tid).iter())
        {
            if item.is_comment()
                && let Some(toggle) = comment_toggles_fmt(item.text(src))
            {
                let start = item.start as usize;
                let end = start + item.len as usize;
                if toggle && off_start.is_none() {
                    off_start = Some(start);
                } else if !toggle
                    && let Some(s) = off_start.take()
                {
                    ranges.push((s, end));
                }
            }
        }
    }
    if let Some(s) = off_start {
        ranges.push((s, src.len()));
    }
    ranges
}
