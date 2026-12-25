#![forbid(unsafe_code)]
//! Flat index-based lossless Concrete Syntax Tree ([`SyntaxArena`]) shared by both `kayo-lang`'s
//! self-hosted parser and all user-defined `grammar` DSLs.
//!
//! # Trivia Ownership (Roslyn / Biome Rule)
//! Every byte of source input is owned by exactly one [`ArenaToken`] via its leading trivia,
//! raw token text, and trailing trivia:
//! - **Trailing trivia** of token `T`: all trivia after `T` up to and including the first `'\n'`
//!   (same-line whitespace, same-line comments, and the `'\n'` itself).
//! - **Leading trivia** of token `T + 1`: all trivia after that first `'\n'` up to `T + 1`
//!   (blank lines, own-line comments, indentation spaces).
//! - **EOF trivia**: any trailing comments/newlines after the final real token attach as leading
//!   trivia of the synthetic `Eof` token.
//!
//! This guarantees:
//! 1. `arena.full_text() == src` byte-for-byte (even on files with syntax errors).
//! 2. Trailing comments stay structurally attached to their owning token and cannot teleport.
//! 3. All trivia queries on a token are `O(1)` local slices with zero per-node heap allocations.

use std::sync::Arc;

use crate::lang::span::Span;
use crate::lang::trivia::TriviaKind;

/// Generic syntax node/token discriminator shared across `kayo-lang` and `grammar_lr.rs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxKind(pub u16);

/// Whether a comment is attached before or on the same line after its owning token.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CommentSlot {
    /// Own-line or preceding block comment before the token.
    Leading,
    /// Same-line trailing comment after the token.
    Trailing,
}

/// Structural attachment record of a single comment to its owning non-trivia token index.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CommentAttachment {
    /// 0-based index of the owning non-trivia token (or `token_count` for EOF comments).
    pub token_index: usize,
    /// Leading vs. trailing slot on that token.
    pub slot: CommentSlot,
    /// Exact raw comment text.
    pub text: String,
}

/// Computes `(line, col)` (1-based line, 1-based Unicode scalar column) for a byte offset inside `src`.
#[must_use]
pub fn offset_to_line_col(src: &str, byte_offset: usize) -> (u32, u32) {
    let clamped = floor_char_boundary(src, byte_offset.min(src.len()));
    let mut line = 1u32;
    let mut col = 1u32;
    for ch in src[..clamped].chars() {
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

/// Computes `(line0, col0_utf16)` (0-based LSP 3.17 UTF-16 position) for a byte offset in `src`.
#[must_use]
pub fn offset_to_utf16_line_col(src: &str, byte_offset: usize) -> (u32, u32) {
    let clamped = floor_char_boundary(src, byte_offset.min(src.len()));
    let mut line = 0u32;
    let mut col_utf16 = 0u32;
    for ch in src[..clamped].chars() {
        if ch == '\n' {
            line += 1;
            col_utf16 = 0;
        } else {
            col_utf16 = col_utf16.saturating_add(u32::try_from(ch.len_utf16()).unwrap_or(1));
        }
    }
    (line, col_utf16)
}

/// Converts a 0-based LSP 3.17 `(line0, col0_utf16)` position to a 1-based scalar `(line, col)`.
#[must_use]
pub fn utf16_pos_to_line_col(src: &str, target_line0: u32, target_utf16_col0: u32) -> (u32, u32) {
    let mut line0 = 0u32;
    let mut col_utf16 = 0u32;
    let mut col_scalar = 1u32;
    for ch in src.chars() {
        if line0 == target_line0 && col_utf16 >= target_utf16_col0 {
            return (line0 + 1, col_scalar);
        }
        if ch == '\n' {
            if line0 == target_line0 {
                return (line0 + 1, col_scalar);
            }
            line0 += 1;
            col_utf16 = 0;
            col_scalar = 1;
        } else {
            col_utf16 = col_utf16.saturating_add(u32::try_from(ch.len_utf16()).unwrap_or(1));
            col_scalar += 1;
        }
    }
    (target_line0 + 1, col_scalar)
}

fn floor_char_boundary(src: &str, mut idx: usize) -> usize {
    while idx > 0 && !src.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}

/// Converts a byte range `(start, end)` in `src` to a [`Span`].
#[must_use]
pub fn range_to_span(src: &str, start: usize, end: usize) -> Span {
    let (line, col) = offset_to_line_col(src, start);
    Span::new(start, end, line, col)
}

// ---------------------------------------------------------------------------
// Flat index-based lossless CST arena (`FMT-20`)
// ---------------------------------------------------------------------------

/// Dense handle into [`SyntaxArena::nodes`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

/// Dense handle into [`SyntaxArena::tokens`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TokenId(pub u32);

/// Packed 4-byte child reference inside [`SyntaxArena::children`] (bit 31 = token flag).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArenaChild(u32);

impl ArenaChild {
    const TOKEN_BIT: u32 = 0x8000_0000;

    /// Wraps a [`NodeId`] as a child reference.
    #[must_use]
    pub const fn node(id: NodeId) -> Self {
        Self(id.0 & !Self::TOKEN_BIT)
    }

    /// Wraps a [`TokenId`] as a child reference.
    #[must_use]
    pub const fn token(id: TokenId) -> Self {
        Self(id.0 | Self::TOKEN_BIT)
    }

    /// Returns `true` if this child is a leaf token.
    #[must_use]
    pub const fn is_token(self) -> bool {
        (self.0 & Self::TOKEN_BIT) != 0
    }

    /// Returns the inner [`NodeId`] when this child is an interior node.
    #[must_use]
    pub const fn as_node(self) -> Option<NodeId> {
        if (self.0 & Self::TOKEN_BIT) == 0 {
            Some(NodeId(self.0))
        } else {
            None
        }
    }

    /// Returns the inner [`TokenId`] when this child is a leaf token.
    #[must_use]
    pub const fn as_token(self) -> Option<TokenId> {
        if (self.0 & Self::TOKEN_BIT) != 0 {
            Some(TokenId(self.0 & !Self::TOKEN_BIT))
        } else {
            None
        }
    }
}

/// Sentinel for `ArenaNode::first_tok` / `ArenaNode::last_tok` on empty productions.
pub const ARENA_NO_TOKEN: u32 = u32::MAX;

/// Sentinel for [`ArenaToken::lr_state`] on EOF, synthetic, recovery-inserted, and error tokens.
///
/// Runtime-built grammars are not capped at `u16` states, so a real state index `>= u16::MAX`
/// also maps to this sentinel; consumers must treat it as "state unknown" and fall back to a
/// state-independent (conservative) check.
pub const ARENA_NO_LR_STATE: u16 = u16::MAX;

/// Bitflag: token or descendant subtree contains any newline (`\n`).
pub const ARENA_FLAG_HAS_NEWLINE: u8 = 1 << 0;
/// Bitflag (token): leading trivia contains a blank line before any comment.
pub const ARENA_FLAG_HAS_LEAD_BLANK: u8 = 1 << 1;
/// Bitflag (token): trailing trivia contains a newline (`\n`).
pub const ARENA_FLAG_HAS_TRAIL_NL: u8 = 1 << 2;
/// Bitflag: token or descendant subtree contains a line or block comment.
pub const ARENA_FLAG_HAS_COMMENT: u8 = 1 << 3;
/// Bitflag: token or descendant subtree contains a line comment.
pub const ARENA_FLAG_HAS_LINE_COMMENT: u8 = 1 << 4;
/// Bitflag (token): leading trivia contains a comment.
pub const ARENA_FLAG_HAS_LEAD_COMMENT: u8 = 1 << 5;
/// Bitflag (token): trailing trivia contains a comment.
pub const ARENA_FLAG_HAS_TRAIL_COMMENT: u8 = 1 << 6;
/// Bitflag: node or descendant subtree contains a syntax-error node.
pub const ARENA_FLAG_HAS_ERROR: u8 = 1 << 7;
/// Bitmask of flags propagated bottom-up from children to parent [`ArenaNode`]s.
pub const ARENA_NODE_PROPAGATE_MASK: u8 =
    ARENA_FLAG_HAS_NEWLINE | ARENA_FLAG_HAS_COMMENT | ARENA_FLAG_HAS_LINE_COMMENT | ARENA_FLAG_HAS_ERROR;

/// Zero-allocation trivia piece referencing a byte slice inside [`SyntaxArena::src`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArenaTrivia {
    /// Classification (`Whitespace`, `Newline`, `LineComment`, `BlockComment`).
    pub kind: TriviaKind,
    /// Start byte offset in [`SyntaxArena::src`].
    pub start: u32,
    /// UTF-8 byte length in [`SyntaxArena::src`].
    pub len: u32,
}

impl ArenaTrivia {
    /// Returns `true` when this trivia piece is a line or block comment.
    #[must_use]
    pub const fn is_comment(self) -> bool {
        matches!(self.kind, TriviaKind::LineComment | TriviaKind::BlockComment)
    }

    /// Returns `true` when this trivia piece is a line feed (`\n`).
    #[must_use]
    pub const fn is_newline(self) -> bool {
        matches!(self.kind, TriviaKind::Newline)
    }

    /// Slices the exact raw text of this trivia piece from `src`.
    #[must_use]
    pub fn text(self, src: &str) -> &str {
        let s = self.start as usize;
        &src[s..s + self.len as usize]
    }
}

/// Compact flat leaf token stored in [`SyntaxArena::tokens`] (zero per-token heap allocations).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArenaToken {
    /// Syntax kind tag.
    pub kind: SyntaxKind,
    /// Compiled terminal ID in `CompiledGrammarRuntime` (`u16::MAX` for synthetic/EOF/error).
    pub term_id: u16,
    /// LR state on top of the parse stack when this token was lexed and shifted
    /// ([`ARENA_NO_LR_STATE`] for EOF, synthetic, recovery-inserted, and error tokens, and for any
    /// state index that does not fit below the sentinel). In-memory only; never serialized.
    pub lr_state: u16,
    /// Precomputed token trivia bitflags (`ARENA_FLAG_*`).
    pub flags: u8,
    /// Start byte offset of raw non-trivia token text in `src`.
    pub text_start: u32,
    /// Byte length of raw non-trivia token text in `src` (`0` for synthetic `Eof`).
    pub text_len: u32,
    /// Start byte offset including leading trivia.
    pub full_start: u32,
    /// Total byte length including leading + text + trailing trivia.
    pub full_len: u32,
    /// Start index in [`SyntaxArena::trivia`] for leading trivia.
    pub lead_start: u32,
    /// Number of leading trivia items.
    pub lead_len: u32,
    /// Number of trailing trivia items (immediately follows leading trivia in `trivia` or at `trail_start`).
    pub trail_len: u32,
    /// Start index in [`SyntaxArena::trivia`] for trailing trivia.
    pub trail_start: u32,
}

impl ArenaToken {
    /// Returns `true` if leading trivia contains a blank line before any comment.
    #[must_use]
    pub const fn has_leading_blank_line(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_LEAD_BLANK) != 0
    }

    /// Returns `true` if trailing trivia contains a newline.
    #[must_use]
    pub const fn has_trailing_newline(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_TRAIL_NL) != 0
    }

    /// Returns `true` if either leading or trailing trivia contains a comment.
    #[must_use]
    pub const fn has_comments(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_COMMENT) != 0
    }

    /// Returns `true` if either leading or trailing trivia contains a line comment.
    #[must_use]
    pub const fn has_line_comment(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_LINE_COMMENT) != 0
    }

    /// Returns `true` if leading trivia contains a comment.
    #[must_use]
    pub const fn has_leading_comment(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_LEAD_COMMENT) != 0
    }

    /// Returns `true` if trailing trivia contains a comment.
    #[must_use]
    pub const fn has_trailing_comment(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_TRAIL_COMMENT) != 0
    }

    /// Returns `true` if leading or trailing trivia contains any newline.
    #[must_use]
    pub const fn has_any_newline(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_NEWLINE) != 0
    }
}

/// Compact flat interior node stored in [`SyntaxArena::nodes`] (zero per-node heap allocations).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArenaNode {
    /// Interior syntax kind tag.
    pub kind: SyntaxKind,
    /// Bottom-up propagated descendant flags (`ARENA_NODE_PROPAGATE_MASK`).
    pub flags: u8,
    /// Start index in [`SyntaxArena::children`].
    pub child_start: u32,
    /// Number of direct children.
    pub child_len: u32,
    /// Start byte offset including leading trivia of the first descendant token.
    pub full_start: u32,
    /// Total byte length across all descendant tokens.
    pub full_len: u32,
    /// Index of the first descendant [`ArenaToken`] (`ARENA_NO_TOKEN` if empty).
    pub first_tok: u32,
    /// Index of the last descendant [`ArenaToken`] (`ARENA_NO_TOKEN` if empty).
    pub last_tok: u32,
}

impl ArenaNode {
    /// Returns `true` if any descendant token carries a newline in its leading or trailing trivia.
    #[must_use]
    pub const fn has_any_newline(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_NEWLINE) != 0
    }

    /// Returns `true` if any descendant token carries a comment.
    #[must_use]
    pub const fn has_comments(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_COMMENT) != 0
    }

    /// Returns `true` if any descendant token carries a line comment.
    #[must_use]
    pub const fn has_line_comment(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_LINE_COMMENT) != 0
    }

    /// Returns `true` if this node or any descendant is an error node.
    #[must_use]
    pub const fn has_error(self) -> bool {
        (self.flags & ARENA_FLAG_HAS_ERROR) != 0
    }
}

/// Flat index-based lossless Concrete Syntax Tree arena (`FMT-20`).
///
/// Allocates only 4 contiguous vectors for an entire file regardless of size and supports `O(1)`
/// subtree flag/boundary queries and `O(log N)` token lookup by byte offset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntaxArena {
    /// Backing source text referenced by all token and trivia byte spans.
    pub src: Arc<str>,
    /// Root node ID.
    pub root: NodeId,
    /// Flat interior nodes.
    pub nodes: Vec<ArenaNode>,
    /// Flat leaf tokens in strict source order.
    pub tokens: Vec<ArenaToken>,
    /// Flat child-reference pool sliced by `ArenaNode::child_start..+child_len`.
    pub children: Vec<ArenaChild>,
    /// Flat trivia pool sliced by `ArenaToken::{lead,trail}_{start,len}`.
    pub trivia: Vec<ArenaTrivia>,
    /// Conservative `O(1)` hint: `false` guarantees zero `kayo-fmt: off/on` toggles exist anywhere
    /// in this arena so verbatim-region checks and `off_ranges` scans short-circuit in `O(1)`.
    pub has_fmt_toggle: bool,
}

impl SyntaxArena {
    /// Creates a pre-sized empty [`SyntaxArena`] for `src`.
    #[must_use]
    pub fn with_capacity_for(src: &str) -> Self {
        let approx_toks = (src.len() / 5).max(16);
        Self {
            src: Arc::from(src),
            root: NodeId(0),
            nodes: Vec::with_capacity(approx_toks * 2),
            tokens: Vec::with_capacity(approx_toks),
            children: Vec::with_capacity(approx_toks * 4),
            trivia: Vec::with_capacity(approx_toks * 2),
            has_fmt_toggle: false,
        }
    }

    /// Pushes the root node and computes the `O(1)` `has_fmt_toggle` hint once per file.
    pub fn finalize_root(&mut self, kind: SyntaxKind, children: &[ArenaChild]) {
        self.root = self.push_node(kind, children, 0, false);
        self.has_fmt_toggle =
            self.node(self.root).has_comments() && self.src.contains("kayo-fmt:");
    }

    /// Returns the backing source text.
    #[must_use]
    pub fn source(&self) -> &str {
        &self.src
    }

    /// Returns the [`ArenaNode`] for `id`.
    #[must_use]
    pub fn node(&self, id: NodeId) -> &ArenaNode {
        &self.nodes[id.0 as usize]
    }

    /// Returns the [`ArenaToken`] for `id`.
    #[must_use]
    pub fn token(&self, id: TokenId) -> &ArenaToken {
        &self.tokens[id.0 as usize]
    }

    /// Returns the direct children slice of `id`.
    #[must_use]
    pub fn node_children(&self, id: NodeId) -> &[ArenaChild] {
        let n = &self.nodes[id.0 as usize];
        let s = n.child_start as usize;
        &self.children[s..s + n.child_len as usize]
    }

    /// Returns the leading trivia slice of `id`.
    #[must_use]
    pub fn token_leading(&self, id: TokenId) -> &[ArenaTrivia] {
        let t = &self.tokens[id.0 as usize];
        let s = t.lead_start as usize;
        &self.trivia[s..s + t.lead_len as usize]
    }

    /// Returns the trailing trivia slice of `id`.
    #[must_use]
    pub fn token_trailing(&self, id: TokenId) -> &[ArenaTrivia] {
        let t = &self.tokens[id.0 as usize];
        let s = t.trail_start as usize;
        &self.trivia[s..s + t.trail_len as usize]
    }

    /// Returns the raw non-trivia text of `id`.
    #[must_use]
    pub fn token_text(&self, id: TokenId) -> &str {
        let t = &self.tokens[id.0 as usize];
        let s = t.text_start as usize;
        &self.src[s..s + t.text_len as usize]
    }

    /// Returns the raw text of a trivia item.
    #[must_use]
    pub fn trivia_text(&self, tr: ArenaTrivia) -> &str {
        tr.text(&self.src)
    }

    /// Returns the full lossless source slice (`leading + text + trailing`) of `id`.
    #[must_use]
    pub fn token_full_text(&self, id: TokenId) -> &str {
        let t = &self.tokens[id.0 as usize];
        let s = t.full_start as usize;
        &self.src[s..s + t.full_len as usize]
    }

    /// Returns `(start, end)` byte range of `id` including leading and trailing trivia.
    #[must_use]
    pub fn token_full_range(&self, id: TokenId) -> (usize, usize) {
        let t = &self.tokens[id.0 as usize];
        let s = t.full_start as usize;
        (s, s + t.full_len as usize)
    }

    /// Returns `(start, end)` byte range of `id`'s raw non-trivia text.
    #[must_use]
    pub fn token_trimmed_range(&self, id: TokenId) -> (usize, usize) {
        let t = &self.tokens[id.0 as usize];
        let s = t.text_start as usize;
        (s, s + t.text_len as usize)
    }

    /// Returns `(start, end)` byte range of `id` including trivia.
    #[must_use]
    pub fn node_full_range(&self, id: NodeId) -> (usize, usize) {
        let n = &self.nodes[id.0 as usize];
        let s = n.full_start as usize;
        (s, s + n.full_len as usize)
    }

    /// Returns `(start, end)` byte range of `id` excluding outer leading/trailing trivia.
    #[must_use]
    pub fn node_trimmed_range(&self, id: NodeId) -> (usize, usize) {
        let n = &self.nodes[id.0 as usize];
        if n.first_tok == ARENA_NO_TOKEN || n.last_tok == ARENA_NO_TOKEN {
            let s = n.full_start as usize;
            return (s, s);
        }
        let first = &self.tokens[n.first_tok as usize];
        let last = &self.tokens[n.last_tok as usize];
        let start = first.text_start as usize;
        let end = (last.text_start + last.text_len) as usize;
        (start, end.max(start))
    }

    /// Returns the first descendant [`TokenId`] of `id` in `O(1)`.
    #[must_use]
    pub fn first_token(&self, id: NodeId) -> Option<TokenId> {
        let idx = self.nodes[id.0 as usize].first_tok;
        (idx != ARENA_NO_TOKEN).then_some(TokenId(idx))
    }

    /// Returns the last descendant [`TokenId`] of `id` in `O(1)`.
    #[must_use]
    pub fn last_token(&self, id: NodeId) -> Option<TokenId> {
        let idx = self.nodes[id.0 as usize].last_tok;
        (idx != ARENA_NO_TOKEN).then_some(TokenId(idx))
    }

    /// Returns `true` if `id` contains an internal newline strictly between its first and last
    /// descendant tokens (i.e., excluding the first token's leading trivia and the last token's
    /// trailing trivia).
    #[must_use]
    pub fn node_has_internal_newline(&self, id: NodeId) -> bool {
        let n = &self.nodes[id.0 as usize];
        if !n.has_any_newline() || n.first_tok == ARENA_NO_TOKEN || n.first_tok == n.last_tok {
            return false;
        }
        let first = n.first_tok as usize;
        let last = n.last_tok as usize;
        for idx in first..=last {
            let tok = &self.tokens[idx];
            if !tok.has_any_newline() {
                continue;
            }
            if idx == first {
                if tok.has_trailing_newline() {
                    return true;
                }
            } else if idx == last {
                if self
                    .token_leading(TokenId(u32::try_from(idx).unwrap_or(u32::MAX)))
                    .iter()
                    .any(|tr| tr.is_newline())
                {
                    return true;
                }
            } else {
                return true;
            }
        }
        false
    }

    /// Returns the exact lossless source slice of `id` in `O(1)`.
    #[must_use]
    pub fn node_full_text(&self, id: NodeId) -> &str {
        let (s, e) = self.node_full_range(id);
        &self.src[s..e]
    }

    /// Appends the exact lossless source text of `id` into `out`.
    pub fn write_node_full_text(&self, id: NodeId, out: &mut String) {
        out.push_str(self.node_full_text(id));
    }

    /// Reconstructs exact lossless full text of the entire tree by traversing tokens in order.
    #[must_use]
    pub fn full_text(&self) -> String {
        let mut out = String::with_capacity(self.src.len());
        self.write_subtree_tokens(self.root, &mut out);
        out
    }

    fn write_subtree_tokens(&self, id: NodeId, out: &mut String) {
        let n = self.nodes[id.0 as usize];
        let s = n.child_start as usize;
        let e = s + n.child_len as usize;
        for idx in s..e {
            let child = self.children[idx];
            if let Some(tid) = child.as_token() {
                for tr in self.token_leading(tid) {
                    out.push_str(tr.text(&self.src));
                }
                out.push_str(self.token_text(tid));
                for tr in self.token_trailing(tid) {
                    out.push_str(tr.text(&self.src));
                }
            } else if let Some(cid) = child.as_node() {
                self.write_subtree_tokens(cid, out);
            }
        }
    }

    /// Pushes a new interior [`ArenaNode`] from `children_slice`, computing `full_start`,
    /// `full_len`, `first_tok`, `last_tok`, and bottom-up `flags` in `O(children.len())`.
    pub fn push_node(
        &mut self,
        kind: SyntaxKind,
        children_slice: &[ArenaChild],
        fallback_offset: usize,
        is_error: bool,
    ) -> NodeId {
        let child_start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
        self.children.extend_from_slice(children_slice);
        let child_len = u32::try_from(children_slice.len()).unwrap_or(u32::MAX);
        let node = self.summarize_node(kind, child_start, child_len, fallback_offset, is_error);
        let id = NodeId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node);
        id
    }

    /// Recomputes `full_start`, `full_len`, `first_tok`, `last_tok`, and propagated `flags` of the
    /// existing node `id` from its current children, exactly as [`Self::push_node`] would.
    ///
    /// Children must already be up to date. The node's `ARENA_FLAG_HAS_ERROR` bit is kept.
    pub(crate) fn refresh_node(&mut self, id: NodeId, fallback_offset: usize) {
        let n = self.nodes[id.0 as usize];
        let is_error = (n.flags & ARENA_FLAG_HAS_ERROR) != 0;
        self.nodes[id.0 as usize] =
            self.summarize_node(n.kind, n.child_start, n.child_len, fallback_offset, is_error);
    }

    fn summarize_node(
        &self,
        kind: SyntaxKind,
        child_start: u32,
        child_len: u32,
        fallback_offset: usize,
        is_error: bool,
    ) -> ArenaNode {
        let cs = child_start as usize;
        let children_slice = &self.children[cs..cs + child_len as usize];
        let mut flags = if is_error { ARENA_FLAG_HAS_ERROR } else { 0 };
        let mut first_tok = ARENA_NO_TOKEN;
        let mut last_tok = ARENA_NO_TOKEN;
        let mut full_start = u32::try_from(fallback_offset).unwrap_or(u32::MAX);
        let mut full_end = full_start;
        let mut have_span = false;

        for &ch in children_slice {
            if let Some(tid) = ch.as_token() {
                let t = self.tokens[tid.0 as usize];
                flags |= t.flags & ARENA_NODE_PROPAGATE_MASK;
                if first_tok == ARENA_NO_TOKEN {
                    first_tok = tid.0;
                }
                last_tok = tid.0;
                if have_span {
                    full_end = full_end.max(t.full_start + t.full_len);
                } else {
                    full_start = t.full_start;
                    full_end = t.full_start + t.full_len;
                    have_span = true;
                }
            } else if let Some(nid) = ch.as_node() {
                let n = self.nodes[nid.0 as usize];
                flags |= n.flags & ARENA_NODE_PROPAGATE_MASK;
                if n.first_tok != ARENA_NO_TOKEN {
                    if first_tok == ARENA_NO_TOKEN {
                        first_tok = n.first_tok;
                    }
                    last_tok = n.last_tok;
                }
                if n.full_len > 0 || n.first_tok != ARENA_NO_TOKEN {
                    if have_span {
                        full_end = full_end.max(n.full_start + n.full_len);
                    } else {
                        full_start = n.full_start;
                        full_end = n.full_start + n.full_len;
                        have_span = true;
                    }
                }
            }
        }

        ArenaNode {
            kind,
            flags,
            child_start,
            child_len,
            full_start,
            full_len: full_end.saturating_sub(full_start),
            first_tok,
            last_tok,
        }
    }

    /// Finds the leaf [`TokenId`] covering `byte_offset` in `O(log N)` using binary search over
    /// `self.tokens`.
    #[must_use]
    pub fn token_at_offset(&self, byte_offset: usize) -> Option<TokenId> {
        if self.tokens.is_empty() {
            return None;
        }
        let target = u32::try_from(byte_offset).unwrap_or(u32::MAX);
        let idx = self
            .tokens
            .partition_point(|t| t.full_start <= target)
            .saturating_sub(1);
        let t = self.tokens[idx];
        if target >= t.full_start && target < t.full_start + t.full_len {
            return Some(TokenId(u32::try_from(idx).unwrap_or(u32::MAX)));
        }
        if byte_offset == self.src.len() {
            return Some(TokenId(
                u32::try_from(self.tokens.len() - 1).unwrap_or(u32::MAX),
            ));
        }
        None
    }

    /// Returns `true` if `id` or any descendant has `kind == target`.
    #[must_use]
    pub fn contains_kind(&self, id: NodeId, target: SyntaxKind) -> bool {
        let n = self.nodes[id.0 as usize];
        if n.kind == target {
            return true;
        }
        let s = n.child_start as usize;
        let e = s + n.child_len as usize;
        for idx in s..e {
            let ch = self.children[idx];
            if let Some(tid) = ch.as_token() {
                if self.tokens[tid.0 as usize].kind == target {
                    return true;
                }
            } else if let Some(cid) = ch.as_node()
                && self.contains_kind(cid, target)
            {
                return true;
            }
        }
        false
    }

    /// Collects all non-empty non-trivia token raw texts in source order (flat linear scan).
    #[must_use]
    pub fn non_trivia_token_texts(&self) -> Vec<&str> {
        self.tokens
            .iter()
            .filter(|t| t.text_len > 0)
            .map(|t| {
                let s = t.text_start as usize;
                &self.src[s..s + t.text_len as usize]
            })
            .collect()
    }

    /// Collects all comment raw texts in source order (flat linear scan).
    #[must_use]
    pub fn comment_texts(&self) -> Vec<&str> {
        if !self.node(self.root).has_comments() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (i, t) in self.tokens.iter().enumerate() {
            if !t.has_comments() {
                continue;
            }
            let tid = TokenId(u32::try_from(i).unwrap_or(u32::MAX));
            for tr in self.token_leading(tid) {
                if tr.is_comment() {
                    out.push(tr.text(&self.src));
                }
            }
            for tr in self.token_trailing(tid) {
                if tr.is_comment() {
                    out.push(tr.text(&self.src));
                }
            }
        }
        out
    }

    /// Collects all comments in source order with their owning non-trivia token index and slot.
    #[must_use]
    pub fn comment_attachments(&self) -> Vec<CommentAttachment> {
        let mut out = Vec::new();
        let mut tok_idx = 0usize;
        for (i, t) in self.tokens.iter().enumerate() {
            if t.has_comments() {
                let tid = TokenId(u32::try_from(i).unwrap_or(u32::MAX));
                for tr in self.token_leading(tid) {
                    if tr.is_comment() {
                        out.push(CommentAttachment {
                            token_index: tok_idx,
                            slot: CommentSlot::Leading,
                            text: tr.text(&self.src).to_owned(),
                        });
                    }
                }
                for tr in self.token_trailing(tid) {
                    if tr.is_comment() {
                        out.push(CommentAttachment {
                            token_index: tok_idx,
                            slot: CommentSlot::Trailing,
                            text: tr.text(&self.src).to_owned(),
                        });
                    }
                }
            }
            if t.text_len > 0 {
                tok_idx += 1;
            }
        }
        out
    }
}

/// Canonical kind label for a grammar terminal in a flat read-only [`kayo_native_rt::SyntaxArena`].
#[must_use]
pub fn cfg_term_kind_name(term: &crate::lang::grammar_lr::CfgTerm) -> &str {
    match term {
        crate::lang::grammar_lr::CfgTerm::Eof => "Eof",
        crate::lang::grammar_lr::CfgTerm::Lit(_) => "Lit",
        crate::lang::grammar_lr::CfgTerm::Tok(name) => name.as_str(),
    }
}

/// Parses `src` with `g` into a flat read-only [`kayo_native_rt::SyntaxArena`] using the shared
/// Van Wyk context-aware `LALR(1)` parser (exact parity with Native and Wasm codegen).
///
/// # Errors
///
/// Returns `"parse-error"` if `src` fails to lex or parse under `g`.
pub fn parse_grammar_flat_arena(
    g: &crate::lang::core_ir::CoreGrammar,
    src: &str,
) -> Result<kayo_native_rt::SyntaxArena, &'static str> {
    use crate::lang::grammar_lr::{
        LrAction, cached_lalr1_table, scan_next_token_context_aware,
        try_skip_grammar_trivia_for_grammar,
    };

    let table = cached_lalr1_table(g);
    let line_index = kayo_native_rt::LineIndex::new(src);
    let mut arena = kayo_native_rt::SyntaxArena::new(src);
    let start = try_skip_grammar_trivia_for_grammar(g, src, 0).map_err(|_| "parse-error")?;
    let mut states: Vec<usize> = vec![0];
    let mut node_stack: Vec<(u64, Option<(usize, usize)>)> = Vec::new();
    let mut pos = start;

    loop {
        let Some(&st) = states.last() else {
            return Err("parse-error");
        };
        let Some((tid, _tok_text, tok_start, next_pos)) =
            scan_next_token_context_aware(g, &table, st, src, pos)
        else {
            return Err("parse-error");
        };
        let Some(&act) = table.actions.get(st).and_then(|row| row.get(&tid)) else {
            return Err("parse-error");
        };
        match act {
            LrAction::NonAssocError => return Err("parse-error"),
            LrAction::Accept => {
                let Some((root_id, _)) = node_stack.pop() else {
                    return Err("parse-error");
                };
                arena.set_root(root_id);
                return Ok(arena);
            }
            LrAction::Shift(next_st) => {
                let kind = table.cfg.terms.get(tid).map_or("", cfg_term_kind_name);
                let (line, col) = line_index.line_col(src, tok_start);
                let nid = arena.push_leaf(kind, tok_start, next_pos, line, col);
                states.push(next_st);
                node_stack.push((nid, Some((tok_start, next_pos))));
                pos = try_skip_grammar_trivia_for_grammar(g, src, next_pos)
                    .map_err(|_| "parse-error")?;
            }
            LrAction::Reduce(prod_idx) => {
                let Some(prod) = table.cfg.prods.get(prod_idx) else {
                    return Err("parse-error");
                };
                let pop_n = prod.rhs.len();
                if states.len() <= pop_n || node_stack.len() < pop_n {
                    return Err("parse-error");
                }
                let ch_start = node_stack.len() - pop_n;
                let mut child_ids = Vec::with_capacity(pop_n);
                let mut first_span: Option<usize> = None;
                let mut last_span: Option<usize> = None;
                for (cid, sp) in node_stack.drain(ch_start..) {
                    child_ids.push(cid);
                    if let Some((s, e)) = sp {
                        if first_span.is_none() {
                            first_span = Some(s);
                        }
                        last_span = Some(e);
                    }
                }
                states.truncate(states.len() - pop_n);
                let (span_opt, s, e) = match (first_span, last_span) {
                    (Some(s), Some(e)) => (Some((s, e)), s, e),
                    _ => (None, pos, pos),
                };
                let (line, col) = line_index.line_col(src, s);
                let lhs_kind = table
                    .cfg
                    .nonterms
                    .get(prod.lhs)
                    .map_or("", |nt| nt.name.as_str());
                let nid = arena.push_node(lhs_kind, &child_ids, s, e, line, col);
                let Some(&top_st) = states.last() else {
                    return Err("parse-error");
                };
                let Some(&next_st) = table.gotos.get(top_st).and_then(|row| row.get(&prod.lhs))
                else {
                    return Err("parse-error");
                };
                states.push(next_st);
                node_stack.push((nid, span_opt));
            }
        }
    }
}

/// Converts a flat [`kayo_native_rt::SyntaxArena`] into its canonical `CoreEval` [`crate::lang::val::Val`]
/// struct representation (exact structural/JSON/canonical parity with Native and Wasm).
#[must_use]
pub fn flat_syntax_arena_to_val(arena: &kayo_native_rt::SyntaxArena) -> crate::lang::val::Val {
    use crate::lang::core_ir::IntWidth;
    use crate::lang::val::{ListVal, Val};
    use std::collections::BTreeMap;

    let nodes: ListVal = arena
        .nodes()
        .iter()
        .map(|n| {
            let mut fields = BTreeMap::new();
            fields.insert("child_len".to_owned(), Val::Int(IntWidth::U64, i128::from(n.child_len)));
            fields.insert("child_start".to_owned(), Val::Int(IntWidth::U64, i128::from(n.child_start)));
            fields.insert("col".to_owned(), Val::Int(IntWidth::U64, i128::from(n.col)));
            fields.insert("end".to_owned(), Val::Int(IntWidth::U64, i128::from(n.end)));
            fields.insert("is_leaf".to_owned(), Val::Bool(n.is_leaf));
            fields.insert("kind".to_owned(), Val::str(n.kind.as_str()));
            fields.insert("line".to_owned(), Val::Int(IntWidth::U64, i128::from(n.line)));
            fields.insert("start".to_owned(), Val::Int(IntWidth::U64, i128::from(n.start)));
            Val::structure("SyntaxArenaNode", fields)
        })
        .collect();
    let children: ListVal = arena
        .children_pool()
        .iter()
        .map(|&cid| Val::Int(IntWidth::U64, i128::from(cid)))
        .collect();
    let mut fields = BTreeMap::new();
    fields.insert("children".to_owned(), Val::List(children));
    fields.insert("nodes".to_owned(), Val::List(nodes));
    fields.insert("root".to_owned(), Val::Int(IntWidth::U64, i128::from(arena.root())));
    fields.insert("src".to_owned(), Val::str(arena.source()));
    Val::structure("SyntaxArena", fields)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf16_and_scalar_coordinates_handle_multibyte_chars() {
        let src = "let s = \"é😀\"; x";
        let x_off = src.rfind('x').expect("x");
        let (line, col_scalar) = offset_to_line_col(src, x_off);
        let (line0, col0_utf16) = offset_to_utf16_line_col(src, x_off);
        assert_eq!(line, 1);
        assert_eq!(line0, 0);
        assert_eq!(col0_utf16, col_scalar);
        assert_eq!(
            utf16_pos_to_line_col(src, line0, col0_utf16),
            (line, col_scalar)
        );
    }

    #[test]
    fn arena_roslyn_trivia_ownership_keeps_trailing_comments_pinned_and_lossless() {
        let src = "// header\nfn f() -> Int {\n    let x = 1; // keep on x\n\n    // before y\n    let y = 2;\n    x + y\n}\n// eof\n";
        let cst = crate::lang::fmt::parse_kayo_cst(src);
        assert!(cst.is_ok());
        assert_eq!(cst.arena.full_text(), src);

        let semi_id = cst
            .arena
            .tokens
            .iter()
            .enumerate()
            .find_map(|(i, t)| {
                let tid = TokenId(u32::try_from(i).expect("token index fits u32"));
                (t.text_len > 0
                    && cst.arena.token_text(tid) == ";"
                    && cst
                        .arena
                        .token_trailing(tid)
                        .iter()
                        .any(|tr| tr.text(src) == "// keep on x"))
                .then_some(tid)
            })
            .expect("`;` owns trailing `// keep on x`");
        let next_let = TokenId(semi_id.0 + 1);
        assert_eq!(cst.arena.token_text(next_let), "let");
        assert!(
            cst.arena
                .token_leading(next_let)
                .iter()
                .any(|tr| tr.text(src) == "// before y"),
            "`let` owns leading `// before y`"
        );
        let eof = TokenId(u32::try_from(cst.arena.tokens.len() - 1).expect("eof index fits u32"));
        assert!(
            cst.arena
                .token_leading(eof)
                .iter()
                .any(|tr| tr.text(src) == "// eof"),
            "EOF owns `// eof`"
        );
    }

    #[test]
    fn arena_preserves_forty_thousand_comments_in_one_gap() {
        const N: usize = 40_000;
        let mut src = String::from("fn f() -> Int {\n    0\n");
        for i in 0..N {
            src.push_str("    // c");
            src.push_str(&i.to_string());
            src.push('\n');
        }
        src.push_str("}\n");
        let cst = crate::lang::fmt::parse_kayo_cst(&src);
        assert!(cst.is_ok(), "{:?}", cst.diagnostics.first());
        assert_eq!(cst.arena.full_text(), src);

        let close = cst
            .arena
            .tokens
            .iter()
            .enumerate()
            .rev()
            .find_map(|(i, t)| {
                let tid = TokenId(u32::try_from(i).expect("token index fits u32"));
                (t.text_len > 0 && cst.arena.token_text(tid) == "}").then_some(tid)
            })
            .expect("closing `}`");
        let leading = cst.arena.token_leading(close);
        assert!(leading.len() > usize::from(u16::MAX), "gap must exceed the old u16 item cap");
        let comments: Vec<&str> = leading
            .iter()
            .filter(|tr| tr.is_comment())
            .map(|tr| tr.text(&src))
            .collect();
        assert_eq!(comments.len(), N);
        assert_eq!(comments.first().copied(), Some("// c0"));
        assert_eq!(comments.last().copied(), Some("// c39999"));
        assert_eq!(cst.arena.comment_texts().len(), N);
        assert!(cst.arena.token(close).has_leading_comment());
    }

    #[test]
    fn world1_digest_unchanged_without_parse_arena_calls() {
        let base = r#"
enum E { Num(Int), Add(E, E) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar G: Lex <-> E {
    E {
        Num(n) <-> E::Num(n);
        a:E "+" b:E <-> E::Add(a, b);
        precedence { left E::Add; }
    }
}
fn parse(s: Str) -> Option<E> { G_parse_str(s) }
"#;
        let with_w2_arena = format!(
            "{base}\ntest arena_check {{ match G_parse_arena(\"1 + 2\") {{ Result::Ok(a) => SyntaxArena::node_count(a), Result::Err(_) => 0 }} }}\n"
        );
        let core_base = crate::lang::elaborate_spec(base).expect("base spec");
        let core_w2 = crate::lang::elaborate_spec(&with_w2_arena).expect("w2 arena spec");
        assert_eq!(core_base.semantic_digest, core_w2.semantic_digest);
    }
}
