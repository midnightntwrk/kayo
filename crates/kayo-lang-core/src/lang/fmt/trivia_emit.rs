#![forbid(unsafe_code)]
//! Shared output buffer and arena-native comment/trivia emitter for the unified compiled CST
//! formatter (`FMT-20`/`FMT-21`/`FMT-27`).
//!
//! Monomorphized over `const VERIFY: bool`:
//! - `VERIFY = false`: builds canonical output in `out: String` with zero extra runtime branches.
//! - `VERIFY = true`: zero-allocation Pass-2 idempotence verifier comparing every emitted slice
//!   directly against `verify_target: &str` with fail-fast mismatch detection.

use crate::lang::syntax_tree::{SyntaxArena, TokenId};
use crate::lang::trivia::TriviaKind;

/// Outcome flags returned when emitting leading comments so callers can update `prev` state.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct LeadingCommentResult {
    pub(crate) emitted_own_line: bool,
    pub(crate) emitted_inline_block: bool,
}

/// Outcome flags returned when emitting trailing comments.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct TrailingCommentResult {
    pub(crate) emitted_any: bool,
    pub(crate) emitted_line_comment: bool,
    pub(crate) emitted_block_comment: bool,
}

/// Shared formatting output buffer tracking exact indentation and `last_token_end_pos` (the exact
/// byte offset immediately following the last non-trivia token text, BEFORE any trailing comment).
pub(crate) struct FmtBuffer<'v, const VERIFY: bool = false> {
    pub(crate) out: String,
    verify_target: &'v str,
    verify_pos: usize,
    pub(crate) verify_failed: bool,
    pub(crate) indent: usize,
    pub(crate) indent_width: usize,
    pub(crate) last_token_end_pos: usize,
}

impl FmtBuffer<'static, false> {
    pub(crate) fn new(capacity: usize, indent_width: usize) -> Self {
        Self {
            out: String::with_capacity(capacity),
            verify_target: "",
            verify_pos: 0,
            verify_failed: false,
            indent: 0,
            indent_width,
            last_token_end_pos: 0,
        }
    }
}

impl<'v> FmtBuffer<'v, true> {
    pub(crate) const fn new_verify(expected: &'v str, indent_width: usize) -> Self {
        Self {
            out: String::new(),
            verify_target: expected,
            verify_pos: 0,
            verify_failed: false,
            indent: 0,
            indent_width,
            last_token_end_pos: 0,
        }
    }

    #[inline]
    pub(crate) const fn matches_exact(&self) -> bool {
        !self.verify_failed && self.verify_pos == self.verify_target.len()
    }
}

impl<const VERIFY: bool> FmtBuffer<'_, VERIFY> {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        if VERIFY {
            self.verify_pos
        } else {
            self.out.len()
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub(crate) fn ends_with_byte(&self, b: u8) -> bool {
        if VERIFY {
            self.verify_pos > 0 && self.verify_target.as_bytes()[self.verify_pos - 1] == b
        } else {
            self.out.as_bytes().last() == Some(&b)
        }
    }

    #[inline]
    pub(crate) fn ends_with_str(&self, suffix: &str) -> bool {
        if VERIFY {
            self.verify_target.as_bytes()[..self.verify_pos].ends_with(suffix.as_bytes())
        } else {
            self.out.ends_with(suffix)
        }
    }

    #[inline]
    pub(crate) fn rendered_since(&self, start_pos: usize) -> &str {
        if VERIFY {
            if self.verify_failed || start_pos > self.verify_pos {
                ""
            } else {
                &self.verify_target[start_pos..self.verify_pos]
            }
        } else {
            &self.out[start_pos..]
        }
    }

    #[inline]
    pub(crate) fn push_byte(&mut self, b: u8) {
        if VERIFY {
            if !self.verify_failed {
                if self.verify_target.as_bytes().get(self.verify_pos) == Some(&b) {
                    self.verify_pos += 1;
                } else {
                    self.verify_failed = true;
                }
            }
        } else {
            self.out.push(char::from(b));
        }
    }

    #[inline]
    pub(crate) fn push_str(&mut self, s: &str) {
        if VERIFY {
            if !self.verify_failed {
                let end = self.verify_pos + s.len();
                if end <= self.verify_target.len()
                    && self.verify_target.as_bytes()[self.verify_pos..end] == *s.as_bytes()
                {
                    self.verify_pos = end;
                } else {
                    self.verify_failed = true;
                }
            }
        } else {
            self.out.push_str(s);
        }
    }

    #[inline]
    pub(crate) fn at_line_start(&self) -> bool {
        self.is_empty() || self.ends_with_byte(b'\n')
    }

    #[inline]
    pub(crate) fn push_indent_levels(&mut self, levels: usize) {
        const SPACES: &str = "                                                                ";
        let mut rem = levels * self.indent_width;
        while rem > 0 {
            let chunk = rem.min(SPACES.len());
            self.push_str(&SPACES[..chunk]);
            rem -= chunk;
        }
    }

    #[inline]
    pub(crate) fn ensure_newline(&mut self) {
        if !self.at_line_start() {
            self.push_byte(b'\n');
        }
    }

    #[inline]
    pub(crate) fn ensure_blank_line(&mut self) {
        if self.is_empty() {
            return;
        }
        self.ensure_newline();
        if !self.ends_with_str("\n\n") {
            self.push_byte(b'\n');
        }
    }

    #[inline]
    pub(crate) fn push_token_text(&mut self, text: &str) {
        self.push_str(text);
        self.last_token_end_pos = self.len();
    }

    /// Inserts `sep` immediately after the most recently emitted non-trivia token text, BEFORE any
    /// trailing comment on that token.
    pub(crate) fn insert_sep_at_last_token(&mut self, sep: &str) {
        if VERIFY {
            if self.verify_pos == self.last_token_end_pos {
                self.push_str(sep);
                self.last_token_end_pos = self.verify_pos;
            } else {
                // Canonical Pass-1 output already placed any trailing separator before trailing
                // comments, so needing a retroactive insertion on Pass 2 signals non-idempotence.
                self.verify_failed = true;
            }
            return;
        }
        let pos = self.last_token_end_pos.min(self.out.len());
        if self.out.is_char_boundary(pos) {
            self.out.insert_str(pos, sep);
            self.last_token_end_pos = pos + sep.len();
        } else {
            self.out.push_str(sep);
            self.last_token_end_pos = self.out.len();
        }
    }

    /// Emits a raw verbatim slice (e.g. `fmt_off` or `Error` node), normalizing `\r\n` to `\n`
    /// and updating `last_token_end_pos` to the end of the non-newline verbatim content.
    pub(crate) fn push_verbatim(&mut self, text: &str) {
        if text.contains('\r') {
            if VERIFY {
                for (i, chunk) in text.split("\r\n").enumerate() {
                    if i > 0 {
                        self.push_byte(b'\n');
                    }
                    if !chunk.is_empty() {
                        self.push_str(chunk);
                    }
                }
            } else {
                self.out.push_str(&text.replace("\r\n", "\n"));
            }
        } else {
            self.push_str(text);
        }
        if VERIFY {
            let mut end = self.verify_pos;
            let bytes = self.verify_target.as_bytes();
            while end > 0 && matches!(bytes[end - 1], b'\n' | b'\r') {
                end -= 1;
            }
            self.last_token_end_pos = end;
        } else {
            self.last_token_end_pos = self.out.trim_end_matches(['\n', '\r']).len();
        }
    }

    /// Emits leading comments attached to `tok` (`O(1)` skip when token has no leading comments).
    pub(crate) fn emit_leading_comments_arena(
        &mut self,
        arena: &SyntaxArena,
        tok: TokenId,
        allow_inline_block: bool,
        indent_levels: usize,
    ) -> LeadingCommentResult {
        if !arena.token(tok).has_leading_comment() {
            return LeadingCommentResult::default();
        }
        let src = arena.source();
        let mut res = LeadingCommentResult::default();
        let mut prev_was_comment = false;
        let mut newlines_since_comment = 0usize;
        for &item in arena.token_leading(tok) {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                let text = item.text(src);
                match item.kind {
                    TriviaKind::BlockComment
                        if allow_inline_block
                            && !self.at_line_start()
                            && !text.contains('\n') =>
                    {
                        res.emitted_inline_block = true;
                        self.push_byte(b' ');
                        self.push_str(text);
                    }
                    _ => {
                        res.emitted_own_line = true;
                        let want_blank = if prev_was_comment {
                            newlines_since_comment >= 2
                        } else {
                            newlines_since_comment >= 1 && !self.is_empty()
                        };
                        if want_blank && !self.is_empty() && !self.ends_with_str("{\n") {
                            self.ensure_blank_line();
                        } else {
                            self.ensure_newline();
                        }
                        self.push_indent_levels(indent_levels);
                        self.push_str(text);
                        self.push_byte(b'\n');
                        prev_was_comment = true;
                        newlines_since_comment = 0;
                    }
                }
            }
        }
        if prev_was_comment && newlines_since_comment >= 2 {
            self.ensure_blank_line();
        }
        res
    }

    /// Emits trailing comments attached to `tok` without disturbing `last_token_end_pos` (`O(1)`
    /// skip when token has no trailing comments).
    pub(crate) fn emit_trailing_comments_arena(
        &mut self,
        arena: &SyntaxArena,
        tok: TokenId,
        drop_comments: bool,
    ) -> TrailingCommentResult {
        let mut res = TrailingCommentResult::default();
        if drop_comments || !arena.token(tok).has_trailing_comment() {
            return res;
        }
        let src = arena.source();
        for &item in arena.token_trailing(tok) {
            if item.is_comment() {
                res.emitted_any = true;
                if item.kind == TriviaKind::BlockComment {
                    res.emitted_block_comment = true;
                }
                self.push_byte(b' ');
                self.push_str(item.text(src));
                if item.kind == TriviaKind::LineComment {
                    res.emitted_line_comment = true;
                }
            }
        }
        if res.emitted_line_comment {
            self.push_byte(b'\n');
        }
        res
    }

    /// Emits dangling leading comments attached to a closing delimiter (`}`, `)`, `]`), preserving
    /// single blank lines between comment paragraphs.
    pub(crate) fn emit_dangling_leading_comments_arena(
        &mut self,
        arena: &SyntaxArena,
        close_tok: TokenId,
        indent_levels: usize,
    ) -> bool {
        if !arena.token(close_tok).has_leading_comment() {
            return false;
        }
        let src = arena.source();
        let mut saw_comment = false;
        let mut newlines_since_comment = 0usize;
        for &item in arena.token_leading(close_tok) {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                if saw_comment && newlines_since_comment >= 2 {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
                self.push_indent_levels(indent_levels);
                self.push_str(item.text(src));
                self.push_byte(b'\n');
                saw_comment = true;
                newlines_since_comment = 0;
            }
        }
        saw_comment
    }

    /// Emits EOF leading comments attached to the synthetic `Eof` token, preserving blank lines.
    pub(crate) fn emit_eof_comments_arena(
        &mut self,
        arena: &SyntaxArena,
        eof: TokenId,
        indent_levels: usize,
    ) -> bool {
        if !arena.token(eof).has_leading_comment() {
            return false;
        }
        let src = arena.source();
        let mut prev_was_comment = false;
        let mut newlines_since_comment = 0usize;
        for &item in arena.token_leading(eof) {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                let want_blank = if prev_was_comment {
                    newlines_since_comment >= 2
                } else {
                    newlines_since_comment >= 1 && !self.is_empty()
                };
                if want_blank {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
                self.push_indent_levels(indent_levels);
                self.push_str(item.text(src));
                self.push_byte(b'\n');
                prev_was_comment = true;
                newlines_since_comment = 0;
            }
        }
        prev_was_comment
    }
}
