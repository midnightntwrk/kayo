#![forbid(unsafe_code)]
//! Shared output buffer and arena-native comment/trivia emitter for the unified compiled CST
//! formatter (`FMT-20`/`FMT-21`).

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
/// byte offset immediately following the last non-trivia token text, BEFORE any trailing comment),
/// so canonical trailing separators can be inserted accurately without scanning strings for `" //"`.
pub(crate) struct FmtBuffer {
    pub(crate) out: String,
    pub(crate) indent: usize,
    pub(crate) indent_width: usize,
    pub(crate) last_token_end_pos: usize,
}

impl FmtBuffer {
    pub(crate) fn new(capacity: usize, indent_width: usize) -> Self {
        Self {
            out: String::with_capacity(capacity),
            indent: 0,
            indent_width,
            last_token_end_pos: 0,
        }
    }

    #[inline]
    pub(crate) fn at_line_start(&self) -> bool {
        self.out.is_empty() || self.out.ends_with('\n')
    }

    #[inline]
    pub(crate) fn push_indent_levels(&mut self, levels: usize) {
        const SPACES: &str = "                                                                ";
        let mut rem = levels * self.indent_width;
        while rem > 0 {
            let chunk = rem.min(SPACES.len());
            self.out.push_str(&SPACES[..chunk]);
            rem -= chunk;
        }
    }

    #[inline]
    pub(crate) fn ensure_newline(&mut self) {
        if !self.at_line_start() {
            self.out.push('\n');
        }
    }

    #[inline]
    pub(crate) fn ensure_blank_line(&mut self) {
        if self.out.is_empty() {
            return;
        }
        self.ensure_newline();
        if !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
    }

    #[inline]
    pub(crate) fn push_token_text(&mut self, text: &str) {
        self.out.push_str(text);
        self.last_token_end_pos = self.out.len();
    }

    /// Inserts `sep` immediately after the most recently emitted non-trivia token text, BEFORE any
    /// trailing comment on that token.
    pub(crate) fn insert_sep_at_last_token(&mut self, sep: &str) {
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
            self.out.push_str(&text.replace("\r\n", "\n"));
        } else {
            self.out.push_str(text);
        }
        self.last_token_end_pos = self.out.trim_end_matches(['\n', '\r']).len();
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
                        self.out.push(' ');
                        self.out.push_str(text);
                    }
                    _ => {
                        res.emitted_own_line = true;
                        let want_blank = if prev_was_comment {
                            newlines_since_comment >= 2
                        } else {
                            newlines_since_comment >= 1 && !self.out.is_empty()
                        };
                        if want_blank && !self.out.is_empty() && !self.out.ends_with("{\n") {
                            self.ensure_blank_line();
                        } else {
                            self.ensure_newline();
                        }
                        self.push_indent_levels(indent_levels);
                        self.out.push_str(text);
                        self.out.push('\n');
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
                self.out.push(' ');
                self.out.push_str(item.text(src));
                if item.kind == TriviaKind::LineComment {
                    res.emitted_line_comment = true;
                }
            }
        }
        if res.emitted_line_comment {
            self.out.push('\n');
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
                self.out.push_str(item.text(src));
                self.out.push('\n');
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
                    newlines_since_comment >= 1 && !self.out.is_empty()
                };
                if want_blank {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
                self.push_indent_levels(indent_levels);
                self.out.push_str(item.text(src));
                self.out.push('\n');
                prev_was_comment = true;
                newlines_since_comment = 0;
            }
        }
        prev_was_comment
    }
}
