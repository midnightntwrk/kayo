#![forbid(unsafe_code)]
//! Shared output buffer, comment/trivia emitter, and shallow CST inspection helpers used by BOTH
//! the native `kayo-lang` formatter (`fmt/kayo.rs`) and the generic `grammar` formatter
//! (`fmt/generic.rs`).

use crate::lang::syntax_tree::{GreenElement, GreenNode, GreenToken};
use crate::lang::trivia::TriviaKind;

/// Outcome flags returned when emitting leading comments so callers can update coverage & `prev`.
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
    pub(crate) fn push_indent(&mut self) {
        self.push_indent_levels(self.indent);
    }

    #[inline]
    pub(crate) fn push_indent_levels(&mut self, levels: usize) {
        let spaces = levels * self.indent_width;
        for _ in 0..spaces {
            self.out.push(' ');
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
    /// trailing `//` or `/* ... */` comment on that token.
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

    /// Emits a raw verbatim slice (e.g. `fmt_off` or `Error` node), updating `last_token_end_pos`
    /// to the end of the non-newline verbatim content.
    pub(crate) fn push_verbatim(&mut self, text: &str) {
        self.out.push_str(text);
        self.last_token_end_pos = self.out.trim_end_matches(['\n', '\r']).len();
    }

    /// Emits leading comments attached to `tok`, preserving single blank lines and inline
    /// `/* ... */` block comments when `allow_inline_block` is true.
    pub(crate) fn emit_leading_comments(
        &mut self,
        tok: &GreenToken,
        allow_inline_block: bool,
        indent_levels: usize,
    ) -> LeadingCommentResult {
        let mut res = LeadingCommentResult::default();
        let mut prev_was_comment = false;
        let mut newlines_since_comment = 0usize;
        for item in &tok.leading {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                match item.kind {
                    TriviaKind::BlockComment if allow_inline_block && !self.at_line_start() => {
                        res.emitted_inline_block = true;
                        if !self.out.ends_with([' ', '(', '[', '{']) {
                            self.out.push(' ');
                        }
                        self.out.push_str(&item.text);
                        self.out.push(' ');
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
                        self.out.push_str(&item.text);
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

    /// Emits trailing comments attached to `tok` without disturbing `last_token_end_pos`.
    pub(crate) fn emit_trailing_comments(
        &mut self,
        tok: &GreenToken,
        drop_comments: bool,
    ) -> TrailingCommentResult {
        let mut res = TrailingCommentResult::default();
        if drop_comments {
            return res;
        }
        for item in &tok.trailing {
            if item.is_comment() {
                res.emitted_any = true;
                if item.kind == TriviaKind::BlockComment {
                    res.emitted_block_comment = true;
                }
                self.out.push(' ');
                self.out.push_str(&item.text);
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
    pub(crate) fn emit_dangling_leading_comments(
        &mut self,
        close_tok: &GreenToken,
        indent_levels: usize,
    ) -> bool {
        let mut saw_comment = false;
        let mut newlines_since_comment = 0usize;
        for item in &close_tok.leading {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                if saw_comment && newlines_since_comment >= 2 {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
                self.push_indent_levels(indent_levels);
                self.out.push_str(&item.text);
                self.out.push('\n');
                saw_comment = true;
                newlines_since_comment = 0;
            }
        }
        saw_comment
    }

    /// Emits EOF leading comments attached to the synthetic `Eof` token, preserving blank lines.
    pub(crate) fn emit_eof_comments(&mut self, eof: &GreenToken, indent_levels: usize) -> bool {
        let mut prev_was_comment = false;
        let mut newlines_since_comment = 0usize;
        for item in &eof.leading {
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
                self.out.push_str(&item.text);
                self.out.push('\n');
                prev_was_comment = true;
                newlines_since_comment = 0;
            }
        }
        prev_was_comment
    }
}

/// Returns `true` if any token inside `node` carries comments (zero heap allocations).
pub(crate) fn node_has_comments(node: &GreenNode) -> bool {
    node.children.iter().any(|el| match el {
        GreenElement::Token(t) => t.has_comments(),
        GreenElement::Node(n) => node_has_comments(n),
    })
}

/// Returns the first leaf [`GreenToken`] inside `node` (skipping empty non-token nodes).
pub(crate) fn first_token(node: &GreenNode) -> Option<&GreenToken> {
    for el in &node.children {
        if let Some(t) = first_token_of_element(el) {
            return Some(t);
        }
    }
    None
}

/// Returns the last leaf [`GreenToken`] inside `node`.
pub(crate) fn last_token(node: &GreenNode) -> Option<&GreenToken> {
    for el in node.children.iter().rev() {
        if let Some(t) = last_token_of_element(el) {
            return Some(t);
        }
    }
    None
}

/// Returns the first non-empty leaf [`GreenToken`] inside `node` (skipping empty `Eof` tokens).
pub(crate) fn first_non_empty_token(node: &GreenNode) -> Option<&GreenToken> {
    for el in &node.children {
        match el {
            GreenElement::Token(t) if !t.text.is_empty() => return Some(t),
            GreenElement::Token(_) => {}
            GreenElement::Node(n) => {
                if let Some(t) = first_non_empty_token(n) {
                    return Some(t);
                }
            }
        }
    }
    None
}

/// Returns the last non-empty leaf [`GreenToken`] inside `node`.
pub(crate) fn last_non_empty_token(node: &GreenNode) -> Option<&GreenToken> {
    for el in node.children.iter().rev() {
        match el {
            GreenElement::Token(t) if !t.text.is_empty() => return Some(t),
            GreenElement::Token(_) => {}
            GreenElement::Node(n) => {
                if let Some(t) = last_non_empty_token(n) {
                    return Some(t);
                }
            }
        }
    }
    None
}

pub(crate) fn first_token_of_element(el: &GreenElement) -> Option<&GreenToken> {
    match el {
        GreenElement::Token(t) => Some(t),
        GreenElement::Node(n) => first_token(n),
    }
}

pub(crate) fn last_token_of_element(el: &GreenElement) -> Option<&GreenToken> {
    match el {
        GreenElement::Token(t) => Some(t),
        GreenElement::Node(n) => last_token(n),
    }
}

pub(crate) fn write_element_verbatim(out: &mut String, el: &GreenElement) {
    match el {
        GreenElement::Token(t) => t.write_full_text(out),
        GreenElement::Node(n) => n.write_full_text(out),
    }
}

/// Returns the byte offset of the first non-empty token's raw text inside `node`, given `node`'s
/// start byte offset in the source file (zero heap allocations).
pub(crate) fn trimmed_start_offset(node: &GreenNode, byte_start: usize) -> Option<usize> {
    let mut off = byte_start;
    for el in &node.children {
        match el {
            GreenElement::Token(t) if !t.text.is_empty() => return Some(off + t.leading_len),
            GreenElement::Token(t) => off += t.text_len,
            GreenElement::Node(n) => {
                if let Some(found) = trimmed_start_offset(n, off) {
                    return Some(found);
                }
                off += n.text_len;
            }
        }
    }
    None
}

/// Returns the exclusive byte offset of the last non-empty token's raw text inside `node`, given
/// `node`'s start byte offset in the source file (zero heap allocations).
pub(crate) fn trimmed_end_offset(node: &GreenNode, byte_start: usize) -> Option<usize> {
    let mut end = byte_start + node.text_len;
    for el in node.children.iter().rev() {
        let len = el.text_len();
        let child_start = end - len;
        match el {
            GreenElement::Token(t) if !t.text.is_empty() => {
                return Some(child_start + t.leading_len + t.text.len());
            }
            GreenElement::Token(_) => {}
            GreenElement::Node(n) => {
                if let Some(found) = trimmed_end_offset(n, child_start) {
                    return Some(found);
                }
            }
        }
        end = child_start;
    }
    None
}

/// Returns `(trimmed_start, trimmed_end)` for `node` without allocating a `RedNode` or `Vec`.
pub(crate) fn node_trimmed_range(node: &GreenNode, byte_start: usize) -> (usize, usize) {
    let s = trimmed_start_offset(node, byte_start).unwrap_or(byte_start);
    let e = trimmed_end_offset(node, byte_start).unwrap_or(byte_start + node.text_len);
    (s, e.max(s))
}
