#![forbid(unsafe_code)]
//! Unified lossless Green/Red Concrete Syntax Tree (`SyntaxTree`) IR shared by both `kayo-lang`'s
//! resilient parser and `grammar_lr.rs` user-defined grammars.
//!
//! # Trivia Ownership (Roslyn / Biome Rule)
//! Every byte of source input is owned by exactly one [`GreenToken`] via its `leading` trivia,
//! raw token `text`, and `trailing` trivia:
//! - **Trailing trivia** of token `T`: all trivia after `T` up to and including the first `'\n'`
//!   (same-line whitespace, same-line `//` or `/* ... */` comments, and the `'\n'` itself).
//! - **Leading trivia** of token `T + 1`: all trivia after that first `'\n'` up to `T + 1`
//!   (blank lines, own-line comments, indentation spaces).
//! - **EOF trivia**: any trailing comments/newlines after the final real token attach as `leading`
//!   trivia of the synthetic `Eof` token.
//!
//! This guarantees:
//! 1. `root.full_text() == src` byte-for-byte (even on files with syntax errors).
//! 2. Trailing comments stay structurally attached to their owning token and cannot teleport.
//! 3. All trivia queries on a token are `O(1)` local slices with zero whole-file linear scans.

use std::fmt::Write as _;
use std::sync::Arc;

use crate::lang::span::Span;
use crate::lang::trivia::{TriviaKind, TriviaTable};

/// Generic syntax node/token discriminator shared across `kayo-lang` and `grammar_lr.rs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxKind(pub u16);

/// A single trivia piece attached as leading or trailing trivia on a [`GreenToken`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TriviaItem {
    /// Classification (`Whitespace`, `Newline`, `LineComment`, `BlockComment`).
    pub kind: TriviaKind,
    /// Exact raw source slice.
    pub text: Box<str>,
}

impl TriviaItem {
    /// Returns `true` when this trivia piece is a line or block comment.
    #[must_use]
    pub const fn is_comment(&self) -> bool {
        matches!(self.kind, TriviaKind::LineComment | TriviaKind::BlockComment)
    }

    /// Returns `true` when this trivia piece is a line feed (`\n`).
    #[must_use]
    pub const fn is_newline(&self) -> bool {
        matches!(self.kind, TriviaKind::Newline)
    }
}

/// Immutable, position-independent leaf token carrying its exact raw text and attached trivia.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GreenToken {
    /// Token kind tag.
    pub kind: SyntaxKind,
    /// Leading trivia (own-line comments, blank lines, indentation).
    pub leading: Vec<TriviaItem>,
    /// Exact raw source text of the token (empty string for synthetic `Eof`).
    pub text: Box<str>,
    /// Trailing trivia (same-line whitespace, same-line comments, terminating newline).
    pub trailing: Vec<TriviaItem>,
    /// Exact total UTF-8 byte length (`leading + text + trailing`).
    pub text_len: usize,
    /// Leading trivia UTF-8 byte length (offset from token full start to raw text start).
    pub leading_len: usize,
}

impl GreenToken {
    /// Creates a new [`GreenToken`] computing exact byte lengths.
    #[must_use]
    pub fn new(
        kind: SyntaxKind,
        leading: Vec<TriviaItem>,
        text: impl Into<Box<str>>,
        trailing: Vec<TriviaItem>,
    ) -> Self {
        let text = text.into();
        let leading_len: usize = leading.iter().map(|t| t.text.len()).sum();
        let trailing_len: usize = trailing.iter().map(|t| t.text.len()).sum();
        let text_len = leading_len + text.len() + trailing_len;
        Self {
            kind,
            leading,
            text,
            trailing,
            text_len,
            leading_len,
        }
    }

    /// Appends exact lossless source text (`leading + text + trailing`) to `out`.
    pub fn write_full_text(&self, out: &mut String) {
        for t in &self.leading {
            out.push_str(&t.text);
        }
        out.push_str(&self.text);
        for t in &self.trailing {
            out.push_str(&t.text);
        }
    }

    /// Returns `true` if leading trivia contains at least one blank line (two or more newlines
    /// without an intervening comment, or a blank line before a leading comment).
    #[must_use]
    pub fn has_leading_blank_line(&self) -> bool {
        let mut newlines = 0usize;
        for t in &self.leading {
            if t.is_newline() {
                newlines += 1;
                if newlines >= 1 {
                    // Since the previous token's trailing trivia already consumed the terminating
                    // newline of the previous line, any newline in leading trivia is a blank line!
                    return true;
                }
            } else if t.is_comment() {
                return false;
            }
        }
        false
    }

    /// Returns `true` if leading trivia contains any newline.
    #[must_use]
    pub fn has_leading_newline(&self) -> bool {
        self.leading.iter().any(TriviaItem::is_newline)
    }

    /// Returns `true` if trailing trivia contains any newline.
    #[must_use]
    pub fn has_trailing_newline(&self) -> bool {
        self.trailing.iter().any(TriviaItem::is_newline)
    }

    /// Returns `true` if either leading or trailing trivia contains a comment.
    #[must_use]
    pub fn has_comments(&self) -> bool {
        self.leading.iter().any(TriviaItem::is_comment)
            || self.trailing.iter().any(TriviaItem::is_comment)
    }

    /// Returns `true` if either leading or trailing trivia contains a `//` line comment.
    #[must_use]
    pub fn has_line_comment(&self) -> bool {
        self.leading
            .iter()
            .chain(self.trailing.iter())
            .any(|t| t.kind == TriviaKind::LineComment)
    }

    /// Iterates over leading comment items in source order.
    pub fn leading_comments(&self) -> impl Iterator<Item = &TriviaItem> {
        self.leading.iter().filter(|t| t.is_comment())
    }

    /// Iterates over trailing comment items in source order.
    pub fn trailing_comments(&self) -> impl Iterator<Item = &TriviaItem> {
        self.trailing.iter().filter(|t| t.is_comment())
    }
}

/// Element inside a [`GreenNode`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum GreenElement {
    /// Interior syntax node.
    Node(Arc<GreenNode>),
    /// Leaf syntax token (with attached trivia).
    Token(Arc<GreenToken>),
}

impl GreenElement {
    /// Total UTF-8 byte length including trivia.
    #[must_use]
    pub fn text_len(&self) -> usize {
        match self {
            Self::Node(n) => n.text_len,
            Self::Token(t) => t.text_len,
        }
    }

    /// Syntax kind tag.
    #[must_use]
    pub fn kind(&self) -> SyntaxKind {
        match self {
            Self::Node(n) => n.kind,
            Self::Token(t) => t.kind,
        }
    }
}

/// Immutable, position-independent interior syntax node.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GreenNode {
    /// Interior node kind.
    pub kind: SyntaxKind,
    /// Exact total UTF-8 byte length of all descendants including trivia.
    pub text_len: usize,
    /// Direct children in source order.
    pub children: Vec<GreenElement>,
}

impl GreenNode {
    /// Constructs a [`GreenNode`] from its children.
    #[must_use]
    pub fn new(kind: SyntaxKind, children: Vec<GreenElement>) -> Self {
        let text_len = children.iter().map(GreenElement::text_len).sum();
        Self {
            kind,
            text_len,
            children,
        }
    }

    /// Reconstructs exact lossless source text for this subtree.
    #[must_use]
    pub fn full_text(&self) -> String {
        let mut out = String::with_capacity(self.text_len);
        self.write_full_text(&mut out);
        out
    }

    /// Appends exact lossless source text for this subtree to `out`.
    pub fn write_full_text(&self, out: &mut String) {
        for child in &self.children {
            match child {
                GreenElement::Node(n) => n.write_full_text(out),
                GreenElement::Token(t) => t.write_full_text(out),
            }
        }
    }

    /// Returns `true` if any descendant node or token has `kind == error_kind`.
    #[must_use]
    pub fn contains_kind(&self, target: SyntaxKind) -> bool {
        if self.kind == target {
            return true;
        }
        self.children.iter().any(|el| match el {
            GreenElement::Node(n) => n.contains_kind(target),
            GreenElement::Token(t) => t.kind == target,
        })
    }

    /// Collects all non-empty non-trivia token raw texts in pre-order (used by the formatter
    /// token-spelling fidelity oracle).
    #[must_use]
    pub fn non_trivia_token_texts(&self) -> Vec<&str> {
        let mut out = Vec::new();
        self.collect_non_trivia_texts(&mut out);
        out
    }

    fn collect_non_trivia_texts<'a>(&'a self, out: &mut Vec<&'a str>) {
        for child in &self.children {
            match child {
                GreenElement::Node(n) => n.collect_non_trivia_texts(out),
                GreenElement::Token(t) => {
                    if !t.text.is_empty() {
                        out.push(&t.text);
                    }
                }
            }
        }
    }

    /// Collects the exact ordered sequence of comments together with their owning token index and
    /// `Leading`/`Trailing` slot (used by the formatter comment-attachment fidelity oracle).
    #[must_use]
    pub fn comment_attachments(&self) -> Vec<CommentAttachment> {
        let mut out = Vec::new();
        let mut tok_idx = 0usize;
        self.collect_comment_attachments(&mut out, &mut tok_idx);
        out
    }

    fn collect_comment_attachments(&self, out: &mut Vec<CommentAttachment>, tok_idx: &mut usize) {
        for child in &self.children {
            match child {
                GreenElement::Node(n) => n.collect_comment_attachments(out, tok_idx),
                GreenElement::Token(t) => {
                    let cur = *tok_idx;
                    for c in t.leading_comments() {
                        out.push(CommentAttachment {
                            token_index: cur,
                            slot: CommentSlot::Leading,
                            text: c.text.to_string(),
                        });
                    }
                    for c in t.trailing_comments() {
                        out.push(CommentAttachment {
                            token_index: cur,
                            slot: CommentSlot::Trailing,
                            text: c.text.to_string(),
                        });
                    }
                    if !t.text.is_empty() {
                        *tok_idx += 1;
                    }
                }
            }
        }
    }

    /// Returns all comment texts in source order (flat projection).
    #[must_use]
    pub fn comment_texts(&self) -> Vec<&str> {
        let mut out = Vec::new();
        self.collect_comment_texts(&mut out);
        out
    }

    fn collect_comment_texts<'a>(&'a self, out: &mut Vec<&'a str>) {
        for child in &self.children {
            match child {
                GreenElement::Node(n) => n.collect_comment_texts(out),
                GreenElement::Token(t) => {
                    for c in t.leading_comments() {
                        out.push(&c.text);
                    }
                    for c in t.trailing_comments() {
                        out.push(&c.text);
                    }
                }
            }
        }
    }

    /// Collects all [`GreenToken`]s in pre-order.
    #[must_use]
    pub fn tokens(&self) -> Vec<Arc<GreenToken>> {
        let mut out = Vec::new();
        self.collect_tokens(&mut out);
        out
    }

    fn collect_tokens(&self, out: &mut Vec<Arc<GreenToken>>) {
        for child in &self.children {
            match child {
                GreenElement::Node(n) => n.collect_tokens(out),
                GreenElement::Token(t) => out.push(Arc::clone(t)),
            }
        }
    }

    /// Formats a readable debug dump of the CST structure for diagnostics and golden tests.
    #[must_use]
    pub fn debug_tree(&self, kind_name: impl Fn(SyntaxKind) -> String) -> String {
        let mut out = String::new();
        self.write_debug(&mut out, 0, &kind_name);
        out
    }

    fn write_debug(&self, out: &mut String, depth: usize, kind_name: &impl Fn(SyntaxKind) -> String) {
        for _ in 0..depth {
            out.push_str("  ");
        }
        let _ = writeln!(out, "{}@{}", kind_name(self.kind), self.text_len);
        for child in &self.children {
            match child {
                GreenElement::Node(n) => n.write_debug(out, depth + 1, kind_name),
                GreenElement::Token(t) => {
                    for _ in 0..=depth {
                        out.push_str("  ");
                    }
                    let _ = writeln!(
                        out,
                        "{} {:?} (lead={}, trail={})",
                        kind_name(t.kind),
                        t.text,
                        t.leading.len(),
                        t.trailing.len()
                    );
                }
            }
        }
    }
}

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

/// Red-tree facade over a [`GreenNode`] providing exact byte offsets and parent pointers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedNode {
    /// Underlying green node.
    pub green: Arc<GreenNode>,
    /// Start byte offset (inclusive of leading trivia).
    pub offset: usize,
    /// Parent red node (`None` for the root).
    pub parent: Option<Arc<RedNode>>,
    /// Index of this child inside `parent`.
    pub index_in_parent: usize,
}

/// Red-tree facade over a [`GreenToken`] providing exact byte offsets and parent pointer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedToken {
    /// Underlying green token.
    pub green: Arc<GreenToken>,
    /// Start byte offset (inclusive of leading trivia).
    pub offset: usize,
    /// Enclosing parent red node.
    pub parent: Arc<RedNode>,
    /// Index of this token inside `parent`.
    pub index_in_parent: usize,
}

/// Child element of a [`RedNode`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RedElement {
    /// Interior red node.
    Node(Arc<RedNode>),
    /// Leaf red token.
    Token(RedToken),
}

impl RedToken {
    /// Syntax kind tag.
    #[must_use]
    pub fn kind(&self) -> SyntaxKind {
        self.green.kind
    }

    /// Raw non-trivia token text.
    #[must_use]
    pub fn text(&self) -> &str {
        &self.green.text
    }

    /// Byte range including leading and trailing trivia.
    #[must_use]
    pub fn full_range(&self) -> (usize, usize) {
        (self.offset, self.offset + self.green.text_len)
    }

    /// Byte range of strictly the raw token text (excluding leading/trailing trivia).
    #[must_use]
    pub fn trimmed_range(&self) -> (usize, usize) {
        let start = self.offset + self.green.leading_len;
        (start, start + self.green.text.len())
    }
}

impl RedNode {
    /// Creates a root [`RedNode`] at byte offset `0`.
    #[must_use]
    pub fn new_root(green: Arc<GreenNode>) -> Arc<Self> {
        Arc::new(Self {
            green,
            offset: 0,
            parent: None,
            index_in_parent: 0,
        })
    }

    /// Syntax kind tag.
    #[must_use]
    pub fn kind(&self) -> SyntaxKind {
        self.green.kind
    }

    /// Full byte range including leading and trailing trivia.
    #[must_use]
    pub fn full_range(&self) -> (usize, usize) {
        (self.offset, self.offset + self.green.text_len)
    }

    /// Trimmed byte range from first non-empty token start to last non-empty token end.
    #[must_use]
    pub fn trimmed_range(self: &Arc<Self>) -> (usize, usize) {
        let mut first: Option<usize> = None;
        let mut last: Option<usize> = None;
        for tok in self.tokens() {
            if !tok.text().is_empty() {
                let (s, e) = tok.trimmed_range();
                if first.is_none() {
                    first = Some(s);
                }
                last = Some(e);
            }
        }
        match (first, last) {
            (Some(s), Some(e)) => (s, e),
            _ => (self.offset, self.offset),
        }
    }

    /// Direct children with exact byte offsets and parent pointers.
    #[must_use]
    pub fn children(self: &Arc<Self>) -> Vec<RedElement> {
        let mut out = Vec::with_capacity(self.green.children.len());
        let mut cursor = self.offset;
        for (idx, child) in self.green.children.iter().enumerate() {
            match child {
                GreenElement::Node(n) => {
                    let len = n.text_len;
                    out.push(RedElement::Node(Arc::new(Self {
                        green: Arc::clone(n),
                        offset: cursor,
                        parent: Some(Arc::clone(self)),
                        index_in_parent: idx,
                    })));
                    cursor += len;
                }
                GreenElement::Token(t) => {
                    let len = t.text_len;
                    out.push(RedElement::Token(RedToken {
                        green: Arc::clone(t),
                        offset: cursor,
                        parent: Arc::clone(self),
                        index_in_parent: idx,
                    }));
                    cursor += len;
                }
            }
        }
        out
    }

    /// Direct child interior nodes.
    #[must_use]
    pub fn child_nodes(self: &Arc<Self>) -> Vec<Arc<Self>> {
        self.children()
            .into_iter()
            .filter_map(|el| match el {
                RedElement::Node(n) => Some(n),
                RedElement::Token(_) => None,
            })
            .collect()
    }

    /// All leaf [`RedToken`]s in pre-order.
    #[must_use]
    pub fn tokens(self: &Arc<Self>) -> Vec<RedToken> {
        let mut out = Vec::new();
        self.collect_red_tokens(&mut out);
        out
    }

    fn collect_red_tokens(self: &Arc<Self>, out: &mut Vec<RedToken>) {
        for child in self.children() {
            match child {
                RedElement::Node(n) => n.collect_red_tokens(out),
                RedElement::Token(t) => out.push(t),
            }
        }
    }

    /// Finds the leaf [`RedToken`] covering `byte_offset` (preferring non-trivia token ranges,
    /// falling back to full trivia ranges). Used by `kayo lsp` for hover / go-to-definition.
    #[must_use]
    pub fn token_at_offset(self: &Arc<Self>, byte_offset: usize) -> Option<RedToken> {
        let (start, end) = self.full_range();
        if byte_offset < start || byte_offset > end {
            return None;
        }
        let mut fallback = None;
        for child in self.children() {
            match child {
                RedElement::Node(n) => {
                    let (ns, ne) = n.full_range();
                    if byte_offset >= ns
                        && byte_offset <= ne
                        && let Some(tok) = n.token_at_offset(byte_offset)
                    {
                        let (ts, te) = tok.trimmed_range();
                        if byte_offset >= ts && byte_offset <= te && !tok.text().is_empty() {
                            return Some(tok);
                        }
                        if fallback.is_none() {
                            fallback = Some(tok);
                        }
                    }
                }
                RedElement::Token(t) => {
                    let (ts, te) = t.trimmed_range();
                    if byte_offset >= ts && byte_offset <= te && !t.text().is_empty() {
                        return Some(t);
                    }
                    let (fs, fe) = t.full_range();
                    if byte_offset >= fs && byte_offset <= fe && fallback.is_none() {
                        fallback = Some(t);
                    }
                }
            }
        }
        fallback
    }

    /// Exact lossless source text for this subtree.
    #[must_use]
    pub fn full_text(&self) -> String {
        self.green.full_text()
    }
}

/// Raw token descriptor fed into [`attach_trivia_roslyn`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RawTokenSpan {
    /// Syntax kind tag for this token.
    pub kind: SyntaxKind,
    /// Start byte offset in `src`.
    pub start: usize,
    /// End byte offset in `src`.
    pub end: usize,
}

/// Attaches a flat [`TriviaTable`] to raw token spans using the exact Roslyn / Biome ownership
/// rule, returning `tokens.len()` [`GreenToken`]s (plus a synthetic `eof_kind` token at the end
/// if `eof_kind` is `Some(...)`).
///
/// Precondition: `raw_tokens` and `trivia.pieces` are sorted in ascending byte order and partition
/// `0..src.len()` cleanly.
#[must_use]
pub fn attach_trivia_roslyn(
    src: &str,
    raw_tokens: &[RawTokenSpan],
    trivia: &TriviaTable,
    eof_kind: Option<SyntaxKind>,
) -> Vec<Arc<GreenToken>> {
    let mut out = Vec::with_capacity(raw_tokens.len() + usize::from(eof_kind.is_some()));
    let pieces = &trivia.pieces;
    let mut ti = 0usize;

    let mut next_leading: Vec<TriviaItem> = Vec::new();
    let mut cur_byte = 0usize;

    // Collect trivia preceding the very first token.
    let first_start = raw_tokens.first().map_or(src.len(), |t| t.start);
    while ti < pieces.len() && pieces[ti].span.start < first_start {
        next_leading.push(TriviaItem {
            kind: pieces[ti].kind,
            text: pieces[ti].text.clone().into_boxed_str(),
        });
        cur_byte = pieces[ti].span.end;
        ti += 1;
    }

    for (idx, tok) in raw_tokens.iter().enumerate() {
        let leading = std::mem::take(&mut next_leading);
        let tok_text = src.get(tok.start..tok.end).unwrap_or("");
        cur_byte = cur_byte.max(tok.end);

        let next_start = raw_tokens.get(idx + 1).map_or(src.len(), |t| t.start);
        let mut trailing = Vec::new();
        let mut saw_newline = false;

        while ti < pieces.len() && pieces[ti].span.start < next_start {
            let p = &pieces[ti];
            let item = TriviaItem {
                kind: p.kind,
                text: p.text.clone().into_boxed_str(),
            };
            cur_byte = cur_byte.max(p.span.end);
            ti += 1;
            if saw_newline {
                next_leading.push(item);
            } else {
                let is_nl = item.is_newline();
                trailing.push(item);
                if is_nl {
                    saw_newline = true;
                }
            }
        }

        // If this is the last real token and there is no EOF token, keep remaining trivia on it.
        if idx + 1 == raw_tokens.len() && eof_kind.is_none() {
            trailing.append(&mut next_leading);
        }

        out.push(Arc::new(GreenToken::new(
            tok.kind, leading, tok_text, trailing,
        )));
    }

    if let Some(ek) = eof_kind {
        while ti < pieces.len() {
            let p = &pieces[ti];
            next_leading.push(TriviaItem {
                kind: p.kind,
                text: p.text.clone().into_boxed_str(),
            });
            cur_byte = cur_byte.max(p.span.end);
            ti += 1;
        }
        let _ = cur_byte;
        out.push(Arc::new(GreenToken::new(ek, next_leading, "", Vec::new())));
    }

    out
}

/// Event-driven stack builder for constructing a [`GreenNode`] tree (supports matklad-style
/// `checkpoint` + `start_node_at` for left-recursive / Pratt expressions!).
#[derive(Debug, Default)]
pub struct TreeBuilder {
    parents: Vec<(SyntaxKind, usize)>,
    children: Vec<GreenElement>,
}

/// Saved child offset for wrapping already-emitted children into a new parent node.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Checkpoint(usize);

impl TreeBuilder {
    /// Creates an empty builder.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            parents: Vec::new(),
            children: Vec::new(),
        }
    }

    /// Records the current child position so a future [`Self::start_node_at`] can wrap the
    /// subsequent children (e.g., Pratt binary/pipe/postfix expressions).
    #[must_use]
    pub const fn checkpoint(&self) -> Checkpoint {
        Checkpoint(self.children.len())
    }

    /// Starts a new interior node at the current position.
    pub fn start_node(&mut self, kind: SyntaxKind) {
        let first_child = self.children.len();
        self.parents.push((kind, first_child));
    }

    /// Retroactively starts a new interior node wrapping everything emitted since `checkpoint`.
    pub fn start_node_at(&mut self, checkpoint: Checkpoint, kind: SyntaxKind) {
        self.parents.push((kind, checkpoint.0));
    }

    /// Pushes a pre-built leaf [`GreenToken`] into the current node.
    pub fn token(&mut self, token: Arc<GreenToken>) {
        self.children.push(GreenElement::Token(token));
    }

    /// Pushes an already-constructed [`GreenNode`] subtree into the current node.
    pub fn node(&mut self, node: Arc<GreenNode>) {
        self.children.push(GreenElement::Node(node));
    }

    /// Finishes the most recently opened node.
    pub fn finish_node(&mut self) {
        let Some((kind, first_child)) = self.parents.pop() else {
            return;
        };
        let node_children: Vec<GreenElement> = self.children.drain(first_child..).collect();
        let node = Arc::new(GreenNode::new(kind, node_children));
        self.children.push(GreenElement::Node(node));
    }

    /// Finishes and returns the root [`GreenNode`].
    #[must_use]
    pub fn finish(mut self, fallback_root: SyntaxKind) -> Arc<GreenNode> {
        while !self.parents.is_empty() {
            self.finish_node();
        }
        if self.children.len() == 1
            && let Some(GreenElement::Node(root)) = self.children.pop()
        {
            return root;
        }
        Arc::new(GreenNode::new(fallback_root, self.children))
    }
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
    pub lead_len: u16,
    /// Number of trailing trivia items (immediately follows leading trivia in `trivia` or at `trail_start`).
    pub trail_len: u16,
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
/// Allocates only 4 contiguous vectors for an entire file regardless of size, supports `O(1)`
/// subtree flag/boundary queries and `O(log N)` token lookup by byte offset, and implements
/// [`CstView`] for read-only consumers (formatter, linter, LSP, and `[[pattern]]` matchers).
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
        }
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
        &self.trivia[s..s + usize::from(t.lead_len)]
    }

    /// Returns the trailing trivia slice of `id`.
    #[must_use]
    pub fn token_trailing(&self, id: TokenId) -> &[ArenaTrivia] {
        let t = &self.tokens[id.0 as usize];
        let s = t.trail_start as usize;
        &self.trivia[s..s + usize::from(t.trail_len)]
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

    /// Appends the exact lossless source text of `id` (or token sequence) into `out`.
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

        let id = NodeId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(ArenaNode {
            kind,
            flags,
            child_start,
            child_len,
            full_start,
            full_len: full_end.saturating_sub(full_start),
            first_tok,
            last_tok,
        });
        id
    }

    /// Finds the leaf [`TokenId`] covering `byte_offset` in `O(log N)` using binary search over
    /// `self.tokens` (no `RedNode` allocation).
    #[must_use]
    pub fn token_at_offset(&self, byte_offset: usize) -> Option<TokenId> {
        if self.tokens.is_empty() {
            return None;
        }
        let target = u32::try_from(byte_offset).unwrap_or(u32::MAX);
        // Binary search for the rightmost token whose `full_start <= target`.
        let idx = self
            .tokens
            .partition_point(|t| t.full_start <= target)
            .saturating_sub(1);
        let t = self.tokens[idx];
        if target >= t.full_start && target < t.full_start + t.full_len {
            return Some(TokenId(u32::try_from(idx).unwrap_or(u32::MAX)));
        }
        // Handle exact EOF offset or zero-width tokens at boundary.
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

    /// Materializes a [`GreenNode`] subtree on demand (for legacy callers/tests that expect
    /// `Arc<GreenNode>` / `RedNode`).
    #[must_use]
    pub fn to_green_node(&self, id: NodeId) -> Arc<GreenNode> {
        let n = self.nodes[id.0 as usize];
        let s = n.child_start as usize;
        let e = s + n.child_len as usize;
        let mut children = Vec::with_capacity(e - s);
        for idx in s..e {
            let ch = self.children[idx];
            if let Some(tid) = ch.as_token() {
                let t = self.tokens[tid.0 as usize];
                let leading: Vec<TriviaItem> = self
                    .token_leading(tid)
                    .iter()
                    .map(|tr| TriviaItem {
                        kind: tr.kind,
                        text: tr.text(&self.src).into(),
                    })
                    .collect();
                let trailing: Vec<TriviaItem> = self
                    .token_trailing(tid)
                    .iter()
                    .map(|tr| TriviaItem {
                        kind: tr.kind,
                        text: tr.text(&self.src).into(),
                    })
                    .collect();
                children.push(GreenElement::Token(Arc::new(GreenToken::new(
                    t.kind,
                    leading,
                    self.token_text(tid),
                    trailing,
                ))));
            } else if let Some(cid) = ch.as_node() {
                children.push(GreenElement::Node(self.to_green_node(cid)));
            }
        }
        Arc::new(GreenNode::new(n.kind, children))
    }
}

/// Read-only Concrete Syntax Tree traversal trait shared by formatters, linters, LSP, and
/// structural `[[pattern]]` / depth-2 coverage matchers (`FMT-20`).
pub trait CstView {
    /// Opaque interior node handle.
    type Node: Copy + Eq;
    /// Opaque leaf token handle.
    type Token: Copy + Eq;

    /// Returns the root node handle.
    fn root_node(&self) -> Self::Node;
    /// Returns the full lossless source text.
    fn source_text(&self) -> &str;
    /// Returns the [`SyntaxKind`] of `node`.
    fn node_kind(&self, node: Self::Node) -> SyntaxKind;
    /// Returns `(start, end)` byte range of `node` excluding outer trivia.
    fn node_trimmed_range(&self, node: Self::Node) -> (usize, usize);
    /// Returns `(start, end)` byte range of `node` including outer trivia.
    fn node_full_range(&self, node: Self::Node) -> (usize, usize);
    /// Returns the [`SyntaxKind`] of `token`.
    fn token_kind(&self, token: Self::Token) -> SyntaxKind;
    /// Returns the raw non-trivia text of `token`.
    fn token_text(&self, token: Self::Token) -> &str;
    /// Returns `(start, end)` byte range of `token`'s raw non-trivia text.
    fn token_trimmed_range(&self, token: Self::Token) -> (usize, usize);
    /// Visits direct children of `node` in source order (`Ok(node)` or `Err(token)`).
    fn for_each_child(&self, node: Self::Node, f: impl FnMut(Result<Self::Node, Self::Token>));
}

impl CstView for SyntaxArena {
    type Node = NodeId;
    type Token = TokenId;

    fn root_node(&self) -> Self::Node {
        self.root
    }

    fn source_text(&self) -> &str {
        &self.src
    }

    fn node_kind(&self, node: Self::Node) -> SyntaxKind {
        self.nodes[node.0 as usize].kind
    }

    fn node_trimmed_range(&self, node: Self::Node) -> (usize, usize) {
        self.node_trimmed_range(node)
    }

    fn node_full_range(&self, node: Self::Node) -> (usize, usize) {
        self.node_full_range(node)
    }

    fn token_kind(&self, token: Self::Token) -> SyntaxKind {
        self.tokens[token.0 as usize].kind
    }

    fn token_text(&self, token: Self::Token) -> &str {
        self.token_text(token)
    }

    fn token_trimmed_range(&self, token: Self::Token) -> (usize, usize) {
        self.token_trimmed_range(token)
    }

    fn for_each_child(&self, node: Self::Node, mut f: impl FnMut(Result<Self::Node, Self::Token>)) {
        for &ch in self.node_children(node) {
            if let Some(nid) = ch.as_node() {
                f(Ok(nid));
            } else if let Some(tid) = ch.as_token() {
                f(Err(tid));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf16_and_scalar_coordinates_handle_multibyte_chars() {
        let src = "let s = \"é😀\"; x";
        let x_off = src.rfind('x').expect("x");
        // Scalar col: 1-based; UTF-16 col: 0-based (😀 is 2 UTF-16 code units).
        let (line, col_scalar) = offset_to_line_col(src, x_off);
        let (line0, col0_utf16) = offset_to_utf16_line_col(src, x_off);
        assert_eq!(line, 1);
        assert_eq!(line0, 0);
        assert_eq!(col0_utf16, col_scalar); // 1-based scalar == 0-based utf16 because 1 emoji adds +1 unit
        assert_eq!(utf16_pos_to_line_col(src, line0, col0_utf16), (line, col_scalar));
    }

    #[test]
    fn roslyn_trivia_ownership_keeps_trailing_comments_pinned_and_lossless() {
        let src = "// header\nlet x = 1; // keep on x\n\n// before y\nlet y = 2;\n// eof\n";
        // Verify attach_trivia_roslyn reproduces `src` byte-for-byte and pins `// keep on x`
        // to `;` (trailing) while `// before y` is leading on `let` (line 5).
        let lexed = crate::lang::token::lex_with_trivia(src).expect("lex");
        let raw: Vec<RawTokenSpan> = lexed
            .tokens
            .iter()
            .filter(|t| !matches!(t.kind, crate::lang::token::TokenKind::Eof))
            .map(|t| RawTokenSpan {
                kind: SyntaxKind(1),
                start: t.span.start,
                end: t.span.end,
            })
            .collect();
        let green_tokens = attach_trivia_roslyn(src, &raw, &lexed.trivia, Some(SyntaxKind(0)));
        let mut b = TreeBuilder::new();
        b.start_node(SyntaxKind(100));
        for gt in &green_tokens {
            b.token(Arc::clone(gt));
        }
        b.finish_node();
        let root = b.finish(SyntaxKind(100));
        assert_eq!(root.full_text(), src);

        // Token 4 is `;` on `let x = 1;`
        assert_eq!(&*green_tokens[4].text, ";");
        let trail: Vec<&str> = green_tokens[4]
            .trailing_comments()
            .map(|c| &*c.text)
            .collect();
        assert_eq!(trail, vec!["// keep on x"]);

        // Token 5 is `let` on `let y = 2;`
        assert_eq!(&*green_tokens[5].text, "let");
        let lead: Vec<&str> = green_tokens[5]
            .leading_comments()
            .map(|c| &*c.text)
            .collect();
        assert_eq!(lead, vec!["// before y"]);

        // EOF token owns `// eof`
        let eof = green_tokens.last().expect("eof");
        let eof_comments: Vec<&str> = eof.leading_comments().map(|c| &*c.text).collect();
        assert_eq!(eof_comments, vec!["// eof"]);
    }
}
