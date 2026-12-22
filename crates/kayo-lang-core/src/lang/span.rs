#![forbid(unsafe_code)]
//! Source byte spans and structured diagnostics for `kayo-lang`.

use crate::lang::diagnostics::{StructuredDiagnostic, render_lang_error};
use serde::Serialize;
use thiserror::Error;

/// Byte-range + 1-based line/column location in a `.kayo` source file.
///
/// Carries an internal `node_id` used for stable AST node identity across cloning and
/// elaboration; equality and serialization compare only `(start, end, line, col)`.
#[derive(Debug, Clone, Copy, Default, Serialize)]
pub struct Span {
    /// Start byte offset (inclusive).
    pub start: usize,
    /// End byte offset (exclusive).
    pub end: usize,
    /// One-based start line number.
    pub line: u32,
    /// One-based start column number.
    pub col: u32,
    /// Internal stable AST node identifier (ignored by equality and serialization).
    #[serde(skip)]
    pub(crate) node_id: u32,
}

impl PartialEq for Span {
    fn eq(&self, other: &Self) -> bool {
        self.start == other.start
            && self.end == other.end
            && self.line == other.line
            && self.col == other.col
    }
}

impl Eq for Span {}

impl Span {
    /// Construct a new source span.
    #[must_use]
    pub const fn new(start: usize, end: usize, line: u32, col: u32) -> Self {
        Self {
            start,
            end,
            line,
            col,
            node_id: 0,
        }
    }

    /// Return the internal stable AST node identifier attached to this span.
    #[must_use]
    pub const fn node_id(self) -> u32 {
        self.node_id
    }

    /// Stamp a stable AST node identifier onto this span.
    pub(crate) const fn set_node_id(&mut self, id: u32) {
        self.node_id = id;
    }

    /// Merge two spans covering from `self.start` through `other.end`.
    #[must_use]
    pub const fn merge(self, other: Self) -> Self {
        Self {
            start: self.start,
            end: other.end,
            line: self.line,
            col: self.col,
            node_id: 0,
        }
    }

    /// Return `true` when this span points to a real source location (non-zero line or byte span).
    #[must_use]
    pub const fn is_real(self) -> bool {
        self.line > 0 || self.end > self.start
    }
}

/// Secondary source annotation attached to a [`LangError`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DiagnosticLabel {
    /// Source span highlighted by this secondary annotation.
    pub span: Span,
    /// Optional file path when this annotation points to a different file.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    /// Concise label text shown at the span.
    pub message: String,
}

/// Rich source context and structured metadata attached to a [`LangError`].
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DiagnosticContext {
    /// Full byte + line/column primary span.
    pub span: Span,
    /// Source file path or logical origin (e.g. `"spec/check.kayo"`).
    pub source_path: Option<String>,
    /// Source file text backing snippet rendering.
    pub source_text: Option<String>,
    /// Secondary related spans (e.g. prior move site, conflicting rule).
    pub labels: Vec<DiagnosticLabel>,
    /// Additional diagnostic notes or solver/exhaustiveness witnesses.
    pub notes: Vec<String>,
    /// Explicit help hint overriding or supplementing catalog guidance.
    pub help: Option<String>,
}

/// Unified diagnostic error for `kayo-lang` parsing, static checking, elaboration, and backends.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum LangError {
    /// Lexical or syntactic parse error.
    #[error("parse error at {span_line}:{span_col}: {message}")]
    Parse {
        /// One-based source line.
        span_line: u32,
        /// One-based source column.
        span_col: u32,
        /// Human-readable error message.
        message: String,
        /// Rich span, source, label, and note context.
        context: Box<DiagnosticContext>,
    },
    /// Static semantic refusal (carries the exact canonical refusal code).
    #[error("[{code}] at {line}:{col}: {message}")]
    Refusal {
        /// Canonical refusal code (e.g. `"readonly-tape-mutation"`).
        code: &'static str,
        /// One-based source line (0 if synthetic).
        line: u32,
        /// One-based source column (0 if synthetic).
        col: u32,
        /// Human-readable explanation.
        message: String,
        /// Rich span, source, label, and note context.
        context: Box<DiagnosticContext>,
    },
    /// I/O or multi-file module resolution failure.
    #[error("io error ({context}): {detail}")]
    Io {
        /// Operation context.
        context: String,
        /// Underlying error detail.
        detail: String,
    },
    /// Backend code emission error.
    #[error("{backend} backend error: {detail}")]
    Backend {
        /// Backend name (`symbolic`, `native`, `lean`, `tooling`).
        backend: &'static str,
        /// Error detail.
        detail: String,
    },
}

impl LangError {
    /// Create a parse error at the given [`Span`].
    #[must_use]
    pub fn parse(span: Span, message: impl Into<String>) -> Self {
        Self::Parse {
            span_line: span.line,
            span_col: span.col,
            message: message.into(),
            context: Box::new(DiagnosticContext {
                span,
                ..DiagnosticContext::default()
            }),
        }
    }

    /// Create a canonical static refusal error at the given [`Span`].
    #[must_use]
    pub fn refusal(code: &'static str, span: Span, message: impl Into<String>) -> Self {
        Self::Refusal {
            code,
            line: span.line,
            col: span.col,
            message: message.into(),
            context: Box::new(DiagnosticContext {
                span,
                ..DiagnosticContext::default()
            }),
        }
    }

    /// Return the canonical refusal code if this error is a [`LangError::Refusal`].
    #[must_use]
    pub const fn refusal_code(&self) -> Option<&'static str> {
        match self {
            Self::Refusal { code, .. } => Some(code),
            _ => None,
        }
    }

    /// Return the primary [`Span`] when present.
    #[must_use]
    pub fn span(&self) -> Option<Span> {
        self.context().map(|c| c.span).filter(|s| s.is_real())
    }

    /// Return the attached source path, if any.
    #[must_use]
    pub fn source_path(&self) -> Option<&str> {
        self.context().and_then(|c| c.source_path.as_deref())
    }

    /// Return the rich [`DiagnosticContext`] for parse or refusal errors.
    #[must_use]
    pub fn context(&self) -> Option<&DiagnosticContext> {
        match self {
            Self::Parse { context, .. } | Self::Refusal { context, .. } => Some(context),
            Self::Io { .. } | Self::Backend { .. } => None,
        }
    }

    fn context_mut(&mut self) -> Option<&mut DiagnosticContext> {
        match self {
            Self::Parse { context, .. } | Self::Refusal { context, .. } => Some(context),
            Self::Io { .. } | Self::Backend { .. } => None,
        }
    }

    /// Rewrites every human-readable text of a parse or refusal error.
    #[must_use]
    pub(crate) fn map_message(mut self, f: impl Fn(&str) -> String) -> Self {
        if let Self::Parse { message, .. } | Self::Refusal { message, .. } = &mut self {
            *message = f(message);
        }
        if let Some(ctx) = self.context_mut() {
            for text in ctx
                .labels
                .iter_mut()
                .map(|l| &mut l.message)
                .chain(&mut ctx.notes)
                .chain(&mut ctx.help)
            {
                *text = f(text);
            }
        }
        self
    }

    /// Attach a source path and source text if none has been attached yet.
    #[must_use]
    pub fn with_source(mut self, path: impl Into<String>, text: impl Into<String>) -> Self {
        if let Some(ctx) = self.context_mut() {
            if ctx.source_path.is_none() {
                ctx.source_path = Some(path.into());
            }
            if ctx.source_text.is_none() {
                ctx.source_text = Some(text.into());
            }
        }
        self
    }

    /// Attach inline source text if none has been attached yet.
    #[must_use]
    pub fn with_source_text(mut self, text: impl Into<String>) -> Self {
        if let Some(ctx) = self.context_mut()
            && ctx.source_text.is_none()
        {
            ctx.source_text = Some(text.into());
        }
        self
    }

    /// Attach a secondary span label to this diagnostic.
    #[must_use]
    pub fn with_label(mut self, span: Span, message: impl Into<String>) -> Self {
        if let Some(ctx) = self.context_mut() {
            ctx.labels.push(DiagnosticLabel {
                span,
                path: None,
                message: message.into(),
            });
        }
        self
    }

    /// Attach a note or counterexample witness line to this diagnostic.
    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        if let Some(ctx) = self.context_mut() {
            ctx.notes.push(note.into());
        }
        self
    }

    /// Attach an explicit help hint to this diagnostic.
    #[must_use]
    pub fn with_help(mut self, help: impl Into<String>) -> Self {
        if let Some(ctx) = self.context_mut() {
            ctx.help = Some(help.into());
        }
        self
    }

    /// Convert this error into a machine-readable [`StructuredDiagnostic`] suitable for `--json`.
    #[must_use]
    pub fn to_diagnostic(&self) -> StructuredDiagnostic {
        StructuredDiagnostic::from_lang_error(self)
    }

    /// Render a plain-text (non-ANSI) source-annotated diagnostic via `annotate-snippets`.
    #[must_use]
    pub fn render_plain(&self) -> String {
        render_lang_error(self, false)
    }

    /// Render an ANSI-styled source-annotated diagnostic via `annotate-snippets`.
    #[must_use]
    pub fn render_styled(&self) -> String {
        render_lang_error(self, true)
    }
}
