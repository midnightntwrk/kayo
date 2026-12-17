#![forbid(unsafe_code)]
//! Source byte spans and structured diagnostics for `kayo-lang`.

use serde::Serialize;
use thiserror::Error;

/// Byte-range + 1-based line/column location in a `.kayo` source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize)]
pub struct Span {
    /// Start byte offset (inclusive).
    pub start: usize,
    /// End byte offset (exclusive).
    pub end: usize,
    /// One-based start line number.
    pub line: u32,
    /// One-based start column number.
    pub col: u32,
}

impl Span {
    /// Construct a new source span.
    #[must_use]
    pub const fn new(start: usize, end: usize, line: u32, col: u32) -> Self {
        Self {
            start,
            end,
            line,
            col,
        }
    }

    /// Merge two spans covering from `self.start` through `other.end`.
    #[must_use]
    pub const fn merge(self, other: Self) -> Self {
        Self {
            start: self.start,
            end: other.end,
            line: self.line,
            col: self.col,
        }
    }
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
    },
    /// Static semantic refusal (carries the exact canonical Stage-0 refusal code).
    #[error("[{code}] at {line}:{col}: {message}")]
    Refusal {
        /// Canonical Stage-0 refusal code (e.g. `"readonly-tape-mutation"`).
        code: &'static str,
        /// One-based source line (0 if synthetic).
        line: u32,
        /// One-based source column (0 if synthetic).
        col: u32,
        /// Human-readable explanation.
        message: String,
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
        }
    }

    /// Return the canonical Stage-0 refusal code if this error is a [`LangError::Refusal`].
    #[must_use]
    pub const fn refusal_code(&self) -> Option<&'static str> {
        match self {
            Self::Refusal { code, .. } => Some(code),
            _ => None,
        }
    }
}
