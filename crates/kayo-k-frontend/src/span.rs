//! Generic zero-cost source span tracking for frontend AST and parse tree nodes.

use std::fmt::Debug;

use kayo_kore::Span;
use serde::{Deserialize, Serialize};

/// Strategy trait controlling whether parsed nodes retain source byte spans.
pub trait SpanTracker: Copy + Default + Eq + Debug {
    /// Captures a source byte span.
    #[must_use]
    fn capture(span: Span) -> Self;

    /// Merges two tracked spans into a covering span.
    #[must_use]
    fn merge(self, other: Self) -> Self;

    /// Returns the recorded byte span, if tracking is enabled.
    #[must_use]
    fn as_span(self) -> Option<Span>;
}

/// Zero-sized span tracker that elides all span storage and tracking work.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct NoSpan;

impl SpanTracker for NoSpan {
    #[inline]
    fn capture(_span: Span) -> Self {
        Self
    }

    #[inline]
    fn merge(self, _other: Self) -> Self {
        Self
    }

    #[inline]
    fn as_span(self) -> Option<Span> {
        None
    }
}

/// Byte-offset span tracker backed by [`kayo_kore::Span`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TrackSpan(pub Span);

impl TrackSpan {
    /// Creates a tracked span from inclusive start and exclusive end byte offsets.
    #[must_use]
    pub const fn new(start: u32, end: u32) -> Self {
        Self(Span::new(start, end))
    }

    /// Returns the inner byte span.
    #[must_use]
    pub const fn span(self) -> Span {
        self.0
    }
}

impl From<Span> for TrackSpan {
    #[inline]
    fn from(span: Span) -> Self {
        Self(span)
    }
}

impl SpanTracker for TrackSpan {
    #[inline]
    fn capture(span: Span) -> Self {
        Self(span)
    }

    #[inline]
    fn merge(self, other: Self) -> Self {
        Self(Span::new(
            self.0.start.min(other.0.start),
            self.0.end.max(other.0.end),
        ))
    }

    #[inline]
    fn as_span(self) -> Option<Span> {
        Some(self.0)
    }
}

/// Wrapper pairing a value with a generic [`SpanTracker`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Spanned<T, S = NoSpan> {
    /// Wrapped payload value.
    pub value: T,
    /// Tracked span metadata.
    pub span: S,
}

impl<T, S: SpanTracker> Spanned<T, S> {
    /// Wraps `value` with a tracked `span`.
    #[must_use]
    pub const fn new(value: T, span: S) -> Self {
        Self { value, span }
    }

    /// Wraps `value` by capturing a raw byte `span`.
    #[must_use]
    pub fn from_span(value: T, span: Span) -> Self {
        Self {
            value,
            span: S::capture(span),
        }
    }

    /// Transforms the wrapped value while preserving its tracked span.
    #[must_use]
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Spanned<U, S> {
        Spanned {
            value: f(self.value),
            span: self.span,
        }
    }

    /// Borrows the wrapped value alongside a copy of its span.
    #[must_use]
    pub const fn as_ref(&self) -> Spanned<&T, S> {
        Spanned {
            value: &self.value,
            span: self.span,
        }
    }

    /// Unwraps and returns the inner value.
    #[must_use]
    pub fn into_inner(self) -> T {
        self.value
    }
}

#[cfg(test)]
mod tests {
    use std::mem::size_of;

    use kayo_kore::Span;

    use super::{NoSpan, SpanTracker, Spanned, TrackSpan};

    #[test]
    fn no_span_is_zero_sized_and_zero_overhead() {
        assert_eq!(size_of::<NoSpan>(), 0);
        assert_eq!(size_of::<Spanned<u32, NoSpan>>(), size_of::<u32>());
        assert_eq!(NoSpan::capture(Span::new(3, 9)).as_span(), None);
        assert_eq!(NoSpan.merge(NoSpan), NoSpan);
    }

    #[test]
    fn track_span_captures_and_merges_byte_ranges() {
        let left = TrackSpan::capture(Span::new(4, 10));
        let right = TrackSpan::capture(Span::new(10, 22));
        assert_eq!(left.merge(right).as_span(), Some(Span::new(4, 22)));

        let wrapped = Spanned::<u32, TrackSpan>::from_span(7, Span::new(1, 5));
        let mapped = wrapped.map(|n| n * 2);
        assert_eq!(mapped.value, 14);
        assert_eq!(mapped.span.as_span(), Some(Span::new(1, 5)));
    }
}
