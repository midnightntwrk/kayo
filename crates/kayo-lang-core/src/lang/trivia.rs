#![forbid(unsafe_code)]
//! Trivia classification for the `kayo-lang` syntax tree.

/// Kind of non-token trivia captured by the `kayo-lang` lexer and syntax tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TriviaKind {
    /// Horizontal whitespace (`' '`, `'\t'`, `'\r'`, etc., excluding `'\n'`).
    Whitespace,
    /// Single line feed (`'\n'`).
    Newline,
    /// Single-line comment (`// ...`, excluding the trailing `'\n'`).
    LineComment,
    /// Block comment (`/* ... */`).
    BlockComment,
}
