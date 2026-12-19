#![forbid(unsafe_code)]
//! Lossless lexer trivia side-table for `kayo-lang` (`CA-16`).
//!
//! Captures every whitespace run, newline, `//` line comment, and `/* ... */` block comment with
//! exact byte/line/column [`Span`]s alongside the standard [`Token`] stream without altering the
//! parser or surface AST.

use crate::lang::span::Span;
use crate::lang::token::{Token, TokenKind};

/// Kind of non-token trivia captured by the `kayo-lang` lexer.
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

/// A single trivia piece with its exact source span and raw source text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TriviaPiece {
    /// Trivia classification.
    pub kind: TriviaKind,
    /// Exact source byte/line/column span.
    pub span: Span,
    /// Exact original source slice (`src[span.start..span.end]`).
    pub text: String,
}

impl TriviaPiece {
    /// Returns `true` for [`TriviaKind::LineComment`] and [`TriviaKind::BlockComment`].
    #[must_use]
    pub const fn is_comment(&self) -> bool {
        matches!(self.kind, TriviaKind::LineComment | TriviaKind::BlockComment)
    }
}

/// Ordered side-table of all trivia pieces lexed from a `.kayo` source file.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TriviaTable {
    /// All trivia pieces in ascending source byte order.
    pub pieces: Vec<TriviaPiece>,
}

impl TriviaTable {
    /// Creates an empty trivia table.
    #[must_use]
    pub const fn new() -> Self {
        Self { pieces: Vec::new() }
    }

    /// Returns all comment pieces (`LineComment` and `BlockComment`) in source order.
    #[must_use]
    pub fn comments(&self) -> Vec<&TriviaPiece> {
        self.pieces.iter().filter(|p| p.is_comment()).collect()
    }

    /// Returns the ordered sequence of comment texts (used by the formatter preservation oracle).
    #[must_use]
    pub fn comment_texts(&self) -> Vec<&str> {
        self.pieces
            .iter()
            .filter(|p| p.is_comment())
            .map(|p| p.text.as_str())
            .collect()
    }

    /// Returns all comment pieces whose byte spans fall strictly within `[start_byte, end_byte)`.
    #[must_use]
    pub fn comments_in_range(&self, start_byte: usize, end_byte: usize) -> Vec<&TriviaPiece> {
        self.pieces
            .iter()
            .filter(|p| p.is_comment() && p.span.start >= start_byte && p.span.end <= end_byte)
            .collect()
    }

    /// Returns the first same-line trailing comment at or after `after_byte` before `limit_byte`,
    /// provided no newline intervenes between `after_byte` and the comment.
    #[must_use]
    pub fn trailing_comment_on_line(
        &self,
        after_byte: usize,
        limit_byte: usize,
    ) -> Option<&TriviaPiece> {
        let start_idx = self.pieces.partition_point(|p| p.span.end <= after_byte);
        for piece in &self.pieces[start_idx..] {
            if piece.span.start >= limit_byte {
                break;
            }
            if piece.kind == TriviaKind::Newline {
                return None;
            }
            if piece.is_comment() {
                return Some(piece);
            }
        }
        None
    }

    /// Returns `true` if two or more newline pieces occur in `[start_byte, end_byte)`.
    #[must_use]
    pub fn has_blank_line_between(&self, start_byte: usize, end_byte: usize) -> bool {
        let start_idx = self.pieces.partition_point(|p| p.span.end <= start_byte);
        let mut newlines = 0usize;
        for piece in &self.pieces[start_idx..] {
            if piece.span.start >= end_byte {
                break;
            }
            if piece.kind == TriviaKind::Newline {
                newlines += 1;
                if newlines >= 2 {
                    return true;
                }
            } else if piece.is_comment() {
                newlines = 0;
            }
        }
        false
    }
}

/// Paired token stream and lossless [`TriviaTable`] produced by [`crate::lang::token::lex_with_trivia`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexedWithTrivia {
    /// Standard token stream terminated by [`TokenKind::Eof`].
    pub tokens: Vec<Token>,
    /// Lossless trivia side-table in ascending byte order.
    pub trivia: TriviaTable,
}

/// Losslessly reconstructs the exact original source text by interleaving `lexed.trivia` and
/// `lexed.tokens` (`&src[tok.span.start..tok.span.end]`) in ascending byte order.
///
/// Returns `None` if any byte gap or overlap exists between adjacent tokens/trivia pieces.
#[must_use]
pub fn reconstruct_source(src: &str, lexed: &LexedWithTrivia) -> Option<String> {
    let mut out = String::with_capacity(src.len());
    let mut ti = 0usize;
    let mut vi = 0usize;
    let mut cursor = 0usize;

    let non_eof_len = lexed
        .tokens
        .iter()
        .take_while(|t| !matches!(t.kind, TokenKind::Eof))
        .count();

    while ti < non_eof_len || vi < lexed.trivia.pieces.len() {
        let next_tok = (ti < non_eof_len).then(|| lexed.tokens[ti].span);
        let next_triv = lexed.trivia.pieces.get(vi);

        let take_trivia = match (next_tok, next_triv) {
            (Some(ts), Some(vp)) => vp.span.start < ts.start,
            (None, Some(_)) => true,
            (Some(_), None) => false,
            (None, None) => break,
        };

        if take_trivia {
            let piece = &lexed.trivia.pieces[vi];
            if piece.span.start != cursor {
                return None;
            }
            out.push_str(&piece.text);
            cursor = piece.span.end;
            vi += 1;
        } else {
            let tok = &lexed.tokens[ti];
            if tok.span.start != cursor || tok.span.end > src.len() {
                return None;
            }
            out.push_str(&src[tok.span.start..tok.span.end]);
            cursor = tok.span.end;
            ti += 1;
        }
    }

    (cursor == src.len()).then_some(out)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};

    use super::{TriviaKind, reconstruct_source};
    use crate::lang::token::{lex, lex_with_trivia};

    fn collect_kayo_files(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                collect_kayo_files(&path, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("kayo") {
                out.push(path);
            }
        }
    }

    #[test]
    fn trivia_side_table_losslessly_roundtrips_all_repo_kayo_files() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut files = Vec::new();
        collect_kayo_files(&repo_root.join("semantics"), &mut files);
        collect_kayo_files(&repo_root.join("crates/kayo-dsl/tests"), &mut files);
        files.sort();
        assert!(
            files.len() >= 100,
            "expected >= 100 repo .kayo files, found {}",
            files.len()
        );

        let mut verified = 0usize;
        for path in &files {
            let src = fs::read_to_string(path).expect("read .kayo file");
            let plain = lex(&src);
            let with_trivia = lex_with_trivia(&src);
            match (plain, with_trivia) {
                (Ok(plain_toks), Ok(lexed)) => {
                    assert_eq!(
                        plain_toks,
                        lexed.tokens,
                        "lex_with_trivia tokens must match lex() on {}",
                        path.display()
                    );
                    let rebuilt = reconstruct_source(&src, &lexed).unwrap_or_else(|| {
                        panic!("trivia gap/overlap in {}", path.display())
                    });
                    assert_eq!(
                        rebuilt,
                        src,
                        "lossless source reconstruction failed on {}",
                        path.display()
                    );
                    verified += 1;
                }
                (Err(_), Err(_)) => {}
                (a, b) => panic!(
                    "lex vs lex_with_trivia disagreed on {}: {a:?} vs {b:?}",
                    path.display()
                ),
            }
        }
        assert!(
            verified >= 100,
            "expected >= 100 lexable .kayo files verified, got {verified}"
        );
    }

    #[test]
    fn trivia_table_extracts_comments_and_blank_lines() {
        let src = "// header\n\nfn f(x: Int) -> Int { /* mid */ x } // tail\n";
        let lexed = lex_with_trivia(src).expect("lex with trivia");
        assert_eq!(reconstruct_source(src, &lexed).as_deref(), Some(src));
        assert_eq!(
            lexed.trivia.comment_texts(),
            vec!["// header", "/* mid */", "// tail"]
        );
        let fn_tok = lexed
            .tokens
            .iter()
            .find(|t| t.kind == crate::lang::token::TokenKind::KwFn)
            .expect("fn token");
        assert!(
            lexed
                .trivia
                .has_blank_line_between(0, fn_tok.span.start),
            "blank line between header comment and fn must be detected"
        );
        let rbrace = lexed
            .tokens
            .iter()
            .find(|t| t.kind == crate::lang::token::TokenKind::RBrace)
            .expect("rbrace token");
        let trailing = lexed
            .trivia
            .trailing_comment_on_line(rbrace.span.end, src.len())
            .expect("trailing comment on closing brace line");
        assert_eq!(trailing.kind, TriviaKind::LineComment);
        assert_eq!(trailing.text, "// tail");
    }
}
