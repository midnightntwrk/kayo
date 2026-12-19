#![forbid(unsafe_code)]
//! Byte-spanned lexer for finalized `kayo-lang` (`docs/dsl-design.md`).

use crate::lang::span::{LangError, Span};
use crate::lang::trivia::{LexedWithTrivia, TriviaKind, TriviaPiece, TriviaTable};

/// Token kinds in finalized `kayo-lang`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Literals & identifiers
    /// Identifier (non-keyword).
    Ident(String),
    /// Non-negative integer literal fitting in `i128` (decimal or `0x...` hex).
    Int(i128),
    /// Canonical decimal digits of a literal exceeding `i128::MAX`.
    BigInt(String),
    /// Floating-point literal (`1.5`, `1.5f32`, `1.0e-3f64`).
    Float(String),
    /// String literal (unescaped contents).
    Str(String),
    /// `true` / `false`.
    Bool(bool),

    // Keywords
    /// `pub`
    KwPub,
    /// `import`
    KwImport,
    /// `const`
    KwConst,
    /// `struct`
    KwStruct,
    /// `linear`
    KwLinear,
    /// `affine`
    KwAffine,
    /// `enum`
    KwEnum,
    /// `fn`
    KwFn,
    /// `partial`
    KwPartial,
    /// `tapes`
    KwTapes,
    /// `states`
    KwStates,
    /// `readonly`
    KwReadonly,
    /// `machine`
    KwMachine,
    /// `effect`
    KwEffect,
    /// `refines`
    KwRefines,
    /// `emits`
    KwEmits,
    /// `rule`
    KwRule,
    /// `override`
    KwOverride,
    /// `remove`
    KwRemove,
    /// `where`
    KwWhere,
    /// `requires`
    KwRequires,
    /// `let`
    KwLet,
    /// `emit`
    KwEmit,
    /// `law`
    KwLaw,
    /// `forall`
    KwForall,
    /// `exists`
    KwExists,
    /// `in`
    KwIn,
    /// `mapping`
    KwMapping,
    /// `tokens`
    KwTokens,
    /// `token`
    KwToken,
    /// `grammar`
    KwGrammar,
    /// `precedence`
    KwPrecedence,
    /// `left`
    KwLeft,
    /// `right`
    KwRight,
    /// `non_assoc`
    KwNonAssoc,
    /// `query`
    KwQuery,
    /// `match`
    KwMatch,
    /// `if`
    KwIf,
    /// `else`
    KwElse,
    /// `discard`
    KwDiscard,
    /// `new`
    KwNew,
    /// `is`
    KwIs,
    /// `test`
    KwTest,
    /// `assert`
    KwAssert,
    /// `handle`
    KwHandle,
    /// `with`
    KwWith,
    /// `bits!`
    KwBitsBang,
    /// `_`
    Underscore,

    // Multi-char operators & punctuation
    /// `==>`
    Implies,
    /// `<->`
    BiArrow,
    /// `=>`
    FatArrow,
    /// `->`
    ThinArrow,
    /// `..`
    DotDot,
    /// `::`
    ColonColon,
    /// `++`
    PlusPlus,
    /// `&&`
    AndAnd,
    /// `||`
    OrOr,
    /// `|>`
    PipeGt,
    /// `<<`
    Shl,
    /// `<=`
    Le,
    /// `>=`
    Ge,
    /// `==`
    EqEq,
    /// `!=`
    NotEq,

    // Single-char delimiters & operators
    /// `(`
    LParen,
    /// `)`
    RParen,
    /// `{`
    LBrace,
    /// `}`
    RBrace,
    /// `[`
    LBracket,
    /// `]`
    RBracket,
    /// `,`
    Comma,
    /// `;`
    Semi,
    /// `:`
    Colon,
    /// `.`
    Dot,
    /// `=`
    Eq,
    /// `<`
    Lt,
    /// `>`
    Gt,
    /// `+`
    Plus,
    /// `-`
    Minus,
    /// `*`
    Star,
    /// `/`
    Slash,
    /// `%`
    Percent,
    /// `&`
    Amp,
    /// `|`
    Pipe,
    /// `^`
    Caret,
    /// `!`
    Bang,
    /// `?`
    Question,
    /// `@`
    At,
    /// `#`
    Hash,

    /// Lexer error recovery token (emitted only by [`lex_lossless`]).
    Error(String),
    /// End of file.
    Eof,
}

/// A single lexed token with its byte/line/column [`Span`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    /// Token kind.
    pub kind: TokenKind,
    /// Source span.
    pub span: Span,
}

/// Lex a `.kayo` source string into a vector of [`Token`]s terminated by [`TokenKind::Eof`].
///
/// # Errors
///
/// Returns [`LangError::Parse`] on unterminated strings/comments, invalid integer literals, or
/// unexpected characters.
pub fn lex(src: &str) -> Result<Vec<Token>, LangError> {
    let mut lexer = Lexer::new(src, false);
    lexer.lex_all().map(|(tokens, _)| tokens)
}

/// Output of resilient lossless lexing ([`lex_lossless`]).
#[derive(Debug, Clone)]
pub struct LosslessLex {
    /// Lexed tokens (including [`TokenKind::Error`] for invalid slices) terminated by `Eof`.
    pub tokens: Vec<Token>,
    /// Exact trivia side-table partitioning all non-token bytes.
    pub trivia: TriviaTable,
    /// Any lexical errors encountered while scanning.
    pub errors: Vec<LangError>,
}

/// Lex a `.kayo` source string losslessly without aborting on lexical errors.
///
/// Every byte of `src` belongs to either a [`Token`] or a [`TriviaPiece`] in ascending byte order,
/// even when `src` contains unterminated strings, unterminated block comments, or invalid tokens.
#[must_use]
pub fn lex_lossless(src: &str) -> LosslessLex {
    let mut lexer = Lexer::new(src, true);
    lexer.lex_all_resilient()
}

/// Lex a `.kayo` source string into a [`Token`] stream plus a lossless [`TriviaTable`] recording
/// every whitespace run, newline, line comment, and block comment in exact source byte order.
///
/// # Errors
///
/// Returns [`LangError::Parse`] on unterminated strings/comments, invalid integer literals, or
/// unexpected characters.
pub fn lex_with_trivia(src: &str) -> Result<LexedWithTrivia, LangError> {
    let mut lexer = Lexer::new(src, true);
    let (tokens, trivia) = lexer.lex_all()?;
    Ok(LexedWithTrivia { tokens, trivia })
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    i: usize,
    line: u32,
    col: u32,
    record_trivia: bool,
    trivia: TriviaTable,
}

impl<'a> Lexer<'a> {
    const fn new(src: &'a str, record_trivia: bool) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            i: 0,
            line: 1,
            col: 1,
            record_trivia,
            trivia: TriviaTable::new(),
        }
    }

    fn lex_all_resilient(&mut self) -> LosslessLex {
        let mut tokens = Vec::new();
        let mut errors = Vec::new();
        while self.i < self.bytes.len() {
            let start = self.i;
            let start_line = self.line;
            let start_col = self.col;
            match self.skip_ws_and_comments() {
                Ok(true) => continue,
                Ok(false) => {}
                Err(err) => {
                    // Advance through remaining bytes of unterminated block comment so every byte
                    // is accounted for losslessly.
                    while self.i < self.bytes.len() {
                        if self.bytes[self.i] == b'\n' {
                            self.line += 1;
                            self.col = 1;
                        } else {
                            self.col += 1;
                        }
                        self.i += 1;
                    }
                    let slice = self.src.get(start..self.i).unwrap_or("").to_owned();
                    tokens.push(Token {
                        kind: TokenKind::Error(slice),
                        span: Span::new(start, self.i, start_line, start_col),
                    });
                    errors.push(err);
                    break;
                }
            }
            if self.i >= self.bytes.len() {
                break;
            }
            let tok_start = self.i;
            let tok_line = self.line;
            let tok_col = self.col;
            let b = self.bytes[self.i];
            let res = if b == b'"' {
                self.lex_string()
            } else if b.is_ascii_digit() {
                self.lex_number()
            } else if b.is_ascii_alphabetic() || b == b'_' {
                Ok(self.lex_ident_or_kw())
            } else {
                self.lex_punct()
            };
            match res {
                Ok(tok) => tokens.push(tok),
                Err(err) => {
                    if self.i == tok_start {
                        // Advance by one full UTF-8 character to keep valid UTF-8 slicing.
                        let ch_len = self.src[self.i..]
                            .chars()
                            .next()
                            .map_or(1, char::len_utf8);
                        if self.bytes[self.i] == b'\n' {
                            self.line += 1;
                            self.col = 1;
                        } else {
                            self.col += 1;
                        }
                        self.i += ch_len;
                    }
                    let slice = self.src.get(tok_start..self.i).unwrap_or("").to_owned();
                    tokens.push(Token {
                        kind: TokenKind::Error(slice),
                        span: Span::new(tok_start, self.i, tok_line, tok_col),
                    });
                    errors.push(err);
                }
            }
        }
        tokens.push(Token {
            kind: TokenKind::Eof,
            span: Span::new(self.bytes.len(), self.bytes.len(), self.line, self.col),
        });
        let trivia = std::mem::take(&mut self.trivia);
        LosslessLex {
            tokens,
            trivia,
            errors,
        }
    }

    fn lex_all(&mut self) -> Result<(Vec<Token>, TriviaTable), LangError> {
        let mut tokens = Vec::new();
        while self.i < self.bytes.len() {
            if self.skip_ws_and_comments()? {
                continue;
            }
            if self.i >= self.bytes.len() {
                break;
            }
            let b = self.bytes[self.i];
            let tok = if b == b'"' {
                self.lex_string()?
            } else if b.is_ascii_digit() {
                self.lex_number()?
            } else if b.is_ascii_alphabetic() || b == b'_' {
                self.lex_ident_or_kw()
            } else {
                self.lex_punct()?
            };
            tokens.push(tok);
        }
        tokens.push(Token {
            kind: TokenKind::Eof,
            span: Span::new(self.bytes.len(), self.bytes.len(), self.line, self.col),
        });
        let trivia = std::mem::take(&mut self.trivia);
        Ok((tokens, trivia))
    }

    fn push_trivia(&mut self, kind: TriviaKind, start: usize, start_line: u32, start_col: u32) {
        if self.record_trivia {
            self.trivia.pieces.push(TriviaPiece {
                kind,
                span: Span::new(start, self.i, start_line, start_col),
                text: self.src[start..self.i].to_owned(),
            });
        }
    }

    fn skip_ws_and_comments(&mut self) -> Result<bool, LangError> {
        let len = self.bytes.len();
        let b = self.bytes[self.i];
        if b == b'\n' || (b == b'\r' && self.i + 1 < len && self.bytes[self.i + 1] == b'\n') {
            let start = self.i;
            let start_line = self.line;
            let start_col = self.col;
            self.i += if b == b'\r' { 2 } else { 1 };
            self.line += 1;
            self.col = 1;
            self.push_trivia(TriviaKind::Newline, start, start_line, start_col);
            return Ok(true);
        }
        if b.is_ascii_whitespace() {
            let start = self.i;
            let start_line = self.line;
            let start_col = self.col;
            while self.i < len
                && self.bytes[self.i].is_ascii_whitespace()
                && self.bytes[self.i] != b'\n'
                && !(self.bytes[self.i] == b'\r'
                    && self.i + 1 < len
                    && self.bytes[self.i + 1] == b'\n')
            {
                self.i += 1;
                self.col += 1;
            }
            self.push_trivia(TriviaKind::Whitespace, start, start_line, start_col);
            return Ok(true);
        }
        if b == b'/' && self.i + 1 < len && self.bytes[self.i + 1] == b'/' {
            let start = self.i;
            let start_line = self.line;
            let start_col = self.col;
            self.i += 2;
            self.col += 2;
            while self.i < len
                && self.bytes[self.i] != b'\n'
                && !(self.bytes[self.i] == b'\r'
                    && self.i + 1 < len
                    && self.bytes[self.i + 1] == b'\n')
            {
                self.i += 1;
                self.col += 1;
            }
            self.push_trivia(TriviaKind::LineComment, start, start_line, start_col);
            return Ok(true);
        }
        if b == b'/' && self.i + 1 < len && self.bytes[self.i + 1] == b'*' {
            let start = self.i;
            let start_line = self.line;
            let start_col = self.col;
            let start_span = Span::new(self.i, self.i + 2, self.line, self.col);
            self.i += 2;
            self.col += 2;
            let mut closed = false;
            while self.i + 1 < len {
                if self.bytes[self.i] == b'*' && self.bytes[self.i + 1] == b'/' {
                    self.i += 2;
                    self.col += 2;
                    closed = true;
                    break;
                }
                if self.bytes[self.i] == b'\n' {
                    self.line += 1;
                    self.col = 1;
                } else {
                    self.col += 1;
                }
                self.i += 1;
            }
            if !closed {
                return Err(LangError::parse(start_span, "unterminated block comment"));
            }
            self.push_trivia(TriviaKind::BlockComment, start, start_line, start_col);
            return Ok(true);
        }
        Ok(false)
    }

    fn lex_string(&mut self) -> Result<Token, LangError> {
        let start = self.i;
        let start_line = self.line;
        let start_col = self.col;
        let len = self.bytes.len();
        self.i += 1;
        self.col += 1;
        let mut out = String::new();
        let mut closed = false;
        while self.i < len {
            let ch = self.bytes[self.i];
            if ch == b'"' {
                self.i += 1;
                self.col += 1;
                closed = true;
                break;
            }
            if ch == b'\\' {
                let Some(esc) = self.src[self.i + 1..].chars().next() else {
                    return Err(LangError::parse(
                        Span::new(start, self.i, start_line, start_col),
                        "unterminated escape in string literal",
                    ));
                };
                match esc {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
                self.i += 1 + esc.len_utf8();
                if esc == '\n' {
                    self.line += 1;
                    self.col = 1;
                } else {
                    self.col += 2;
                }
            } else if let Some(c) = self.src[self.i..].chars().next() {
                if c == '\n' {
                    self.line += 1;
                    self.col = 1;
                } else {
                    self.col += 1;
                }
                out.push(c);
                self.i += c.len_utf8();
            } else {
                break;
            }
        }
        if !closed {
            return Err(LangError::parse(
                Span::new(start, self.i, start_line, start_col),
                "unterminated string literal",
            ));
        }
        Ok(Token {
            kind: TokenKind::Str(out),
            span: Span::new(start, self.i, start_line, start_col),
        })
    }

    #[expect(clippy::too_many_lines, reason = "hex, decimal, and IEEE float lexing")]
    fn lex_number(&mut self) -> Result<Token, LangError> {
        let start = self.i;
        let start_line = self.line;
        let start_col = self.col;
        let len = self.bytes.len();
        if self.bytes[self.i] == b'0'
            && self.i + 1 < len
            && (self.bytes[self.i + 1] == b'x' || self.bytes[self.i + 1] == b'X')
        {
            self.i += 2;
            self.col += 2;
            let hex_start = self.i;
            while self.i < len
                && (self.bytes[self.i].is_ascii_hexdigit() || self.bytes[self.i] == b'_')
            {
                self.i += 1;
                self.col += 1;
            }
            let raw: String = self.src[hex_start..self.i]
                .chars()
                .filter(|&c| c != '_')
                .collect();
            let span = Span::new(start, self.i, start_line, start_col);
            if let Ok(val) = i128::from_str_radix(&raw, 16) {
                return Ok(Token {
                    kind: TokenKind::Int(val),
                    span,
                });
            }
            if let Some(big) = kayo_native_rt::KayoInt::from_str_radix(&raw, 16) {
                return Ok(Token {
                    kind: TokenKind::BigInt(big.to_string()),
                    span,
                });
            }
            return Err(LangError::parse(
                span,
                format!("invalid hex integer literal `0x{raw}`"),
            ));
        }
        while self.i < len && (self.bytes[self.i].is_ascii_digit() || self.bytes[self.i] == b'_') {
            self.i += 1;
            self.col += 1;
        }
        if self.i + 1 < len
            && self.bytes[self.i] == b'.'
            && self.bytes[self.i + 1].is_ascii_digit()
        {
            self.i += 1;
            self.col += 1;
            while self.i < len
                && (self.bytes[self.i].is_ascii_digit() || self.bytes[self.i] == b'_')
            {
                self.i += 1;
                self.col += 1;
            }
            if self.i < len && (self.bytes[self.i] == b'e' || self.bytes[self.i] == b'E') {
                let mut look = self.i + 1;
                if look < len && (self.bytes[look] == b'+' || self.bytes[look] == b'-') {
                    look += 1;
                }
                if look < len && self.bytes[look].is_ascii_digit() {
                    let advance = look - self.i;
                    self.i = look;
                    self.col += u32::try_from(advance).unwrap_or(0);
                    while self.i < len
                        && (self.bytes[self.i].is_ascii_digit() || self.bytes[self.i] == b'_')
                    {
                        self.i += 1;
                        self.col += 1;
                    }
                }
            }
            if self.i + 3 <= len
                && (&self.bytes[self.i..self.i + 3] == b"f32"
                    || &self.bytes[self.i..self.i + 3] == b"f64")
                && (self.i + 3 == len
                    || !(self.bytes[self.i + 3].is_ascii_alphanumeric()
                        || self.bytes[self.i + 3] == b'_'))
            {
                self.i += 3;
                self.col += 3;
            }
            let raw = self.src[start..self.i].to_owned();
            let span = Span::new(start, self.i, start_line, start_col);
            return Ok(Token {
                kind: TokenKind::Float(raw),
                span,
            });
        }
        let raw: String = self.src[start..self.i]
            .chars()
            .filter(|&c| c != '_')
            .collect();
        let span = Span::new(start, self.i, start_line, start_col);
        if let Ok(val) = raw.parse::<i128>() {
            return Ok(Token {
                kind: TokenKind::Int(val),
                span,
            });
        }
        if let Some(big) = kayo_native_rt::KayoInt::from_str_radix(&raw, 10) {
            return Ok(Token {
                kind: TokenKind::BigInt(big.to_string()),
                span,
            });
        }
        Err(LangError::parse(
            span,
            format!("invalid integer literal `{raw}`"),
        ))
    }

    fn lex_ident_or_kw(&mut self) -> Token {
        let start = self.i;
        let start_line = self.line;
        let start_col = self.col;
        let len = self.bytes.len();
        while self.i < len
            && (self.bytes[self.i].is_ascii_alphanumeric() || self.bytes[self.i] == b'_')
        {
            self.i += 1;
            self.col += 1;
        }
        let word = &self.src[start..self.i];
        if word == "bits"
            && self.i < len
            && self.bytes[self.i] == b'!'
            && self.bytes.get(self.i + 1) != Some(&b'=')
        {
            self.i += 1;
            self.col += 1;
            return Token {
                kind: TokenKind::KwBitsBang,
                span: Span::new(start, self.i, start_line, start_col),
            };
        }
        let kind = match word {
            "_" => TokenKind::Underscore,
            "true" => TokenKind::Bool(true),
            "false" => TokenKind::Bool(false),
            "import" => TokenKind::KwImport,
            "const" => TokenKind::KwConst,
            "struct" => TokenKind::KwStruct,
            "linear" => TokenKind::KwLinear,
            "affine" => TokenKind::KwAffine,
            "enum" => TokenKind::KwEnum,
            "fn" => TokenKind::KwFn,
            "partial" => TokenKind::KwPartial,
            "tapes" => TokenKind::KwTapes,
            "states" => TokenKind::KwStates,
            "readonly" => TokenKind::KwReadonly,
            "machine" => TokenKind::KwMachine,
            "effect" => TokenKind::KwEffect,
            "refines" => TokenKind::KwRefines,
            "emits" => TokenKind::KwEmits,
            "rule" => TokenKind::KwRule,
            "override" => TokenKind::KwOverride,
            "remove" => TokenKind::KwRemove,
            "where" => TokenKind::KwWhere,
            "requires" => TokenKind::KwRequires,
            "pub" => TokenKind::KwPub,
            "let" => TokenKind::KwLet,
            "emit" => TokenKind::KwEmit,
            "law" => TokenKind::KwLaw,
            "forall" => TokenKind::KwForall,
            "exists" => TokenKind::KwExists,
            "in" => TokenKind::KwIn,
            "mapping" => TokenKind::KwMapping,
            "tokens" => TokenKind::KwTokens,
            "token" => TokenKind::KwToken,
            "grammar" => TokenKind::KwGrammar,
            "precedence" => TokenKind::KwPrecedence,
            "left" => TokenKind::KwLeft,
            "right" => TokenKind::KwRight,
            "non_assoc" => TokenKind::KwNonAssoc,
            "query" => TokenKind::KwQuery,
            "match" => TokenKind::KwMatch,
            "if" => TokenKind::KwIf,
            "else" => TokenKind::KwElse,
            "discard" => TokenKind::KwDiscard,
            "new" => TokenKind::KwNew,
            "is" => TokenKind::KwIs,
            "test" => TokenKind::KwTest,
            "assert" => TokenKind::KwAssert,
            "handle" => TokenKind::KwHandle,
            "with" => TokenKind::KwWith,
            _ => TokenKind::Ident(word.to_owned()),
        };
        Token {
            kind,
            span: Span::new(start, self.i, start_line, start_col),
        }
    }

    fn lex_punct(&mut self) -> Result<Token, LangError> {
        let start = self.i;
        let start_line = self.line;
        let start_col = self.col;
        let len = self.bytes.len();
        if self.i + 2 < len {
            let kind3 = match &self.bytes[self.i..self.i + 3] {
                b"==>" => Some(TokenKind::Implies),
                b"<->" => Some(TokenKind::BiArrow),
                _ => None,
            };
            if let Some(kind) = kind3 {
                self.i += 3;
                self.col += 3;
                return Ok(Token {
                    kind,
                    span: Span::new(start, self.i, start_line, start_col),
                });
            }
        }
        if self.i + 1 < len {
            let kind2 = match &self.bytes[self.i..self.i + 2] {
                b"=>" => Some(TokenKind::FatArrow),
                b"->" => Some(TokenKind::ThinArrow),
                b".." => Some(TokenKind::DotDot),
                b"::" => Some(TokenKind::ColonColon),
                b"++" => Some(TokenKind::PlusPlus),
                b"&&" => Some(TokenKind::AndAnd),
                b"||" => Some(TokenKind::OrOr),
                b"|>" => Some(TokenKind::PipeGt),
                b"<<" => Some(TokenKind::Shl),
                b"<=" => Some(TokenKind::Le),
                b">=" => Some(TokenKind::Ge),
                b"==" => Some(TokenKind::EqEq),
                b"!=" => Some(TokenKind::NotEq),
                _ => None,
            };
            if let Some(kind) = kind2 {
                self.i += 2;
                self.col += 2;
                return Ok(Token {
                    kind,
                    span: Span::new(start, self.i, start_line, start_col),
                });
            }
        }
        let b = self.bytes[self.i];
        let kind1 = match b {
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'{' => Some(TokenKind::LBrace),
            b'}' => Some(TokenKind::RBrace),
            b'[' => Some(TokenKind::LBracket),
            b']' => Some(TokenKind::RBracket),
            b',' => Some(TokenKind::Comma),
            b';' => Some(TokenKind::Semi),
            b':' => Some(TokenKind::Colon),
            b'.' => Some(TokenKind::Dot),
            b'=' => Some(TokenKind::Eq),
            b'<' => Some(TokenKind::Lt),
            b'>' => Some(TokenKind::Gt),
            b'+' => Some(TokenKind::Plus),
            b'-' => Some(TokenKind::Minus),
            b'*' => Some(TokenKind::Star),
            b'/' => Some(TokenKind::Slash),
            b'%' => Some(TokenKind::Percent),
            b'&' => Some(TokenKind::Amp),
            b'|' => Some(TokenKind::Pipe),
            b'^' => Some(TokenKind::Caret),
            b'!' => Some(TokenKind::Bang),
            b'?' => Some(TokenKind::Question),
            b'@' => Some(TokenKind::At),
            b'#' => Some(TokenKind::Hash),
            _ => None,
        };
        if let Some(kind) = kind1 {
            self.i += 1;
            self.col += 1;
            return Ok(Token {
                kind,
                span: Span::new(start, self.i, start_line, start_col),
            });
        }
        Err(LangError::parse(
            Span::new(start, start + 1, start_line, start_col),
            format!("unexpected character `{}`", char::from(b)),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lex_non_ascii_escape_does_not_panic() {
        let toks = lex(r#""\é""#).expect("lex non-ascii escape");
        assert_eq!(toks.len(), 2);
        assert_eq!(toks[0].kind, TokenKind::Str("\\é".to_owned()));
        let lossless = lex_lossless(r#""\é""#);
        assert!(lossless.errors.is_empty());
    }

    #[test]
    fn lex_bits_not_equal_is_ident_plus_noteq() {
        let toks = lex("bits!=0").expect("lex bits!=0");
        assert_eq!(toks[0].kind, TokenKind::Ident("bits".to_owned()));
        assert_eq!(toks[1].kind, TokenKind::NotEq);
        assert_eq!(toks[2].kind, TokenKind::Int(0));

        let macro_toks = lex("bits![x:4]").expect("lex bits! macro");
        assert_eq!(macro_toks[0].kind, TokenKind::KwBitsBang);
    }
}
