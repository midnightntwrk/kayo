//! Two-token streaming byte lexer for textual KORE 7.1.337.

use std::fmt;

use crate::ast::{KoreError, Span};

/// Classification of a single lexical KORE token.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TokenKind {
    /// `,`
    Comma,
    /// `:`
    Colon,
    /// `:=`
    Walrus,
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
    /// Quoted string literal `"..."`.
    String,
    /// Plain KORE identifier `[A-Za-z][A-Za-z0-9'\-]*`.
    Id,
    /// Backslash-prefixed symbol identifier `\[A-Za-z][A-Za-z0-9'\-]*`.
    SlashId,
    /// Set variable identifier `@[A-Za-z][A-Za-z0-9'\-]*`.
    SetVarId,
    /// `\top`
    MlTop,
    /// `\bottom`
    MlBottom,
    /// `\not`
    MlNot,
    /// `\and`
    MlAnd,
    /// `\or`
    MlOr,
    /// `\implies`
    MlImplies,
    /// `\iff`
    MlIff,
    /// `\exists`
    MlExists,
    /// `\forall`
    MlForall,
    /// `\mu`
    MlMu,
    /// `\nu`
    MlNu,
    /// `\ceil`
    MlCeil,
    /// `\floor`
    MlFloor,
    /// `\equals`
    MlEquals,
    /// `\in`
    MlIn,
    /// `\next`
    MlNext,
    /// `\rewrites`
    MlRewrites,
    /// `\dv`
    MlDv,
    /// `\left-assoc`
    MlLeftAssoc,
    /// `\right-assoc`
    MlRightAssoc,
    /// `module`
    Module,
    /// `endmodule`
    EndModule,
    /// `import`
    Import,
    /// `sort`
    Sort,
    /// `hooked-sort`
    HookedSort,
    /// `symbol`
    Symbol,
    /// `hooked-symbol`
    HookedSymbol,
    /// `alias`
    Alias,
    /// `where`
    Where,
    /// `axiom`
    Axiom,
    /// `claim`
    Claim,
}

impl fmt::Display for TokenKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let spelling = match self {
            Self::String => return f.write_str("a string literal"),
            Self::Id => return f.write_str("an identifier"),
            Self::SlashId => return f.write_str("a backslash symbol identifier"),
            Self::SetVarId => return f.write_str("a set variable"),
            Self::Comma => ",",
            Self::Colon => ":",
            Self::Walrus => ":=",
            Self::LParen => "(",
            Self::RParen => ")",
            Self::LBrace => "{",
            Self::RBrace => "}",
            Self::LBracket => "[",
            Self::RBracket => "]",
            Self::MlTop => "\\top",
            Self::MlBottom => "\\bottom",
            Self::MlNot => "\\not",
            Self::MlAnd => "\\and",
            Self::MlOr => "\\or",
            Self::MlImplies => "\\implies",
            Self::MlIff => "\\iff",
            Self::MlExists => "\\exists",
            Self::MlForall => "\\forall",
            Self::MlMu => "\\mu",
            Self::MlNu => "\\nu",
            Self::MlCeil => "\\ceil",
            Self::MlFloor => "\\floor",
            Self::MlEquals => "\\equals",
            Self::MlIn => "\\in",
            Self::MlNext => "\\next",
            Self::MlRewrites => "\\rewrites",
            Self::MlDv => "\\dv",
            Self::MlLeftAssoc => "\\left-assoc",
            Self::MlRightAssoc => "\\right-assoc",
            Self::Module => "module",
            Self::EndModule => "endmodule",
            Self::Import => "import",
            Self::Sort => "sort",
            Self::HookedSort => "hooked-sort",
            Self::Symbol => "symbol",
            Self::HookedSymbol => "hooked-symbol",
            Self::Alias => "alias",
            Self::Where => "where",
            Self::Axiom => "axiom",
            Self::Claim => "claim",
        };
        write!(f, "'{spelling}'")
    }
}

/// Borrowed lexical token with its exact source byte [`Span`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token<'a> {
    /// Token category.
    pub kind: TokenKind,
    /// Exact slice from the input buffer.
    pub text: &'a str,
    /// Byte offset span in the input buffer.
    pub span: Span,
}

/// Zero-allocation streaming byte lexer with a 2-token lookahead window.
pub struct Lexer<'a> {
    input: &'a str,
    bytes: &'a [u8],
    offset: usize,
    lookahead: [Option<Token<'a>>; 2],
}

impl<'a> Lexer<'a> {
    /// Creates a new streaming lexer over `input`.
    #[must_use]
    pub const fn new(input: &'a str) -> Self {
        Self {
            input,
            bytes: input.as_bytes(),
            offset: 0,
            lookahead: [None, None],
        }
    }

    /// Returns a zero-width span pointing at the end of the input buffer.
    #[must_use]
    pub fn eof_span(&self) -> Span {
        let end = to_u32(self.bytes.len());
        Span::new(end, end)
    }

    /// Peeks the next token without consuming it.
    ///
    /// # Errors
    /// Returns [`KoreError::Syntax`] if lexing the next token fails.
    #[inline]
    pub fn peek(&mut self) -> Result<Option<Token<'a>>, KoreError> {
        if self.lookahead[0].is_none() {
            self.lookahead[0] = self.scan_token()?;
        }
        Ok(self.lookahead[0])
    }

    /// Peeks the second upcoming token without consuming either token.
    ///
    /// # Errors
    /// Returns [`KoreError::Syntax`] if lexing either lookahead token fails.
    #[inline]
    pub fn peek_second(&mut self) -> Result<Option<Token<'a>>, KoreError> {
        if self.lookahead[0].is_none() {
            self.lookahead[0] = self.scan_token()?;
        }
        if self.lookahead[0].is_none() {
            return Ok(None);
        }
        if self.lookahead[1].is_none() {
            self.lookahead[1] = self.scan_token()?;
        }
        Ok(self.lookahead[1])
    }

    /// Consumes and returns the next token from the stream.
    ///
    /// # Errors
    /// Returns [`KoreError::Syntax`] if lexing fails.
    #[inline]
    pub fn next_token(&mut self) -> Result<Option<Token<'a>>, KoreError> {
        if let Some(tok) = self.lookahead[0].take() {
            self.lookahead[0] = self.lookahead[1].take();
            return Ok(Some(tok));
        }
        self.scan_token()
    }

    fn scan_token(&mut self) -> Result<Option<Token<'a>>, KoreError> {
        self.skip_trivia()?;
        if self.offset >= self.bytes.len() {
            return Ok(None);
        }

        let start = self.offset;
        let first = self.bytes[start];
        let kind = match first {
            b',' => {
                self.offset += 1;
                TokenKind::Comma
            }
            b':' => {
                if self.bytes.get(start + 1) == Some(&b'=') {
                    self.offset += 2;
                    TokenKind::Walrus
                } else {
                    self.offset += 1;
                    TokenKind::Colon
                }
            }
            b'(' => {
                self.offset += 1;
                TokenKind::LParen
            }
            b')' => {
                self.offset += 1;
                TokenKind::RParen
            }
            b'{' => {
                self.offset += 1;
                TokenKind::LBrace
            }
            b'}' => {
                self.offset += 1;
                TokenKind::RBrace
            }
            b'[' => {
                self.offset += 1;
                TokenKind::LBracket
            }
            b']' => {
                self.offset += 1;
                TokenKind::RBracket
            }
            b'"' => {
                self.scan_string(start)?;
                TokenKind::String
            }
            b'\\' => self.scan_backslash_id(start)?,
            b'@' => self.scan_set_var_id(start)?,
            b if b.is_ascii_alphabetic() => {
                self.offset += 1;
                self.scan_id_tail();
                classify_keyword(&self.input[start..self.offset])
            }
            _ => {
                let ch_len = self.input[start..]
                    .chars()
                    .next()
                    .map_or(1, char::len_utf8);
                return Err(KoreError::Syntax {
                    span: Span::new(to_u32(start), to_u32(start + ch_len)),
                    message: format!("unexpected character {:?}", &self.input[start..start + ch_len]),
                });
            }
        };

        Ok(Some(Token {
            kind,
            text: &self.input[start..self.offset],
            span: Span::new(to_u32(start), to_u32(self.offset)),
        }))
    }

    #[inline]
    fn skip_trivia(&mut self) -> Result<(), KoreError> {
        let bytes = self.bytes;
        let len = bytes.len();
        let mut off = self.offset;
        loop {
            while off < len && KORE_WS_TABLE[usize::from(bytes[off])] {
                off += 1;
            }
            if off >= len || bytes[off] != b'/' {
                self.offset = off;
                return Ok(());
            }
            let Some(&next) = bytes.get(off + 1) else {
                self.offset = off;
                return Ok(());
            };
            if next == b'/' {
                off += 2;
                while off < len && bytes[off] != b'\n' {
                    off += 1;
                }
            } else if next == b'*' {
                let start = off;
                let rest = &self.input[start + 2..];
                let Some(close_rel) = rest.find("*/") else {
                    self.offset = start;
                    return Err(KoreError::Syntax {
                        span: Span::new(to_u32(start), to_u32(len)),
                        message: "unterminated block comment".to_owned(),
                    });
                };
                off = start + 2 + close_rel + 2;
            } else {
                self.offset = off;
                return Ok(());
            }
        }
    }

    fn scan_string(&mut self, start: usize) -> Result<(), KoreError> {
        self.offset += 1;
        while self.offset < self.bytes.len() {
            let byte = self.bytes[self.offset];
            match byte {
                b'"' => {
                    self.offset += 1;
                    return Ok(());
                }
                b'\\' => self.scan_string_escape()?,
                0x20..=0x7E => {
                    self.offset += 1;
                }
                _ => {
                    let ch_len = self.input[self.offset..]
                        .chars()
                        .next()
                        .map_or(1, char::len_utf8);
                    let kind = if byte < 0x20 || byte == 0x7F {
                        "raw control character in string literal"
                    } else {
                        "raw non-ASCII character in string literal"
                    };
                    return Err(KoreError::Syntax {
                        span: Span::new(to_u32(self.offset), to_u32(self.offset + ch_len)),
                        message: kind.to_owned(),
                    });
                }
            }
        }
        Err(KoreError::Syntax {
            span: Span::new(to_u32(start), to_u32(self.bytes.len())),
            message: "unterminated string literal".to_owned(),
        })
    }

    fn scan_string_escape(&mut self) -> Result<(), KoreError> {
        let esc_start = self.offset;
        self.offset += 1;
        let Some(&escape) = self.bytes.get(self.offset) else {
            return Err(KoreError::Syntax {
                span: Span::new(to_u32(esc_start), to_u32(self.bytes.len())),
                message: "unterminated string escape".to_owned(),
            });
        };
        match escape {
            b'"' | b'\\' | b'n' | b'r' | b't' | b'f' => {
                self.offset += 1;
                Ok(())
            }
            b'x' => self.scan_hex_escape(esc_start, 2),
            b'u' => self.scan_hex_escape(esc_start, 4),
            b'U' => self.scan_hex_escape(esc_start, 8),
            _ => {
                let ch_len = self.input[self.offset..]
                    .chars()
                    .next()
                    .map_or(1, char::len_utf8);
                Err(KoreError::Syntax {
                    span: Span::new(to_u32(esc_start), to_u32(self.offset + ch_len)),
                    message: format!(
                        "unknown string escape `\\{}`",
                        &self.input[self.offset..self.offset + ch_len]
                    ),
                })
            }
        }
    }

    fn scan_hex_escape(&mut self, esc_start: usize, digits: usize) -> Result<(), KoreError> {
        self.offset += 1;
        let hex_start = self.offset;
        let hex_end = hex_start.saturating_add(digits);
        let Some(hex_slice) = self.bytes.get(hex_start..hex_end) else {
            return Err(KoreError::Syntax {
                span: Span::new(to_u32(esc_start), to_u32(self.bytes.len())),
                message: "truncated Unicode escape".to_owned(),
            });
        };
        if !hex_slice.iter().all(u8::is_ascii_hexdigit) {
            return Err(KoreError::Syntax {
                span: Span::new(to_u32(esc_start), to_u32(hex_end)),
                message: "invalid hexadecimal escape".to_owned(),
            });
        }
        let hex_str = &self.input[hex_start..hex_end];
        let code_point = u32::from_str_radix(hex_str, 16).map_err(|_| KoreError::Syntax {
            span: Span::new(to_u32(esc_start), to_u32(hex_end)),
            message: "invalid hexadecimal escape".to_owned(),
        })?;
        if char::from_u32(code_point).is_none() {
            return Err(KoreError::Syntax {
                span: Span::new(to_u32(esc_start), to_u32(hex_end)),
                message: "invalid Unicode scalar value in escape".to_owned(),
            });
        }
        self.offset = hex_end;
        Ok(())
    }

    fn scan_backslash_id(&mut self, start: usize) -> Result<TokenKind, KoreError> {
        self.offset += 1;
        if !self
            .bytes
            .get(self.offset)
            .is_some_and(u8::is_ascii_alphabetic)
        {
            return Err(KoreError::Syntax {
                span: Span::new(to_u32(start), to_u32(self.offset)),
                message: "backslash prefix must be followed by an ASCII letter".to_owned(),
            });
        }
        self.offset += 1;
        self.scan_id_tail();
        Ok(classify_ml_or_slash(&self.input[start..self.offset]))
    }

    fn scan_set_var_id(&mut self, start: usize) -> Result<TokenKind, KoreError> {
        self.offset += 1;
        if !self
            .bytes
            .get(self.offset)
            .is_some_and(u8::is_ascii_alphabetic)
        {
            return Err(KoreError::Syntax {
                span: Span::new(to_u32(start), to_u32(self.offset)),
                message: "`@` set variable prefix must be followed by an ASCII letter".to_owned(),
            });
        }
        self.offset += 1;
        self.scan_id_tail();
        Ok(TokenKind::SetVarId)
    }

    #[inline]
    fn scan_id_tail(&mut self) {
        let bytes = self.bytes;
        let len = bytes.len();
        let mut off = self.offset;
        while off < len && ID_TAIL_TABLE[usize::from(bytes[off])] {
            off += 1;
        }
        self.offset = off;
    }
}

const KORE_WS_TABLE: [bool; 256] = {
    let mut table = [false; 256];
    table[b' ' as usize] = true;
    table[b'\t' as usize] = true;
    table[b'\n' as usize] = true;
    table[0x0b] = true;
    table[0x0c] = true;
    table[b'\r' as usize] = true;
    table
};

const ID_TAIL_TABLE: [bool; 256] = {
    let mut table = [false; 256];
    let mut b: u8 = 0;
    loop {
        table[b as usize] = b.is_ascii_alphanumeric() || b == b'\'' || b == b'-';
        if b == u8::MAX {
            break;
        }
        b += 1;
    }
    table
};

/// Returns `true` when `byte` is valid KORE layout whitespace (` `, `\t`, `\n`, `\v`, `\f`, `\r`).
#[inline]
#[must_use]
pub const fn is_kore_whitespace(byte: u8) -> bool {
    KORE_WS_TABLE[byte as usize]
}

/// Returns `true` when `byte` is a valid KORE identifier continuation character (`[A-Za-z0-9'\-]`).
#[inline]
#[must_use]
pub const fn is_id_tail(byte: u8) -> bool {
    ID_TAIL_TABLE[byte as usize]
}

fn classify_keyword(text: &str) -> TokenKind {
    match text {
        "module" => TokenKind::Module,
        "endmodule" => TokenKind::EndModule,
        "import" => TokenKind::Import,
        "sort" => TokenKind::Sort,
        "hooked-sort" => TokenKind::HookedSort,
        "symbol" => TokenKind::Symbol,
        "hooked-symbol" => TokenKind::HookedSymbol,
        "alias" => TokenKind::Alias,
        "where" => TokenKind::Where,
        "axiom" => TokenKind::Axiom,
        "claim" => TokenKind::Claim,
        _ => TokenKind::Id,
    }
}

fn classify_ml_or_slash(text: &str) -> TokenKind {
    match text {
        "\\top" => TokenKind::MlTop,
        "\\bottom" => TokenKind::MlBottom,
        "\\not" => TokenKind::MlNot,
        "\\and" => TokenKind::MlAnd,
        "\\or" => TokenKind::MlOr,
        "\\implies" => TokenKind::MlImplies,
        "\\iff" => TokenKind::MlIff,
        "\\exists" => TokenKind::MlExists,
        "\\forall" => TokenKind::MlForall,
        "\\mu" => TokenKind::MlMu,
        "\\nu" => TokenKind::MlNu,
        "\\ceil" => TokenKind::MlCeil,
        "\\floor" => TokenKind::MlFloor,
        "\\equals" => TokenKind::MlEquals,
        "\\in" => TokenKind::MlIn,
        "\\next" => TokenKind::MlNext,
        "\\rewrites" => TokenKind::MlRewrites,
        "\\dv" => TokenKind::MlDv,
        "\\left-assoc" => TokenKind::MlLeftAssoc,
        "\\right-assoc" => TokenKind::MlRightAssoc,
        _ => TokenKind::SlashId,
    }
}

fn to_u32(value: usize) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}
