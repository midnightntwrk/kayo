//! KORE string literal encoding, escaping, and exact spelling preservation (`spelled_as`).

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::RangeInclusive;
use std::sync::Arc;

use crate::ast::{KoreError, Sort, Span};

/// Named single-character KORE escapes as `(code_point, escape_letter)`.
pub const NAMED_ESCAPES: [(char, char); 6] = [
    ('"', '"'),
    ('\\', '\\'),
    ('\n', 'n'),
    ('\r', 'r'),
    ('\t', 't'),
    ('\u{0c}', 'f'),
];

/// Fixed-width hexadecimal KORE escapes as `(escape_letter, hex_digits)`, shortest first.
pub const HEX_ESCAPES: [(char, usize); 3] = [('x', 2), ('u', 4), ('U', 8)];

/// Printable ASCII characters that a valid KORE string literal writes unescaped (except `"` and `\`).
pub const UNESCAPED_RANGE: RangeInclusive<char> = ' '..='~';

/// Storage encoding of code points inside a [`KoreString`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LiteralEncoding {
    /// UTF-8 code point encoding (string patterns and non-`SortBytes` domain values).
    Utf8,
    /// One byte per code point (`U+0000..=U+00FF`) for `SortBytes` domain values.
    Bytes,
}

impl LiteralEncoding {
    /// Selects the literal encoding for a domain value of `sort`.
    #[must_use]
    pub fn of_domain_value(sort: &Sort) -> Self {
        match sort {
            Sort::Actual { name, args }
                if args.is_empty() && name.as_str() == "SortBytes" =>
            {
                Self::Bytes
            }
            Sort::Actual { .. } | Sort::Variable(_) => Self::Utf8,
        }
    }

    /// Decodes a [`KoreString`] payload into its sequence of Unicode scalar values.
    #[must_use]
    pub fn code_points(self, value: &KoreString) -> String {
        match self {
            Self::Bytes if !value.is_wide() => {
                value.as_bytes().iter().copied().map(char::from).collect()
            }
            Self::Bytes | Self::Utf8 => match value.as_utf8() {
                Ok(text) => text.to_owned(),
                Err(_) => text_from_bytes(value.as_bytes()),
            },
        }
    }
}

#[derive(Clone, Debug)]
struct RawSpelling {
    written: Box<[(usize, char)]>,
    wide: bool,
}

/// KORE string payload preserving wide `SortBytes` distinction and raw non-ASCII/control spelling.
#[derive(Clone)]
pub struct KoreString {
    bytes: Arc<[u8]>,
    raw: Option<Arc<RawSpelling>>,
}

impl KoreString {
    /// Constructs a string payload directly from raw bytes.
    #[must_use]
    pub fn from_bytes(bytes: impl Into<Arc<[u8]>>) -> Self {
        Self {
            bytes: bytes.into(),
            raw: None,
        }
    }

    /// Constructs a payload from a decoded code point string using `encoding`.
    ///
    /// For [`LiteralEncoding::Bytes`], code points above `U+00FF` are stored as a wide UTF-8
    /// payload so that `"\u0100"` stays distinct from `"\xc4\x80"`.
    #[must_use]
    pub fn from_code_points(text: &str, encoding: LiteralEncoding) -> Self {
        match encoding {
            LiteralEncoding::Utf8 => Self::from_bytes(Arc::<[u8]>::from(text.as_bytes())),
            LiteralEncoding::Bytes => {
                let mut raw_bytes = Vec::with_capacity(text.len());
                for ch in text.chars() {
                    let Ok(byte) = u8::try_from(u32::from(ch)) else {
                        return Self::wide(text);
                    };
                    raw_bytes.push(byte);
                }
                Self::from_bytes(Arc::<[u8]>::from(raw_bytes))
            }
        }
    }

    /// Constructs a wide `SortBytes` payload holding UTF-8 code points where at least one exceeds `U+00FF`.
    #[must_use]
    pub fn wide(text: &str) -> Self {
        Self {
            bytes: Arc::<[u8]>::from(text.as_bytes()),
            raw: Some(Arc::new(RawSpelling {
                written: Box::new([]),
                wide: true,
            })),
        }
    }

    /// Attaches raw-written characters outside printable ASCII at their payload byte offsets.
    #[must_use]
    pub fn with_raw_written(self, written: Vec<(usize, char)>) -> Self {
        if written.is_empty() {
            return self;
        }
        let wide = self.is_wide();
        Self {
            bytes: self.bytes,
            raw: Some(Arc::new(RawSpelling {
                written: written.into_boxed_slice(),
                wide,
            })),
        }
    }

    /// Returns `true` when this payload represents a wide `SortBytes` literal.
    #[must_use]
    pub fn is_wide(&self) -> bool {
        self.raw.as_deref().is_some_and(|raw| raw.wide)
    }

    /// Returns `(payload_offset, char)` entries for characters written raw outside printable ASCII.
    #[must_use]
    pub fn raw_written(&self) -> &[(usize, char)] {
        self.raw.as_deref().map_or(&[], |raw| &raw.written)
    }

    /// Returns the first character written raw outside printable ASCII, if any.
    #[must_use]
    pub fn raw_character(&self) -> Option<char> {
        self.raw_written().first().map(|(_, ch)| *ch)
    }

    /// Returns the underlying payload bytes.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Interprets the payload bytes as UTF-8 text.
    ///
    /// # Errors
    /// Returns [`std::str::Utf8Error`] when the payload bytes are not valid UTF-8.
    pub fn as_utf8(&self) -> Result<&str, std::str::Utf8Error> {
        std::str::from_utf8(&self.bytes)
    }

    /// Returns `true` if the payload contains zero bytes.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Returns the payload length in bytes.
    #[must_use]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }
}

impl PartialEq for KoreString {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes && self.is_wide() == other.is_wide()
    }
}

impl Eq for KoreString {}

impl PartialOrd for KoreString {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for KoreString {
    fn cmp(&self, other: &Self) -> Ordering {
        self.bytes
            .cmp(&other.bytes)
            .then_with(|| self.is_wide().cmp(&other.is_wide()))
    }
}

impl Hash for KoreString {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.bytes.hash(state);
        self.is_wide().hash(state);
    }
}

impl fmt::Debug for KoreString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.as_utf8() {
            Ok(text) if !self.is_wide() => fmt::Debug::fmt(text, f),
            Ok(text) => f.debug_tuple("KoreString::wide").field(&text).finish(),
            Err(_) => f
                .debug_tuple("KoreString")
                .field(&self.bytes.as_ref())
                .finish(),
        }
    }
}

impl From<&str> for KoreString {
    fn from(value: &str) -> Self {
        Self::from_bytes(Arc::<[u8]>::from(value.as_bytes()))
    }
}

impl From<String> for KoreString {
    fn from(value: String) -> Self {
        Self::from_bytes(Arc::<[u8]>::from(value.into_bytes()))
    }
}

impl From<Vec<u8>> for KoreString {
    fn from(value: Vec<u8>) -> Self {
        Self::from_bytes(Arc::<[u8]>::from(value))
    }
}

/// Converts arbitrary bytes into text by keeping valid UTF-8 chunks and mapping invalid bytes to `U+0000..=U+00FF`.
#[must_use]
pub fn text_from_bytes(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len());
    for chunk in bytes.utf8_chunks() {
        text.push_str(chunk.valid());
        text.extend(chunk.invalid().iter().map(|&byte| char::from(byte)));
    }
    text
}

/// Unquotes a strict KORE string literal (including surrounding quotes) into its decoded Unicode string.
///
/// Rejects raw characters outside printable ASCII (`U+0020..=U+007E`) per `kore-syntax.md`.
///
/// # Errors
/// Returns [`KoreError::Syntax`] with an exact source [`Span`] on missing quotes, invalid escapes,
/// or raw non-printable/non-ASCII characters.
pub fn unquote_strict(input: &str, base_offset: u32) -> Result<String, KoreError> {
    let body = strip_quotes(input, base_offset)?;
    let bytes = body.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if (0x20..=0x7E).contains(&b) && b != b'\\' {
            i += 1;
            continue;
        }
        if b == b'\\' {
            let mut out = String::with_capacity(body.len());
            out.push_str(&body[..i]);
            let mut offset = i;
            return finish_unquote_strict(body, &mut offset, base_offset, out);
        }
        return Err(raw_char_error(body, i, base_offset));
    }
    Ok(body.to_owned())
}

fn finish_unquote_strict(
    body: &str,
    offset: &mut usize,
    base_offset: u32,
    mut out: String,
) -> Result<String, KoreError> {
    let bytes = body.as_bytes();
    while *offset < bytes.len() {
        let chunk_start = *offset;
        while *offset < bytes.len() {
            let b = bytes[*offset];
            if (0x20..=0x7E).contains(&b) && b != b'\\' {
                *offset += 1;
            } else {
                break;
            }
        }
        if *offset > chunk_start {
            out.push_str(&body[chunk_start..*offset]);
        }
        if *offset >= bytes.len() {
            break;
        }
        if bytes[*offset] == b'\\' {
            let decoded = read_escape(body, offset, base_offset)?;
            out.push(decoded);
        } else {
            return Err(raw_char_error(body, *offset, base_offset));
        }
    }
    Ok(out)
}

fn raw_char_error(body: &str, offset: usize, base_offset: u32) -> KoreError {
    let ch = body[offset..].chars().next().unwrap_or('\0');
    let abs = base_offset.saturating_add(1).saturating_add(to_u32(offset));
    let len = to_u32(ch.len_utf8());
    let kind = if ch < ' ' || ch == '\u{7f}' {
        "raw control character in string literal"
    } else {
        "raw non-ASCII character in string literal"
    };
    KoreError::Syntax {
        span: Span::new(abs, abs.saturating_add(len)),
        message: kind.to_owned(),
    }
}

/// Unquotes a quoted KORE string literal directly into its decoded Unicode code-point sequence,
/// permitting raw characters outside printable ASCII (matching `kore-syntax.k` `KoreString` tokens).
pub(crate) fn unquote_lenient_code_points(input: &str) -> Result<String, KoreError> {
    let body = strip_quotes(input, 0)?;
    let bytes = body.as_bytes();
    let Some(first_slash) = bytes.iter().position(|&b| b == b'\\') else {
        return Ok(body.to_owned());
    };
    let mut out = String::with_capacity(body.len());
    out.push_str(&body[..first_slash]);
    let mut offset = first_slash;
    while offset < bytes.len() {
        let chunk_start = offset;
        while offset < bytes.len() && bytes[offset] != b'\\' {
            offset += 1;
        }
        if offset > chunk_start {
            out.push_str(&body[chunk_start..offset]);
        }
        if offset < bytes.len() {
            let decoded = read_escape(body, &mut offset, 0)?;
            out.push(decoded);
        }
    }
    Ok(out)
}

/// Unquotes a KORE string literal (including surrounding quotes) into a UTF-8 [`KoreString`],
/// recording any raw characters outside printable ASCII so [`spelled`] reproduces the original text.
///
/// # Errors
/// Returns [`KoreError::Syntax`] on missing quotes or malformed escapes.
pub fn unquote(input: &str) -> Result<KoreString, KoreError> {
    unquote_as(input, LiteralEncoding::Utf8)
}

/// Unquotes a KORE string literal (including surrounding quotes) using `encoding`, preserving wide
/// `SortBytes` payloads and raw-written characters for [`spelled_as`].
///
/// # Errors
/// Returns [`KoreError::Syntax`] on missing quotes or malformed escapes.
pub fn unquote_as(input: &str, encoding: LiteralEncoding) -> Result<KoreString, KoreError> {
    match unquote_payload(input, encoding) {
        Ok(Some(value)) => Ok(value),
        Ok(None) => {
            let Some(utf8) = unquote_payload(input, LiteralEncoding::Utf8)? else {
                return Ok(KoreString::wide(""));
            };
            let raw = utf8.raw_written().to_vec();
            let wide = match utf8.as_utf8() {
                Ok(text) => KoreString::wide(text),
                Err(_) => KoreString::wide(&text_from_bytes(utf8.as_bytes())),
            };
            Ok(wide.with_raw_written(raw))
        }
        Err(err) => Err(err),
    }
}

fn unquote_payload(
    input: &str,
    encoding: LiteralEncoding,
) -> Result<Option<KoreString>, KoreError> {
    let body = strip_quotes(input, 0)?;
    let mut result = Vec::with_capacity(body.len());
    let mut raw = Vec::new();
    let mut offset = 0;
    while offset < body.len() {
        let Some(ch) = body[offset..].chars().next() else {
            break;
        };
        let decoded = if ch == '\\' {
            read_escape(body, &mut offset, 0)?
        } else {
            if !UNESCAPED_RANGE.contains(&ch) {
                raw.push((result.len(), ch));
            }
            offset += ch.len_utf8();
            ch
        };
        match encoding {
            LiteralEncoding::Utf8 => {
                let mut buf = [0_u8; 4];
                result.extend_from_slice(decoded.encode_utf8(&mut buf).as_bytes());
            }
            LiteralEncoding::Bytes => {
                let Ok(byte) = u8::try_from(u32::from(decoded)) else {
                    return Ok(None);
                };
                result.push(byte);
            }
        }
    }
    Ok(Some(KoreString::from(result).with_raw_written(raw)))
}

fn strip_quotes(input: &str, base_offset: u32) -> Result<&str, KoreError> {
    if !input.starts_with('"') {
        return Err(KoreError::Syntax {
            span: Span::new(base_offset, base_offset.saturating_add(1)),
            message: "expected opening quote".to_owned(),
        });
    }
    if input.len() < 2 || !input.ends_with('"') {
        let end = base_offset.saturating_add(to_u32(input.len()));
        return Err(KoreError::Syntax {
            span: Span::new(base_offset, end),
            message: "expected closing quote".to_owned(),
        });
    }
    Ok(&input[1..input.len() - 1])
}

fn read_escape(body: &str, offset: &mut usize, base_offset: u32) -> Result<char, KoreError> {
    let slash_offset = *offset;
    *offset += 1;
    let abs_slash = base_offset
        .saturating_add(1)
        .saturating_add(to_u32(slash_offset));
    let Some(escape) = body[*offset..].chars().next() else {
        return Err(KoreError::Syntax {
            span: Span::new(abs_slash, abs_slash.saturating_add(1)),
            message: "truncated escape sequence".to_owned(),
        });
    };
    *offset += escape.len_utf8();
    if let Some(&(ch, _)) = NAMED_ESCAPES.iter().find(|(_, letter)| *letter == escape) {
        return Ok(ch);
    }
    if let Some(&(_, digits)) = HEX_ESCAPES.iter().find(|(letter, _)| *letter == escape) {
        let end = offset.saturating_add(digits);
        let Some(hex_bytes) = body.as_bytes().get(*offset..end) else {
            let abs_end = base_offset
                .saturating_add(1)
                .saturating_add(to_u32(body.len()));
            return Err(KoreError::Syntax {
                span: Span::new(abs_slash, abs_end),
                message: "truncated Unicode escape".to_owned(),
            });
        };
        let abs_end = base_offset.saturating_add(1).saturating_add(to_u32(end));
        if !hex_bytes.iter().all(u8::is_ascii_hexdigit) {
            return Err(KoreError::Syntax {
                span: Span::new(abs_slash, abs_end),
                message: "invalid hexadecimal escape".to_owned(),
            });
        }
        let hex = &body[*offset..end];
        let code_point = u32::from_str_radix(hex, 16).map_err(|_| KoreError::Syntax {
            span: Span::new(abs_slash, abs_end),
            message: "invalid hexadecimal escape".to_owned(),
        })?;
        let ch = char::from_u32(code_point).ok_or_else(|| KoreError::Syntax {
            span: Span::new(abs_slash, abs_end),
            message: "invalid Unicode scalar value in escape".to_owned(),
        })?;
        *offset = end;
        return Ok(ch);
    }
    let abs_end = base_offset
        .saturating_add(1)
        .saturating_add(to_u32(*offset));
    Err(KoreError::Syntax {
        span: Span::new(abs_slash, abs_end),
        message: format!("unknown string escape `\\{escape}`"),
    })
}

/// Formats a decoded string as a canonical quoted KORE string literal.
#[must_use]
pub fn quote_str(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    let _ = write_quoted_str(text, &mut out);
    out
}

/// Writes a decoded string as a canonical quoted KORE string literal directly to `out`.
///
/// # Errors
/// Returns [`fmt::Error`] if writing to `out` fails.
pub fn write_quoted_str(text: &str, out: &mut (impl fmt::Write + ?Sized)) -> fmt::Result {
    out.write_char('"')?;
    let bytes = text.as_bytes();
    let mut start = 0;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if (0x20..=0x7E).contains(&b) && b != b'"' && b != b'\\' {
            i += 1;
            continue;
        }
        if i > start {
            out.write_str(&text[start..i])?;
        }
        let ch = text[i..].chars().next().unwrap_or('\0');
        write_quoted_char(ch, out)?;
        i += ch.len_utf8();
        start = i;
    }
    if start < bytes.len() {
        out.write_str(&text[start..])?;
    }
    out.write_char('"')
}

/// Formats a UTF-8 [`KoreString`] as a canonical quoted KORE string literal.
#[must_use]
pub fn quote(value: &KoreString) -> String {
    quote_as(value, LiteralEncoding::Utf8)
}

/// Formats a [`KoreString`] as a canonical quoted KORE string literal using `encoding`.
#[must_use]
pub fn quote_as(value: &KoreString, encoding: LiteralEncoding) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    let _ = write_literal(value, encoding, &[], &mut out);
    out
}

/// Formats a UTF-8 [`KoreString`] preserving raw-written non-ASCII/control characters.
#[must_use]
pub fn spelled(value: &KoreString) -> String {
    spelled_as(value, LiteralEncoding::Utf8)
}

/// Formats a [`KoreString`] using `encoding` while preserving raw-written characters verbatim.
#[must_use]
pub fn spelled_as(value: &KoreString, encoding: LiteralEncoding) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    let _ = write_spelled_as(value, encoding, &mut out);
    out
}

/// Writes a [`KoreString`] using `encoding` and preserving raw-written characters directly to `out`.
///
/// # Errors
/// Returns [`fmt::Error`] if writing to `out` fails.
pub fn write_spelled_as(
    value: &KoreString,
    encoding: LiteralEncoding,
    out: &mut (impl fmt::Write + ?Sized),
) -> fmt::Result {
    write_literal(value, encoding, value.raw_written(), out)
}

fn write_literal(
    value: &KoreString,
    encoding: LiteralEncoding,
    raw: &[(usize, char)],
    out: &mut (impl fmt::Write + ?Sized),
) -> fmt::Result {
    out.write_char('"')?;
    let mut raw_iter = raw.iter().peekable();
    match encoding {
        LiteralEncoding::Bytes if !value.is_wide() => {
            for (offset, &byte) in value.as_bytes().iter().enumerate() {
                emit_char(&mut raw_iter, offset, char::from(byte), out)?;
            }
        }
        LiteralEncoding::Bytes | LiteralEncoding::Utf8 => match value.as_utf8() {
            Ok(text) => {
                for (offset, ch) in text.char_indices() {
                    emit_char(&mut raw_iter, offset, ch, out)?;
                }
            }
            Err(_) => {
                for ch in text_from_bytes(value.as_bytes()).chars() {
                    write_quoted_char(ch, out)?;
                }
            }
        },
    }
    out.write_char('"')
}

fn emit_char(
    raw_iter: &mut std::iter::Peekable<std::slice::Iter<'_, (usize, char)>>,
    offset: usize,
    ch: char,
    out: &mut (impl fmt::Write + ?Sized),
) -> fmt::Result {
    while raw_iter.next_if(|(at, _)| *at < offset).is_some() {}
    if raw_iter
        .next_if(|(at, written)| *at == offset && *written == ch)
        .is_some()
    {
        out.write_char(ch)
    } else {
        write_quoted_char(ch, out)
    }
}

fn write_quoted_char(ch: char, out: &mut (impl fmt::Write + ?Sized)) -> fmt::Result {
    if let Some(&(_, letter)) = NAMED_ESCAPES.iter().find(|(named, _)| *named == ch) {
        out.write_char('\\')?;
        out.write_char(letter)
    } else if UNESCAPED_RANGE.contains(&ch) {
        out.write_char(ch)
    } else {
        let code = u32::from(ch);
        if code <= 0xFF {
            write!(out, "\\x{code:02x}")
        } else if code <= 0xFFFF {
            write!(out, "\\u{code:04x}")
        } else {
            write!(out, "\\U{code:08x}")
        }
    }
}

fn to_u32(value: usize) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}
