//! Single-pass zero-dependency JSON parser and serializer targeting compact native [`Term`]s.
//!
//! Converts JSON text directly into `JsonNull`, `JsonBool`, `JsonInt`, `JsonString`, `JsonList`,
//! `JsonObject`, and `JsonMember` terms (backed by [`SmallInt`] and `Box<[Term]>`), and
//! serializes those terms directly back to canonical JSON text without constructing intermediate
//! DOM trees.

use std::fmt::Write as _;
use std::sync::Arc;

use kayo_hooks::SmallInt;

use crate::native::symbol::{SortId, Symbol, SymbolFlags, SymbolTable};
use crate::native::term::{Term, TermKind};
use crate::request::SymbolicError;

/// Interned sorts and constructor symbols representing JSON values as compact native [`Term`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonSymbolMap {
    /// Target JSON sort (`SortJSON`).
    pub sort_json: SortId,
    /// Builtin boolean sort (`SortBool`).
    pub sort_bool: SortId,
    /// Builtin integer sort (`SortInt`).
    pub sort_int: SortId,
    /// Builtin string sort (`SortString`).
    pub sort_string: SortId,
    /// Builtin list sort carrying `SortJSON` elements for `JsonList`.
    pub sort_json_list: SortId,
    /// Builtin list sort carrying `SortJSONMember` elements for `JsonObject`.
    pub sort_json_object: SortId,
    /// Member pair sort (`SortJSONMember`).
    pub sort_json_member: SortId,
    /// 0-ary `JsonNull` constructor symbol (`() -> SortJSON`).
    pub json_null: Symbol,
    /// 1-ary `JsonBool` constructor symbol (`(SortBool) -> SortJSON`).
    pub json_bool: Symbol,
    /// 1-ary `JsonInt` constructor symbol (`(SortInt) -> SortJSON`).
    pub json_int: Symbol,
    /// 1-ary `JsonString` constructor symbol (`(SortString) -> SortJSON`).
    pub json_string: Symbol,
    /// 1-ary `JsonList` constructor symbol (`(SortJSONList) -> SortJSON`).
    pub json_list: Symbol,
    /// 1-ary `JsonObject` constructor symbol (`(SortJSONObject) -> SortJSON`).
    pub json_object: Symbol,
    /// 2-ary `JsonMember` constructor symbol (`(SortString, SortJSON) -> SortJSONMember`).
    pub json_member: Symbol,
}

impl JsonSymbolMap {
    /// Interns standard K JSON sorts and constructor symbols into `table`.
    #[must_use]
    pub fn intern_standard(table: &mut SymbolTable) -> Self {
        let sort_json = table.intern_sort("SortJSON").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_int = table.intern_sort("SortInt").id();
        let sort_string = table.intern_sort("SortString").id();
        let sort_json_list = table.intern_sort("SortJSONList").id();
        let sort_json_object = table.intern_sort("SortJSONObject").id();
        let sort_json_member = table.intern_sort("SortJSONMember").id();

        let json_null = table.intern_symbol(
            "LblJSONnull",
            &[],
            sort_json,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let json_bool = table.intern_symbol(
            "LblJSONbool",
            &[sort_bool],
            sort_json,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let json_int = table.intern_symbol(
            "LblJSONint",
            &[sort_int],
            sort_json,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let json_string = table.intern_symbol(
            "LblJSONstring",
            &[sort_string],
            sort_json,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let json_list = table.intern_symbol(
            "LblJSONList",
            &[sort_json_list],
            sort_json,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let json_object = table.intern_symbol(
            "LblJSONObject",
            &[sort_json_object],
            sort_json,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let json_member = table.intern_symbol(
            "LblJSONMember",
            &[sort_string, sort_json],
            sort_json_member,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        Self {
            sort_json,
            sort_bool,
            sort_int,
            sort_string,
            sort_json_list,
            sort_json_object,
            sort_json_member,
            json_null,
            json_bool,
            json_int,
            json_string,
            json_list,
            json_object,
            json_member,
        }
    }

    /// Validates that every symbol and sort in this map belongs to `table`'s epoch and exists.
    ///
    /// # Errors
    /// Returns [`SymbolicError::InvalidRequest`] if any sort is missing or any symbol comes from
    /// a different [`crate::native::symbol::DefinitionEpoch`].
    pub fn validate_against(&self, table: &SymbolTable) -> Result<(), SymbolicError> {
        let epoch = table.epoch();
        let symbols = [
            &self.json_null,
            &self.json_bool,
            &self.json_int,
            &self.json_string,
            &self.json_list,
            &self.json_object,
            &self.json_member,
        ];
        for symbol in symbols {
            if symbol.epoch() != epoch {
                return Err(SymbolicError::InvalidRequest(format!(
                    "JSON symbol `{}` epoch mismatch with symbol table",
                    symbol.name()
                )));
            }
        }
        let sorts = [
            self.sort_json,
            self.sort_bool,
            self.sort_int,
            self.sort_string,
            self.sort_json_list,
            self.sort_json_object,
            self.sort_json_member,
        ];
        for sort in sorts {
            if table.sort(sort).is_none() {
                return Err(SymbolicError::InvalidRequest(format!(
                    "JSON sort id `{sort:?}` is not registered in symbol table"
                )));
            }
        }
        Ok(())
    }
}

/// Parses RFC 8259 JSON text directly into a compact native [`Term`] in a single iterative pass.
///
/// Supports `null`, booleans, arbitrary-precision integers (via [`SmallInt`]), strings with full
/// JSON escape and UTF-16 surrogate-pair decoding, arrays (`JsonList`), and objects (`JsonObject`
/// of `JsonMember` entries).
///
/// # Errors
/// Returns [`SymbolicError::InvalidRequest`] on malformed JSON syntax, unsupported fractional or
/// exponent numbers, or epoch mismatch against `table`.
pub fn parse_json_to_term(
    input: &str,
    json_symbols: &JsonSymbolMap,
    table: &SymbolTable,
) -> Result<Term, SymbolicError> {
    json_symbols.validate_against(table)?;

    let mut parser = JsonParser::new(input);
    let mut stack: Vec<OpenContainer> = Vec::new();
    let mut current_value: Option<Term> = None;

    loop {
        let value = if let Some(ready) = current_value.take() {
            ready
        } else {
            let Some(parsed) = parse_next_json_value(&mut parser, json_symbols, &mut stack)? else {
                continue;
            };
            parsed
        };

        match attach_parsed_value(&mut parser, json_symbols, &mut stack, value)? {
            AttachStep::RootDone(root) => return Ok(root),
            AttachStep::NeedNextValue => {}
            AttachStep::ClosedContainer(container) => {
                current_value = Some(container);
            }
        }
    }
}

enum AttachStep {
    RootDone(Term),
    NeedNextValue,
    ClosedContainer(Term),
}

fn parse_next_json_value(
    parser: &mut JsonParser<'_>,
    json_symbols: &JsonSymbolMap,
    stack: &mut Vec<OpenContainer>,
) -> Result<Option<Term>, SymbolicError> {
    parser.skip_ws();
    let Some(byte) = parser.peek_byte() else {
        return Err(json_syntax_error(parser.pos, "unexpected end of JSON input"));
    };

    let term = match byte {
        b'[' => {
            parser.pos += 1;
            parser.skip_ws();
            if parser.peek_byte() == Some(b']') {
                parser.pos += 1;
                build_json_list(json_symbols, Vec::new())
            } else {
                stack.push(OpenContainer::Array { items: Vec::new() });
                return Ok(None);
            }
        }
        b'{' => {
            parser.pos += 1;
            parser.skip_ws();
            if parser.peek_byte() == Some(b'}') {
                parser.pos += 1;
                build_json_object(json_symbols, Vec::new())
            } else {
                let key = parser.parse_string_arc()?;
                parser.skip_ws();
                parser.expect_byte(b':')?;
                stack.push(OpenContainer::Object {
                    members: Vec::new(),
                    pending_key: Some(key),
                });
                return Ok(None);
            }
        }
        b'"' => {
            let s = parser.parse_string_arc()?;
            Term::application(
                json_symbols.json_string.clone(),
                [Term::string_literal(json_symbols.sort_string, s)],
            )
        }
        b't' => {
            parser.expect_bytes(b"true")?;
            Term::application(
                json_symbols.json_bool.clone(),
                [Term::bool_literal(json_symbols.sort_bool, true)],
            )
        }
        b'f' => {
            parser.expect_bytes(b"false")?;
            Term::application(
                json_symbols.json_bool.clone(),
                [Term::bool_literal(json_symbols.sort_bool, false)],
            )
        }
        b'n' => {
            parser.expect_bytes(b"null")?;
            Term::application(json_symbols.json_null.clone(), [])
        }
        b'-' | b'0'..=b'9' => {
            let num = parser.parse_int()?;
            Term::application(
                json_symbols.json_int.clone(),
                [Term::int_literal(json_symbols.sort_int, num)],
            )
        }
        _ => {
            return Err(json_syntax_error(parser.pos, "unexpected token in JSON"));
        }
    };
    Ok(Some(term))
}

fn attach_parsed_value(
    parser: &mut JsonParser<'_>,
    json_symbols: &JsonSymbolMap,
    stack: &mut Vec<OpenContainer>,
    value: Term,
) -> Result<AttachStep, SymbolicError> {
    let container_closed = match stack.last_mut() {
        None => {
            parser.skip_ws();
            if parser.pos != parser.bytes.len() {
                return Err(json_syntax_error(
                    parser.pos,
                    "trailing characters after JSON value",
                ));
            }
            return Ok(AttachStep::RootDone(value));
        }
        Some(OpenContainer::Array { items }) => {
            items.push(value);
            parser.skip_ws();
            match parser.peek_byte() {
                Some(b',') => {
                    parser.pos += 1;
                    false
                }
                Some(b']') => {
                    parser.pos += 1;
                    true
                }
                _ => {
                    return Err(json_syntax_error(
                        parser.pos,
                        "expected `,` or `]` in JSON array",
                    ));
                }
            }
        }
        Some(OpenContainer::Object {
            members,
            pending_key,
        }) => {
            let Some(key) = pending_key.take() else {
                return Err(SymbolicError::Engine(
                    "JSON object parser missing pending member key".to_owned(),
                ));
            };
            members.push(build_json_member(json_symbols, key, value));
            parser.skip_ws();
            match parser.peek_byte() {
                Some(b',') => {
                    parser.pos += 1;
                    parser.skip_ws();
                    let next_key = parser.parse_string_arc()?;
                    parser.skip_ws();
                    parser.expect_byte(b':')?;
                    *pending_key = Some(next_key);
                    false
                }
                Some(b'}') => {
                    parser.pos += 1;
                    true
                }
                _ => {
                    return Err(json_syntax_error(
                        parser.pos,
                        "expected `,` or `}` in JSON object",
                    ));
                }
            }
        }
    };

    if !container_closed {
        return Ok(AttachStep::NeedNextValue);
    }

    match stack.pop() {
        Some(OpenContainer::Array { items }) => Ok(AttachStep::ClosedContainer(build_json_list(
            json_symbols,
            items,
        ))),
        Some(OpenContainer::Object { members, .. }) => Ok(AttachStep::ClosedContainer(
            build_json_object(json_symbols, members),
        )),
        None => Err(SymbolicError::Engine(
            "JSON parser container stack underflow".to_owned(),
        )),
    }
}

/// Serializes a compact native JSON [`Term`] directly into a canonical JSON [`String`] in one
/// iterative pass without intermediate DOM allocations.
///
/// # Errors
/// Returns [`SymbolicError::InvalidRequest`] if `term` or any nested node does not conform to
/// `json_symbols`.
pub fn term_to_json_string(
    term: &Term,
    json_symbols: &JsonSymbolMap,
) -> Result<String, SymbolicError> {
    let mut out = String::new();
    write_json_term(term, json_symbols, &mut out)?;
    Ok(out)
}

enum SerializeOp<'a> {
    Term(&'a Term),
    Member(&'a Term),
    Literal(&'static str),
}

/// Appends the canonical JSON serialization of `term` directly into `out` in a single pass.
///
/// # Errors
/// Returns [`SymbolicError::InvalidRequest`] if `term` or any nested node does not conform to
/// `json_symbols`.
pub fn write_json_term(
    term: &Term,
    json_symbols: &JsonSymbolMap,
    out: &mut String,
) -> Result<(), SymbolicError> {
    let mut stack = vec![SerializeOp::Term(term)];
    while let Some(op) = stack.pop() {
        match op {
            SerializeOp::Literal(lit) => out.push_str(lit),
            SerializeOp::Member(member) => {
                write_json_member(member, json_symbols, out, &mut stack)?;
            }
            SerializeOp::Term(node) => {
                let TermKind::Application { symbol, args } = node.kind() else {
                    return Err(SymbolicError::InvalidRequest(
                        "expected JSON constructor application term".to_owned(),
                    ));
                };
                write_json_application(symbol, args, json_symbols, out, &mut stack)?;
            }
        }
    }
    Ok(())
}

fn write_json_member<'a>(
    member: &'a Term,
    json_symbols: &JsonSymbolMap,
    out: &mut String,
    stack: &mut Vec<SerializeOp<'a>>,
) -> Result<(), SymbolicError> {
    let TermKind::Application { symbol, args } = member.kind() else {
        return Err(SymbolicError::InvalidRequest(
            "expected JsonMember application inside JsonObject".to_owned(),
        ));
    };
    if symbol != &json_symbols.json_member || args.len() != 2 {
        return Err(SymbolicError::InvalidRequest(format!(
            "expected 2-ary JsonMember `{}` inside JsonObject",
            json_symbols.json_member.name()
        )));
    }
    let TermKind::String(key) = args[0].kind() else {
        return Err(SymbolicError::InvalidRequest(
            "JsonMember key must be a String literal term".to_owned(),
        ));
    };
    write_json_escaped_str(key, out);
    out.push(':');
    stack.push(SerializeOp::Term(&args[1]));
    Ok(())
}

fn write_json_application<'a>(
    symbol: &Symbol,
    args: &'a [Term],
    json_symbols: &JsonSymbolMap,
    out: &mut String,
    stack: &mut Vec<SerializeOp<'a>>,
) -> Result<(), SymbolicError> {
    if symbol == &json_symbols.json_null {
        if !args.is_empty() {
            return Err(SymbolicError::InvalidRequest(
                "JsonNull must have 0 arguments".to_owned(),
            ));
        }
        out.push_str("null");
        return Ok(());
    }
    if symbol == &json_symbols.json_bool {
        if let [arg] = args
            && let TermKind::Bool(flag) = arg.kind()
        {
            out.push_str(if *flag { "true" } else { "false" });
            return Ok(());
        }
        return Err(SymbolicError::InvalidRequest(
            "JsonBool must wrap a single Bool literal term".to_owned(),
        ));
    }
    if symbol == &json_symbols.json_int {
        if let [arg] = args
            && let TermKind::Int(value) = arg.kind()
        {
            let _ = write!(out, "{value}");
            return Ok(());
        }
        return Err(SymbolicError::InvalidRequest(
            "JsonInt must wrap a single Int literal term".to_owned(),
        ));
    }
    if symbol == &json_symbols.json_string {
        if let [arg] = args
            && let TermKind::String(text) = arg.kind()
        {
            write_json_escaped_str(text, out);
            return Ok(());
        }
        return Err(SymbolicError::InvalidRequest(
            "JsonString must wrap a single String literal term".to_owned(),
        ));
    }
    if symbol == &json_symbols.json_list {
        if let [arg] = args
            && let TermKind::BuiltinList { items, .. } = arg.kind()
        {
            out.push('[');
            stack.push(SerializeOp::Literal("]"));
            for (idx, item) in items.iter().enumerate().rev() {
                stack.push(SerializeOp::Term(item));
                if idx > 0 {
                    stack.push(SerializeOp::Literal(","));
                }
            }
            return Ok(());
        }
        return Err(SymbolicError::InvalidRequest(
            "JsonList must wrap a single BuiltinList term".to_owned(),
        ));
    }
    if symbol == &json_symbols.json_object {
        if let [arg] = args
            && let TermKind::BuiltinList { items, .. } = arg.kind()
        {
            out.push('{');
            stack.push(SerializeOp::Literal("}"));
            for (idx, member) in items.iter().enumerate().rev() {
                stack.push(SerializeOp::Member(member));
                if idx > 0 {
                    stack.push(SerializeOp::Literal(","));
                }
            }
            return Ok(());
        }
        return Err(SymbolicError::InvalidRequest(
            "JsonObject must wrap a single BuiltinList of JsonMember terms".to_owned(),
        ));
    }
    Err(SymbolicError::InvalidRequest(format!(
        "unsupported non-JSON symbol `{}` in JSON serialization",
        symbol.name()
    )))
}

enum OpenContainer {
    Array {
        items: Vec<Term>,
    },
    Object {
        members: Vec<Term>,
        pending_key: Option<Arc<str>>,
    },
}

fn build_json_list(json_symbols: &JsonSymbolMap, items: Vec<Term>) -> Term {
    let list_term = Term::builtin_list(json_symbols.sort_json_list, items.into_boxed_slice());
    Term::application(json_symbols.json_list.clone(), [list_term])
}

fn build_json_object(json_symbols: &JsonSymbolMap, members: Vec<Term>) -> Term {
    let list_term = Term::builtin_list(json_symbols.sort_json_object, members.into_boxed_slice());
    Term::application(json_symbols.json_object.clone(), [list_term])
}

fn build_json_member(json_symbols: &JsonSymbolMap, key: Arc<str>, value: Term) -> Term {
    Term::application(
        json_symbols.json_member.clone(),
        [Term::string_literal(json_symbols.sort_string, key), value],
    )
}

struct JsonParser<'a> {
    input: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    const fn new(input: &'a str) -> Self {
        Self {
            input,
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn peek_byte(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(&byte) = self.bytes.get(self.pos) {
            if matches!(byte, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), SymbolicError> {
        if self.peek_byte() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(json_syntax_error(
                self.pos,
                &format!("expected `{}`", char::from(expected)),
            ))
        }
    }

    fn expect_bytes(&mut self, expected: &[u8]) -> Result<(), SymbolicError> {
        let end = self.pos.saturating_add(expected.len());
        if self.bytes.get(self.pos..end) == Some(expected) {
            self.pos = end;
            Ok(())
        } else {
            Err(json_syntax_error(self.pos, "unexpected JSON literal"))
        }
    }

    fn parse_int(&mut self) -> Result<SmallInt, SymbolicError> {
        let start = self.pos;
        if self.peek_byte() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek_byte() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek_byte(), Some(b'0'..=b'9')) {
                    return Err(json_syntax_error(
                        self.pos,
                        "leading zeros are not permitted in JSON numbers",
                    ));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek_byte(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(json_syntax_error(
                    self.pos,
                    "expected digit in JSON integer",
                ));
            }
        }

        if matches!(self.peek_byte(), Some(b'.' | b'e' | b'E')) {
            return Err(json_syntax_error(
                self.pos,
                "floating-point and exponent JSON numbers are not supported as JsonInt",
            ));
        }

        let slice = &self.input[start..self.pos];
        if let Ok(small) = slice.parse::<i64>() {
            return Ok(SmallInt::Inline(small));
        }
        SmallInt::parse_radix(slice, 10).map_err(SymbolicError::from)
    }

    fn parse_string_arc(&mut self) -> Result<Arc<str>, SymbolicError> {
        self.expect_byte(b'"')?;
        let start = self.pos;

        while let Some(&byte) = self.bytes.get(self.pos) {
            if byte == b'"' {
                let raw = &self.input[start..self.pos];
                self.pos += 1;
                return Ok(Arc::from(raw));
            }
            if byte == b'\\' {
                let mut out = String::from(&self.input[start..self.pos]);
                return self.parse_escaped_string_tail(&mut out);
            }
            if byte < 0x20 {
                return Err(json_syntax_error(
                    self.pos,
                    "unescaped control character in JSON string",
                ));
            }
            self.pos += 1;
        }

        Err(json_syntax_error(self.pos, "unterminated JSON string"))
    }

    fn parse_escaped_string_tail(&mut self, out: &mut String) -> Result<Arc<str>, SymbolicError> {
        let mut chunk_start = self.pos;
        while let Some(&byte) = self.bytes.get(self.pos) {
            if byte == b'"' {
                if chunk_start < self.pos {
                    out.push_str(&self.input[chunk_start..self.pos]);
                }
                self.pos += 1;
                return Ok(Arc::from(out.as_str()));
            }
            if byte == b'\\' {
                if chunk_start < self.pos {
                    out.push_str(&self.input[chunk_start..self.pos]);
                }
                self.pos += 1;
                self.parse_escape_sequence(out)?;
                chunk_start = self.pos;
                continue;
            }
            if byte < 0x20 {
                return Err(json_syntax_error(
                    self.pos,
                    "unescaped control character in JSON string",
                ));
            }
            self.pos += 1;
        }

        Err(json_syntax_error(self.pos, "unterminated JSON string"))
    }

    fn parse_escape_sequence(&mut self, out: &mut String) -> Result<(), SymbolicError> {
        let Some(esc) = self.peek_byte() else {
            return Err(json_syntax_error(
                self.pos,
                "unterminated escape sequence in JSON string",
            ));
        };
        self.pos += 1;
        match esc {
            b'"' => out.push('"'),
            b'\\' => out.push('\\'),
            b'/' => out.push('/'),
            b'b' => out.push('\u{0008}'),
            b'f' => out.push('\u{000C}'),
            b'n' => out.push('\n'),
            b'r' => out.push('\r'),
            b't' => out.push('\t'),
            b'u' => {
                let code_unit = self.parse_hex4()?;
                if (0xD800..=0xDBFF).contains(&code_unit) {
                    self.expect_bytes(b"\\u")?;
                    let low = self.parse_hex4()?;
                    if !(0xDC00..=0xDFFF).contains(&low) {
                        return Err(json_syntax_error(
                            self.pos,
                            "expected low surrogate after high surrogate in JSON string",
                        ));
                    }
                    let scalar = 0x1_0000
                        + ((u32::from(code_unit - 0xD800) << 10) | u32::from(low - 0xDC00));
                    let ch = char::from_u32(scalar).ok_or_else(|| {
                        json_syntax_error(self.pos, "invalid UTF-16 surrogate pair in JSON string")
                    })?;
                    out.push(ch);
                } else if (0xDC00..=0xDFFF).contains(&code_unit) {
                    return Err(json_syntax_error(
                        self.pos,
                        "unexpected lone low surrogate in JSON string",
                    ));
                } else {
                    let ch = char::from_u32(u32::from(code_unit)).ok_or_else(|| {
                        json_syntax_error(self.pos, "invalid Unicode escape in JSON string")
                    })?;
                    out.push(ch);
                }
            }
            _ => {
                return Err(json_syntax_error(
                    self.pos.saturating_sub(1),
                    "invalid escape character in JSON string",
                ));
            }
        }
        Ok(())
    }

    fn parse_hex4(&mut self) -> Result<u16, SymbolicError> {
        if self.pos.saturating_add(4) > self.bytes.len() {
            return Err(json_syntax_error(
                self.pos,
                "truncated \\uXXXX escape in JSON string",
            ));
        }
        let mut value = 0_u16;
        for _ in 0..4 {
            let digit = match self.bytes[self.pos] {
                b @ b'0'..=b'9' => u16::from(b - b'0'),
                b @ b'a'..=b'f' => u16::from(b - b'a') + 10,
                b @ b'A'..=b'F' => u16::from(b - b'A') + 10,
                _ => {
                    return Err(json_syntax_error(
                        self.pos,
                        "invalid hex digit in \\uXXXX escape",
                    ));
                }
            };
            value = (value << 4) | digit;
            self.pos += 1;
        }
        Ok(value)
    }
}

fn write_json_escaped_str(value: &str, out: &mut String) {
    out.push('"');
    let bytes = value.as_bytes();
    let mut chunk_start = 0_usize;
    for (idx, &byte) in bytes.iter().enumerate() {
        let replacement = match byte {
            b'"' => Some("\\\""),
            b'\\' => Some("\\\\"),
            0x08 => Some("\\b"),
            0x0C => Some("\\f"),
            b'\n' => Some("\\n"),
            b'\r' => Some("\\r"),
            b'\t' => Some("\\t"),
            0x00..=0x1F => None,
            _ => continue,
        };
        if chunk_start < idx {
            out.push_str(&value[chunk_start..idx]);
        }
        if let Some(escaped) = replacement {
            out.push_str(escaped);
        } else {
            let _ = write!(out, "\\u{byte:04x}");
        }
        chunk_start = idx + 1;
    }
    if chunk_start < bytes.len() {
        out.push_str(&value[chunk_start..]);
    }
    out.push('"');
}

fn json_syntax_error(byte_offset: usize, detail: &str) -> SymbolicError {
    SymbolicError::InvalidRequest(format!("JSON syntax error at byte {byte_offset}: {detail}"))
}

#[cfg(test)]
mod tests {
    use kayo_hooks::SmallInt;

    use crate::native::json_builtin::{JsonSymbolMap, parse_json_to_term, term_to_json_string};
    use crate::native::symbol::{DefinitionEpoch, SymbolTable};
    use crate::native::term::TermKind;

    #[test]
    fn single_pass_json_round_trip_handles_all_primitives_big_ints_escapes_and_nesting() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(42));
        let symbols = JsonSymbolMap::intern_standard(&mut table);

        let input = r#"{
            "null": null,
            "yes": true,
            "no": false,
            "zero": 0,
            "neg": -42,
            "big": 1234567890123456789012345678901234567890,
            "neg_big": -9876543210987654321098765432109876543210,
            "escaped": "line1\nline2\t\"quote\"\\slash\u0001\uD83D\uDE80",
            "empty_arr": [],
            "empty_obj": {},
            "nested": [1, [true, {"k": "v", "list": [null, -7]}]]
        }"#;

        let term = parse_json_to_term(input, &symbols, &table).expect("valid JSON parses cleanly");
        assert!(term.is_ground());
        assert!(term.is_constructor_like());

        let canonical = term_to_json_string(&term, &symbols).expect("JSON term serializes");
        assert_eq!(
            canonical,
            "{\"null\":null,\"yes\":true,\"no\":false,\"zero\":0,\"neg\":-42,\"big\":1234567890123456789012345678901234567890,\"neg_big\":-9876543210987654321098765432109876543210,\"escaped\":\"line1\\nline2\\t\\\"quote\\\"\\\\slash\\u0001\u{1F680}\",\"empty_arr\":[],\"empty_obj\":{},\"nested\":[1,[true,{\"k\":\"v\",\"list\":[null,-7]}]]}"
        );

        let reparsed =
            parse_json_to_term(&canonical, &symbols, &table).expect("canonical JSON reparses");
        assert_eq!(term, reparsed);
    }

    #[test]
    fn big_integer_uses_small_int_payload_directly() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(43));
        let symbols = JsonSymbolMap::intern_standard(&mut table);

        let big_str = "340282366920938463463374607431768211456";
        let term = parse_json_to_term(big_str, &symbols, &table).expect("big integer parses");
        let TermKind::Application { symbol, args } = term.kind() else {
            panic!("expected JsonInt application");
        };
        assert_eq!(symbol, &symbols.json_int);
        let TermKind::Int(parsed_int) = args[0].kind() else {
            panic!("expected SmallInt argument");
        };
        let expected = SmallInt::parse_radix(big_str, 10).expect("expected SmallInt parses");
        assert_eq!(parsed_int, &expected);
        assert_eq!(
            term_to_json_string(&term, &symbols).expect("big int serializes"),
            big_str
        );
    }

    #[test]
    fn malformed_json_inputs_are_rejected() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(44));
        let symbols = JsonSymbolMap::intern_standard(&mut table);

        let invalid_cases = [
            "",
            "   ",
            "nul",
            "true false",
            "[1,]",
            "{\"a\": 1,}",
            "{1: \"a\"}",
            "01",
            "-",
            "1.5",
            "1e10",
            "\"unterminated",
            "\"raw\nnewline\"",
            "\"\\x20\"",
            "\"\\uD800\"",
            "\"\\uDC00\"",
            "\"\\uD800\\u0041\"",
            "[1, 2",
            "{\"a\": 1",
        ];

        for case in invalid_cases {
            assert!(
                parse_json_to_term(case, &symbols, &table).is_err(),
                "expected malformed JSON `{case}` to fail"
            );
        }
    }

    #[test]
    fn epoch_mismatch_between_symbol_map_and_table_is_rejected() {
        let mut table_a = SymbolTable::new(DefinitionEpoch::new(50));
        let table_b = SymbolTable::new(DefinitionEpoch::new(51));
        let symbols_a = JsonSymbolMap::intern_standard(&mut table_a);

        assert!(parse_json_to_term("null", &symbols_a, &table_b).is_err());
    }
}
