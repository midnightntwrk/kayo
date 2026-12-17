//! Pure `BOOL.*`, `STRING.*`, and `BYTES.*` domain operations over [`SmallInt`].

use num_bigint::{BigInt, BigUint};
use serde::{Deserialize, Serialize};

use crate::{HookError, SmallInt};

/// Default byte-length ceiling (`64 MiB`) for operations whose output length is controlled by an
/// integer argument (`pad_left`, `pad_right`, `int_to_bytes`).
pub const MAX_BYTES_RESULT_LEN: usize = 64 * 1024 * 1024;

/// Byte order for integer/byte conversions (`BYTES.bytes2int`, `BYTES.int2bytes`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Endianness {
    /// Most-significant byte first (`BE`).
    Big,
    /// Least-significant byte first (`LE`).
    Little,
}

/// Sign interpretation for `BYTES.bytes2int`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Signedness {
    /// Two's-complement signed integer (`Signed`).
    Signed,
    /// Non-negative unsigned integer (`Unsigned`).
    Unsigned,
}

/// Character encodings supported by Reference-K `BYTES.encodeBytes` / `BYTES.decodeBytes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ByteEncoding {
    /// `UTF-8`.
    Utf8,
    /// `UTF-16LE`.
    Utf16Le,
    /// `UTF-16BE`.
    Utf16Be,
    /// `UTF-32LE`.
    Utf32Le,
    /// `UTF-32BE`.
    Utf32Be,
}

impl ByteEncoding {
    /// Parses a Reference-K encoding name (`UTF-8`, `UTF-16LE`, `UTF-16BE`, `UTF-32LE`,
    /// `UTF-32BE`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::InvalidEncoding`] for any unlisted encoding name.
    pub fn from_k_name(name: &str) -> Result<Self, HookError> {
        match name {
            "UTF-8" => Ok(Self::Utf8),
            "UTF-16LE" => Ok(Self::Utf16Le),
            "UTF-16BE" => Ok(Self::Utf16Be),
            "UTF-32LE" => Ok(Self::Utf32Le),
            "UTF-32BE" => Ok(Self::Utf32Be),
            _ => Err(HookError::InvalidEncoding(format!(
                "unsupported encoding `{name}`"
            ))),
        }
    }

    /// Returns the canonical Reference-K encoding name.
    #[must_use]
    pub const fn as_k_name(self) -> &'static str {
        match self {
            Self::Utf8 => "UTF-8",
            Self::Utf16Le => "UTF-16LE",
            Self::Utf16Be => "UTF-16BE",
            Self::Utf32Le => "UTF-32LE",
            Self::Utf32Be => "UTF-32BE",
        }
    }
}

/// Exact K `BOOL.not`.
#[must_use]
pub const fn bool_not(value: bool) -> bool {
    !value
}

/// Exact K `BOOL.and` / `BOOL.andThen`.
#[must_use]
pub const fn bool_and(left: bool, right: bool) -> bool {
    left && right
}

/// Exact K `BOOL.or` / `BOOL.orElse`.
#[must_use]
pub const fn bool_or(left: bool, right: bool) -> bool {
    left || right
}

/// Exact K `BOOL.xor`.
#[must_use]
pub const fn bool_xor(left: bool, right: bool) -> bool {
    left ^ right
}

/// Exact K `BOOL.implies`.
#[must_use]
pub const fn bool_implies(left: bool, right: bool) -> bool {
    !left || right
}

/// Exact K `BOOL.eq`.
#[must_use]
pub const fn bool_eq(left: bool, right: bool) -> bool {
    left == right
}

/// Exact K `BOOL.ne`.
#[must_use]
pub const fn bool_ne(left: bool, right: bool) -> bool {
    left != right
}

/// Exact K `STRING.concat`.
#[must_use]
pub fn string_concat(left: &str, right: &str) -> String {
    let mut out = String::with_capacity(left.len().saturating_add(right.len()));
    out.push_str(left);
    out.push_str(right);
    out
}

/// Exact K `STRING.length` (count of Unicode scalar values).
#[must_use]
pub fn string_length(value: &str) -> SmallInt {
    let count = if value.is_ascii() {
        value.len()
    } else {
        value.chars().count()
    };
    SmallInt::from(count)
}

/// Exact K `STRING.substr` (total code-point slice `[start..end)`, clamping endpoints into
/// `[0, length]` and returning `""` when `start >= end`).
#[must_use]
pub fn string_substr(value: &str, start: &SmallInt, end: &SmallInt) -> String {
    if start >= end {
        return String::new();
    }
    if value.is_ascii() {
        let s = clamp_index(start, value.len());
        let e = clamp_index(end, value.len());
        return if s >= e {
            String::new()
        } else {
            value[s..e].to_owned()
        };
    }
    let char_len = value.chars().count();
    let s = clamp_index(start, char_len);
    let e = clamp_index(end, char_len);
    if s >= e {
        return String::new();
    }
    let byte_start = char_byte_offset(value, s);
    let byte_end = char_byte_offset(value, e);
    value[byte_start..byte_end].to_owned()
}

/// Exact K `STRING.chr` (`chrChar`): maps a Unicode scalar value (`0..=0x10FFFF`, excluding
/// surrogates) to a one-character string.
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `code_point` is outside `0..=0x10FFFF` or is a `UTF-16`
/// surrogate (`0xD800..=0xDFFF`).
pub fn string_chr(code_point: &SmallInt) -> Result<String, HookError> {
    let raw = code_point
        .to_u32()
        .filter(|&cp| cp <= 0x0010_FFFF)
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "STRING.chr code point {code_point} is outside 0..=0x10FFFF"
            ))
        })?;
    let ch = char::from_u32(raw).ok_or_else(|| {
        HookError::DomainError(format!(
            "STRING.chr code point U+{raw:04X} is a surrogate and not a Unicode scalar value"
        ))
    })?;
    Ok(ch.to_string())
}

/// Exact K `STRING.ord` (`ordChar`): returns the Unicode scalar value of a single-character
/// string.
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `value` does not contain exactly one Unicode scalar.
pub fn string_ord(value: &str) -> Result<SmallInt, HookError> {
    let mut chars = value.chars();
    let (Some(ch), None) = (chars.next(), chars.next()) else {
        return Err(HookError::DomainError(
            "STRING.ord requires a string of exactly one Unicode code point".into(),
        ));
    };
    Ok(SmallInt::from(u32::from(ch)))
}

/// Exact K `STRING.find`: first code-point index `>= max(start, 0)` where `needle` occurs in
/// `haystack`, or `-1` when not found (or `start > length`).
#[must_use]
pub fn string_find(haystack: &str, needle: &str, start: &SmallInt) -> SmallInt {
    let starts = code_point_starts(haystack);
    let units = starts.len() - 1;
    let start_unit = if start.is_negative() {
        0
    } else {
        match start.to_usize() {
            Some(idx) if idx <= units => idx,
            _ => return SmallInt::NEG_ONE,
        }
    };
    for (unit, &byte_offset) in starts.iter().enumerate().skip(start_unit) {
        if haystack[byte_offset..].starts_with(needle) {
            return SmallInt::from(unit);
        }
    }
    SmallInt::NEG_ONE
}

/// Exact K `STRING.rfind`: last code-point index `<= start` where `needle` occurs in `haystack`,
/// or `-1` when not found (including `start < 0`).
#[must_use]
pub fn string_rfind(haystack: &str, needle: &str, start: &SmallInt) -> SmallInt {
    if start.is_negative() {
        return SmallInt::NEG_ONE;
    }
    let starts = code_point_starts(haystack);
    let units = starts.len() - 1;
    let bound = start.to_usize().map_or(units, |idx| idx.min(units));
    for unit in (0..=bound).rev() {
        if haystack[starts[unit]..].starts_with(needle) {
            return SmallInt::from(unit);
        }
    }
    SmallInt::NEG_ONE
}

/// Exact K `STRING.replaceAll`: non-overlapping left-to-right replacement; an empty `needle`
/// inserts `replacement` at all `n + 1` code-point boundaries.
#[must_use]
pub fn string_replace_all(haystack: &str, needle: &str, replacement: &str) -> String {
    if needle.is_empty() {
        let mut out = String::with_capacity(
            haystack.len().saturating_add(
                (haystack.chars().count().saturating_add(1)).saturating_mul(replacement.len()),
            ),
        );
        for ch in haystack.chars() {
            out.push_str(replacement);
            out.push(ch);
        }
        out.push_str(replacement);
        return out;
    }
    haystack.replace(needle, replacement)
}

/// Exact K `STRING.replaceFirst`: replaces only the first occurrence of `needle` with
/// `replacement` (for empty `needle`, prepends `replacement`).
#[must_use]
pub fn string_replace_first(haystack: &str, needle: &str, replacement: &str) -> String {
    if needle.is_empty() {
        return string_concat(replacement, haystack);
    }
    haystack.replacen(needle, replacement, 1)
}

/// Exact K `STRING.findChar`: first code-point index `>= max(start, 0)` where any character in
/// `chars` occurs in `haystack`, or `-1` when not found (or `start >= length`).
#[must_use]
pub fn string_find_char(haystack: &str, chars: &str, start: &SmallInt) -> SmallInt {
    if chars.is_empty() {
        return SmallInt::NEG_ONE;
    }
    let start_unit = if start.is_negative() {
        0
    } else {
        match start.to_usize() {
            Some(idx) => idx,
            None => return SmallInt::NEG_ONE,
        }
    };
    for (unit, ch) in haystack.chars().enumerate().skip(start_unit) {
        if chars.contains(ch) {
            return SmallInt::from(unit);
        }
    }
    SmallInt::NEG_ONE
}

/// Exact K `STRING.rfindChar`: last code-point index `<= start` where any character in `chars`
/// occurs in `haystack`, or `-1` when not found (including `start < 0`).
#[must_use]
pub fn string_rfind_char(haystack: &str, chars: &str, start: &SmallInt) -> SmallInt {
    if start.is_negative() || chars.is_empty() {
        return SmallInt::NEG_ONE;
    }
    let mut last_match: Option<usize> = None;
    let bound = start.to_usize();
    for (unit, ch) in haystack.chars().enumerate() {
        if let Some(max_idx) = bound
            && unit > max_idx
        {
            break;
        }
        if chars.contains(ch) {
            last_match = Some(unit);
        }
    }
    match last_match {
        Some(idx) => SmallInt::from(idx),
        None => SmallInt::NEG_ONE,
    }
}

/// Exact K `STRING.replace`: replaces at most `count` non-overlapping occurrences of `needle`
/// with `replacement` (`count < 0` returns a domain error).
///
/// # Errors
///
/// Returns [`HookError::DomainError`] when `count < 0`.
pub fn string_replace(
    haystack: &str,
    needle: &str,
    replacement: &str,
    count: &SmallInt,
) -> Result<String, HookError> {
    if count.is_negative() {
        return Err(HookError::DomainError(format!(
            "STRING.replace count {count} must be non-negative"
        )));
    }
    if count.is_zero() {
        return Ok(haystack.to_owned());
    }
    let Some(limit) = count.to_usize() else {
        return Ok(string_replace_all(haystack, needle, replacement));
    };
    if needle.is_empty() {
        let mut out = String::with_capacity(haystack.len());
        let mut remaining = limit;
        for ch in haystack.chars() {
            if remaining > 0 {
                out.push_str(replacement);
                remaining -= 1;
            }
            out.push(ch);
        }
        if remaining > 0 {
            out.push_str(replacement);
        }
        return Ok(out);
    }
    Ok(haystack.replacen(needle, replacement, limit))
}

/// Exact K `STRING.countAllOccurrences`: non-overlapping left-to-right count (`n + 1` for empty
/// `needle`).
#[must_use]
pub fn string_count_all_occurrences(haystack: &str, needle: &str) -> SmallInt {
    if needle.is_empty() {
        return SmallInt::from(haystack.chars().count().saturating_add(1));
    }
    SmallInt::from(haystack.matches(needle).count())
}

/// Exact K `BYTES.concat`.
#[must_use]
pub fn bytes_concat(left: &[u8], right: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(left.len().saturating_add(right.len()));
    out.extend_from_slice(left);
    out.extend_from_slice(right);
    out
}

/// Exact K `BYTES.length`.
#[must_use]
pub fn bytes_length(bytes: &[u8]) -> SmallInt {
    SmallInt::from(bytes.len())
}

/// Exact K `BYTES.get`: returns the byte at `index` in `0..bytes.len()`.
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `index` is out of bounds.
pub fn bytes_get(bytes: &[u8], index: &SmallInt) -> Result<SmallInt, HookError> {
    let idx = index
        .to_usize()
        .filter(|&i| i < bytes.len())
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "BYTES.get index {index} out of bounds for length {}",
                bytes.len()
            ))
        })?;
    Ok(SmallInt::from(u32::from(bytes[idx])))
}

/// Exact K `BYTES.update`: replaces the byte at `index` with `value` (`0..=255`).
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `index` is out of bounds or `value` is outside
/// `0..=255`.
pub fn bytes_update(
    bytes: &[u8],
    index: &SmallInt,
    value: &SmallInt,
) -> Result<Vec<u8>, HookError> {
    let idx = index
        .to_usize()
        .filter(|&i| i < bytes.len())
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "BYTES.update index {index} out of bounds for length {}",
                bytes.len()
            ))
        })?;
    let byte = value.to_u8().ok_or_else(|| {
        HookError::DomainError(format!("BYTES.update value {value} is outside 0..=255"))
    })?;
    let mut out = bytes.to_vec();
    out[idx] = byte;
    Ok(out)
}

/// Exact K `BYTES.substr`: slices `bytes[start..end]` when `0 <= start <= end <= bytes.len()`.
///
/// # Errors
///
/// Returns [`HookError::DomainError`] when bounds violate `0 <= start <= end <= bytes.len()`.
pub fn bytes_substr(
    bytes: &[u8],
    start: &SmallInt,
    end: &SmallInt,
) -> Result<Vec<u8>, HookError> {
    let s = start
        .to_usize()
        .filter(|&i| i <= bytes.len())
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "BYTES.substr start {start} out of bounds for length {}",
                bytes.len()
            ))
        })?;
    let e = end
        .to_usize()
        .filter(|&i| i >= s && i <= bytes.len())
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "BYTES.substr end {end} invalid for start {start} and length {}",
                bytes.len()
            ))
        })?;
    Ok(bytes[s..e].to_vec())
}

/// Exact K `BYTES.reverse`.
#[must_use]
pub fn bytes_reverse(bytes: &[u8]) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out.reverse();
    out
}

/// Exact K `BYTES.bytes2hex`: formats `bytes` as lowercase two-digit hexadecimal characters.
#[must_use]
pub fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0F)]));
    }
    out
}

/// Exact K `BYTES.replaceAt`: overwrites `dest[index..index + src.len()]` with `src`.
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `index < 0` or `index + src.len() > dest.len()`.
pub fn bytes_replace_at(
    dest: &[u8],
    index: &SmallInt,
    src: &[u8],
) -> Result<Vec<u8>, HookError> {
    if src.is_empty() {
        return Ok(dest.to_vec());
    }
    let start = index
        .to_usize()
        .filter(|&i| i <= dest.len() && dest.len() - i >= src.len())
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "BYTES.replaceAt index {index} with src len {} out of bounds for dest len {}",
                src.len(),
                dest.len()
            ))
        })?;
    let mut out = dest.to_vec();
    out[start..start + src.len()].copy_from_slice(src);
    Ok(out)
}

/// Exact K `BYTES.memset`: fills `count` bytes starting at `index` with `value` (`0..=255`).
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if bounds are invalid or `value` is outside `0..=255`.
pub fn bytes_memset(
    dest: &[u8],
    index: &SmallInt,
    count: &SmallInt,
    value: &SmallInt,
) -> Result<Vec<u8>, HookError> {
    let signed_val = value
        .to_i64()
        .filter(|&v| (-128..=127).contains(&v))
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "BYTES.memset value {value} is outside -128..=127"
            ))
        })?;
    #[expect(clippy::cast_possible_truncation, reason = "range-checked to -128..=127")]
    let byte = (signed_val as i8).cast_unsigned();
    if count.is_zero() {
        return Ok(dest.to_vec());
    }
    let start = index
        .to_usize()
        .filter(|&i| i <= dest.len())
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "BYTES.memset index {index} out of bounds for len {}",
                dest.len()
            ))
        })?;
    let len = count
        .to_usize()
        .filter(|&n| dest.len() - start >= n)
        .ok_or_else(|| {
            HookError::DomainError(format!(
                "BYTES.memset count {count} out of bounds for start {start} and len {}",
                dest.len()
            ))
        })?;
    let mut out = dest.to_vec();
    out[start..start + len].fill(byte);
    Ok(out)
}

/// Exact K `BYTES.padLeft`: pads `bytes` on the left with `value` (`0..=255`) up to `length`.
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `length < 0` or `value` is outside `0..=255`, or
/// [`HookError::ResultTooLarge`] if `length > MAX_BYTES_RESULT_LEN`.
pub fn pad_left(
    bytes: &[u8],
    length: &SmallInt,
    value: &SmallInt,
) -> Result<Vec<u8>, HookError> {
    pad_bytes(bytes, length, value, true)
}

/// Exact K `BYTES.padRight`: pads `bytes` on the right with `value` (`0..=255`) up to `length`.
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `length < 0` or `value` is outside `0..=255`, or
/// [`HookError::ResultTooLarge`] if `length > MAX_BYTES_RESULT_LEN`.
pub fn pad_right(
    bytes: &[u8],
    length: &SmallInt,
    value: &SmallInt,
) -> Result<Vec<u8>, HookError> {
    pad_bytes(bytes, length, value, false)
}

fn pad_bytes(
    bytes: &[u8],
    length: &SmallInt,
    value: &SmallInt,
    left: bool,
) -> Result<Vec<u8>, HookError> {
    if length.is_negative() {
        return Err(HookError::DomainError(format!(
            "BYTES.pad length {length} must be non-negative"
        )));
    }
    let fill = value.to_u8().ok_or_else(|| {
        HookError::DomainError(format!("BYTES.pad value {value} is outside 0..=255"))
    })?;
    let Some(target_len) = length.to_usize() else {
        return Err(HookError::ResultTooLarge {
            detail: format!("BYTES.pad length {length} exceeds maximum {MAX_BYTES_RESULT_LEN}"),
        });
    };
    if target_len <= bytes.len() {
        return Ok(bytes.to_vec());
    }
    if target_len > MAX_BYTES_RESULT_LEN {
        return Err(HookError::ResultTooLarge {
            detail: format!(
                "BYTES.pad length {target_len} exceeds maximum {MAX_BYTES_RESULT_LEN}"
            ),
        });
    }
    let mut out = Vec::with_capacity(target_len);
    if left {
        out.resize(target_len - bytes.len(), fill);
        out.extend_from_slice(bytes);
    } else {
        out.extend_from_slice(bytes);
        out.resize(target_len, fill);
    }
    Ok(out)
}

/// Exact K `BYTES.bytes2int`: interprets `bytes` as a signed two's-complement or unsigned
/// integer in `endianness` byte order (empty slice yields `0`).
#[must_use]
pub fn bytes_to_int(bytes: &[u8], endianness: Endianness, signedness: Signedness) -> SmallInt {
    if bytes.is_empty() {
        return SmallInt::ZERO;
    }
    let big = match (endianness, signedness) {
        (Endianness::Big, Signedness::Unsigned) => BigInt::from(BigUint::from_bytes_be(bytes)),
        (Endianness::Little, Signedness::Unsigned) => BigInt::from(BigUint::from_bytes_le(bytes)),
        (Endianness::Big, Signedness::Signed) => BigInt::from_signed_bytes_be(bytes),
        (Endianness::Little, Signedness::Signed) => BigInt::from_signed_bytes_le(bytes),
    };
    SmallInt::from_bigint(big)
}

/// Exact K `BYTES.int2bytes`: encodes `value` as the low `length` bytes of its two's-complement
/// representation in `endianness` byte order (sign-extending or truncating to `length`).
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `length < 0`, or [`HookError::ResultTooLarge`] if
/// `length > MAX_BYTES_RESULT_LEN`.
pub fn int_to_bytes(
    length: &SmallInt,
    value: &SmallInt,
    endianness: Endianness,
) -> Result<Vec<u8>, HookError> {
    if length.is_negative() {
        return Err(HookError::DomainError(format!(
            "BYTES.int2bytes length {length} must be non-negative"
        )));
    }
    let target_len = length
        .to_usize()
        .filter(|&len| len <= MAX_BYTES_RESULT_LEN)
        .ok_or_else(|| HookError::ResultTooLarge {
            detail: format!(
                "BYTES.int2bytes length {length} exceeds maximum {MAX_BYTES_RESULT_LEN}"
            ),
        })?;
    if target_len == 0 {
        return Ok(Vec::new());
    }
    let sign_byte: u8 = if value.is_negative() { 0xFF } else { 0x00 };
    let mut bytes = value.to_bigint().to_signed_bytes_le();
    bytes.resize(target_len, sign_byte);
    if matches!(endianness, Endianness::Big) {
        bytes.reverse();
    }
    Ok(bytes)
}

/// Exact K `BYTES.encodeBytes` for a validated [`ByteEncoding`].
#[must_use]
pub fn encode_string(encoding: ByteEncoding, text: &str) -> Vec<u8> {
    match encoding {
        ByteEncoding::Utf8 => text.as_bytes().to_vec(),
        ByteEncoding::Utf16Le => text
            .encode_utf16()
            .flat_map(u16::to_le_bytes)
            .collect(),
        ByteEncoding::Utf16Be => text
            .encode_utf16()
            .flat_map(u16::to_be_bytes)
            .collect(),
        ByteEncoding::Utf32Le => text
            .chars()
            .flat_map(|ch| u32::from(ch).to_le_bytes())
            .collect(),
        ByteEncoding::Utf32Be => text
            .chars()
            .flat_map(|ch| u32::from(ch).to_be_bytes())
            .collect(),
    }
}

/// Exact K `BYTES.encodeBytes` taking a K encoding name string.
///
/// # Errors
///
/// Returns [`HookError::InvalidEncoding`] when `encoding_name` is not one of the five K
/// encodings (`UTF-8`, `UTF-16LE`, `UTF-16BE`, `UTF-32LE`, `UTF-32BE`).
pub fn encode_string_by_name(encoding_name: &str, text: &str) -> Result<Vec<u8>, HookError> {
    let encoding = ByteEncoding::from_k_name(encoding_name)?;
    Ok(encode_string(encoding, text))
}

/// Exact K `BYTES.decodeBytes` for a validated [`ByteEncoding`].
///
/// # Errors
///
/// Returns [`HookError::InvalidEncoding`] when `bytes` has a partial code unit or an ill-formed
/// sequence for `encoding`.
pub fn decode_bytes(encoding: ByteEncoding, bytes: &[u8]) -> Result<String, HookError> {
    match encoding {
        ByteEncoding::Utf8 => std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(|err| HookError::InvalidEncoding(format!("invalid UTF-8: {err}"))),
        ByteEncoding::Utf16Le => decode_utf16(bytes, Endianness::Little),
        ByteEncoding::Utf16Be => decode_utf16(bytes, Endianness::Big),
        ByteEncoding::Utf32Le => decode_utf32(bytes, Endianness::Little),
        ByteEncoding::Utf32Be => decode_utf32(bytes, Endianness::Big),
    }
}

/// Exact K `BYTES.decodeBytes` taking a K encoding name string.
///
/// # Errors
///
/// Returns [`HookError::InvalidEncoding`] if `encoding_name` is unsupported or `bytes` is
/// ill-formed for that encoding.
pub fn decode_bytes_by_name(encoding_name: &str, bytes: &[u8]) -> Result<String, HookError> {
    let encoding = ByteEncoding::from_k_name(encoding_name)?;
    decode_bytes(encoding, bytes)
}

/// Exact K `BYTES.bytes2string`: maps each byte `b` to Unicode code point `U+00bb` (Latin-1).
#[must_use]
pub fn bytes_to_string_latin1(bytes: &[u8]) -> String {
    bytes.iter().map(|&b| char::from(b)).collect()
}

/// Exact K `BYTES.string2bytes`: maps each code point in `U+0000..=U+00FF` to its byte value.
///
/// # Errors
///
/// Returns [`HookError::DomainError`] if `text` contains a code point above `U+00FF`.
pub fn string_to_bytes_latin1(text: &str) -> Result<Vec<u8>, HookError> {
    text.chars()
        .map(|ch| {
            u8::try_from(u32::from(ch)).map_err(|_| {
                HookError::DomainError(format!(
                    "BYTES.string2bytes code point U+{:04X} exceeds 0xFF",
                    u32::from(ch)
                ))
            })
        })
        .collect()
}

fn decode_utf16(bytes: &[u8], endianness: Endianness) -> Result<String, HookError> {
    if !bytes.len().is_multiple_of(2) {
        return Err(HookError::InvalidEncoding(
            "UTF-16 byte length must be a multiple of 2".into(),
        ));
    }
    let units = bytes.as_chunks::<2>().0.iter().map(|chunk| match endianness {
        Endianness::Little => u16::from_le_bytes(*chunk),
        Endianness::Big => u16::from_be_bytes(*chunk),
    });
    char::decode_utf16(units)
        .collect::<Result<String, _>>()
        .map_err(|err| HookError::InvalidEncoding(format!("invalid UTF-16 sequence: {err}")))
}

fn decode_utf32(bytes: &[u8], endianness: Endianness) -> Result<String, HookError> {
    if !bytes.len().is_multiple_of(4) {
        return Err(HookError::InvalidEncoding(
            "UTF-32 byte length must be a multiple of 4".into(),
        ));
    }
    let mut out = String::with_capacity(bytes.len() / 4);
    for chunk in bytes.as_chunks::<4>().0 {
        let code = match endianness {
            Endianness::Little => u32::from_le_bytes(*chunk),
            Endianness::Big => u32::from_be_bytes(*chunk),
        };
        let ch = char::from_u32(code).ok_or_else(|| {
            HookError::InvalidEncoding(format!("invalid UTF-32 code point 0x{code:08X}"))
        })?;
        out.push(ch);
    }
    Ok(out)
}

fn clamp_index(index: &SmallInt, max_len: usize) -> usize {
    if index.is_negative() {
        0
    } else {
        index.to_usize().map_or(max_len, |n| n.min(max_len))
    }
}

fn char_byte_offset(value: &str, char_index: usize) -> usize {
    value
        .char_indices()
        .nth(char_index)
        .map_or(value.len(), |(offset, _)| offset)
}

fn code_point_starts(value: &str) -> Vec<usize> {
    let mut starts: Vec<usize> = value.char_indices().map(|(offset, _)| offset).collect();
    starts.push(value.len());
    starts
}

#[cfg(test)]
mod tests {
    use super::{
        ByteEncoding, Endianness, Signedness, bool_and, bool_eq, bool_implies, bool_ne, bool_not,
        bool_or, bool_xor, bytes_concat, bytes_get, bytes_length, bytes_memset, bytes_replace_at,
        bytes_reverse, bytes_substr, bytes_to_hex, bytes_to_int, bytes_to_string_latin1,
        bytes_update, decode_bytes, decode_bytes_by_name, encode_string, encode_string_by_name,
        int_to_bytes, pad_left, pad_right, string_chr, string_concat,
        string_count_all_occurrences, string_find, string_find_char, string_length, string_ord,
        string_replace, string_replace_all, string_replace_first, string_rfind, string_rfind_char,
        string_substr, string_to_bytes_latin1,
    };
    use crate::{HookError, SmallInt};

    #[test]
    fn bool_helpers_match_truth_tables() {
        assert!(!bool_not(true));
        assert!(bool_not(false));
        assert!(bool_and(true, true));
        assert!(!bool_and(true, false));
        assert!(bool_or(false, true));
        assert!(!bool_or(false, false));
        assert!(bool_xor(true, false));
        assert!(!bool_xor(true, true));
        assert!(bool_implies(false, false));
        assert!(!bool_implies(true, false));
        assert!(bool_eq(true, true));
        assert!(bool_ne(true, false));
    }

    #[test]
    fn string_operations_use_unicode_code_point_indexing() {
        let s = "aα🙂z";
        assert_eq!(string_length(s), SmallInt::from(4));
        assert_eq!(string_concat("α", "🙂"), "α🙂");
        assert_eq!(string_substr(s, &SmallInt::from(1), &SmallInt::from(3)), "α🙂");
        assert_eq!(string_substr(s, &SmallInt::from(3), &SmallInt::from(1)), "");
        assert_eq!(
            string_substr(s, &SmallInt::from(-5), &SmallInt::from(2)),
            "aα"
        );

        assert_eq!(
            string_chr(&SmallInt::from(0x1_F642)).expect("emoji scalar"),
            "🙂"
        );
        assert_eq!(
            string_ord("🙂").expect("single scalar"),
            SmallInt::from(0x1_F642)
        );
        assert!(matches!(
            string_chr(&SmallInt::from(0xD800)),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            string_ord("ab"),
            Err(HookError::DomainError(_))
        ));

        assert_eq!(string_find(s, "🙂", &SmallInt::ZERO), SmallInt::from(2));
        assert_eq!(
            string_find(s, "🙂", &SmallInt::from(-3)),
            SmallInt::from(2)
        );
        assert_eq!(string_find(s, "🙂", &SmallInt::from(3)), SmallInt::NEG_ONE);
        assert_eq!(string_find(s, "", &SmallInt::from(4)), SmallInt::from(4));
        assert_eq!(string_find(s, "", &SmallInt::from(5)), SmallInt::NEG_ONE);

        assert_eq!(string_rfind("aαaα", "α", &SmallInt::from(3)), SmallInt::from(3));
        assert_eq!(string_rfind("aαaα", "α", &SmallInt::from(2)), SmallInt::from(1));
        assert_eq!(string_rfind("aαaα", "α", &SmallInt::NEG_ONE), SmallInt::NEG_ONE);

        assert_eq!(string_replace_all("aaa", "aa", "b"), "ba");
        assert_eq!(string_replace_all("ab", "", "-"), "-a-b-");
        assert_eq!(string_replace_first("aaa", "a", "b"), "baa");
        assert_eq!(string_replace_first("ab", "", "-"), "-ab");
        assert_eq!(string_count_all_occurrences("aaa", "aa"), SmallInt::ONE);
        assert_eq!(string_count_all_occurrences("ab", ""), SmallInt::from(3));
    }

    #[test]
    fn bytes_to_int_and_int_to_bytes_cover_all_endian_and_sign_modes() {
        // Empty bytes -> 0.
        assert_eq!(
            bytes_to_int(&[], Endianness::Big, Signedness::Unsigned),
            SmallInt::ZERO
        );
        assert_eq!(
            bytes_to_int(&[], Endianness::Little, Signedness::Signed),
            SmallInt::ZERO
        );

        // [0xFF, 0x01]:
        // BE unsigned = 65281, BE signed = -255
        // LE unsigned = 511,   LE signed = 511
        let sample = [0xFF_u8, 0x01_u8];
        assert_eq!(
            bytes_to_int(&sample, Endianness::Big, Signedness::Unsigned),
            SmallInt::from(0xFF01)
        );
        assert_eq!(
            bytes_to_int(&sample, Endianness::Big, Signedness::Signed),
            SmallInt::from(-255)
        );
        assert_eq!(
            bytes_to_int(&sample, Endianness::Little, Signedness::Unsigned),
            SmallInt::from(0x01FF)
        );
        assert_eq!(
            bytes_to_int(&sample, Endianness::Little, Signedness::Signed),
            SmallInt::from(0x01FF)
        );

        // [0x01, 0xFF] LE signed = -255
        assert_eq!(
            bytes_to_int(&[0x01, 0xFF], Endianness::Little, Signedness::Signed),
            SmallInt::from(-255)
        );

        // int_to_bytes sign extension and truncation in BE and LE.
        assert_eq!(
            int_to_bytes(&SmallInt::from(2), &SmallInt::from(-255), Endianness::Big)
                .expect("int2bytes BE"),
            vec![0xFF, 0x01]
        );
        assert_eq!(
            int_to_bytes(&SmallInt::from(2), &SmallInt::from(-255), Endianness::Little)
                .expect("int2bytes LE"),
            vec![0x01, 0xFF]
        );
        assert_eq!(
            int_to_bytes(&SmallInt::from(4), &SmallInt::from(-1), Endianness::Big)
                .expect("sign extend -1"),
            vec![0xFF, 0xFF, 0xFF, 0xFF]
        );
        assert_eq!(
            int_to_bytes(&SmallInt::from(1), &SmallInt::from(0x1234), Endianness::Big)
                .expect("truncate low byte"),
            vec![0x34]
        );
        assert!(matches!(
            int_to_bytes(&SmallInt::NEG_ONE, &SmallInt::ZERO, Endianness::Big),
            Err(HookError::DomainError(_))
        ));
    }

    #[test]
    fn bytes_padding_slicing_and_encodings() {
        assert_eq!(bytes_concat(b"ab", b"cd"), b"abcd");
        assert_eq!(bytes_length(b"abcd"), SmallInt::from(4));
        assert_eq!(bytes_reverse(b"abc"), b"cba");
        assert_eq!(
            bytes_get(b"abc", &SmallInt::ONE).expect("index 1"),
            SmallInt::from(u32::from(b'b'))
        );
        assert_eq!(
            bytes_update(b"abc", &SmallInt::ONE, &SmallInt::from(u32::from(b'Z')))
                .expect("update"),
            b"aZc"
        );
        assert_eq!(
            bytes_substr(b"abcd", &SmallInt::ONE, &SmallInt::from(3)).expect("substr"),
            b"bc"
        );

        assert_eq!(
            pad_left(b"ab", &SmallInt::from(4), &SmallInt::ZERO).expect("pad_left"),
            vec![0, 0, b'a', b'b']
        );
        assert_eq!(
            pad_right(b"ab", &SmallInt::from(4), &SmallInt::from(0xFF)).expect("pad_right"),
            vec![b'a', b'b', 0xFF, 0xFF]
        );
        assert_eq!(
            pad_left(b"abcd", &SmallInt::from(2), &SmallInt::ZERO).expect("no-op pad"),
            b"abcd"
        );

        let text = "Hello α🙂";
        for encoding in [
            ByteEncoding::Utf8,
            ByteEncoding::Utf16Le,
            ByteEncoding::Utf16Be,
            ByteEncoding::Utf32Le,
            ByteEncoding::Utf32Be,
        ] {
            let encoded = encode_string(encoding, text);
            let decoded = decode_bytes(encoding, &encoded).expect("round-trip decode");
            assert_eq!(decoded, text);
            assert_eq!(
                decode_bytes_by_name(
                    encoding.as_k_name(),
                    &encode_string_by_name(encoding.as_k_name(), text).expect("by name")
                )
                .expect("round-trip by name"),
                text
            );
        }
        assert!(matches!(
            decode_bytes(ByteEncoding::Utf16Le, &[0x00]),
            Err(HookError::InvalidEncoding(_))
        ));
        assert!(matches!(
            decode_bytes_by_name("LATIN-99", b"hi"),
            Err(HookError::InvalidEncoding(_))
        ));

        let raw = [0x00, 0xFF, b'A'];
        let latin1 = bytes_to_string_latin1(&raw);
        assert_eq!(string_to_bytes_latin1(&latin1).expect("latin1"), raw);
        assert!(matches!(
            string_to_bytes_latin1("🙂"),
            Err(HookError::DomainError(_))
        ));
    }

    #[test]
    fn string_find_char_replace_and_bytes_helpers() {
        assert_eq!(
            string_find_char("hello world", "ow", &SmallInt::ZERO),
            SmallInt::from(4)
        );
        assert_eq!(
            string_rfind_char("hello world", "eo", &SmallInt::from(10)),
            SmallInt::from(7)
        );
        assert_eq!(
            string_replace("a-b-a-b", "a", "xx", &SmallInt::from(1)).expect("replace 1"),
            "xx-b-a-b"
        );
        assert_eq!(bytes_to_hex(&[0x0a, 0xff, 0x00]), "0aff00");
        assert_eq!(
            bytes_replace_at(&[1, 2, 3, 4], &SmallInt::from(1), &[9, 8]).expect("replace_at"),
            vec![1, 9, 8, 4]
        );
        assert_eq!(
            bytes_memset(&[1, 2, 3, 4], &SmallInt::from(1), &SmallInt::from(2), &SmallInt::from(7))
                .expect("memset"),
            vec![1, 7, 7, 4]
        );
    }
}
