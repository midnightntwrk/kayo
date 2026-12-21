//! Zero-allocation `u64`-packed IEEE-like floating-point format descriptor, K float literal
//! parsing/formatting, rounding modes, and high-precision transcendental constants.

use std::fmt;
use std::mem::size_of;

use serde::{Deserialize, Serialize};

use crate::float_exact::{ExactFloat, RationalRound};
use crate::HookError;

/// Maximum exponent bit width whose bias `2^(M-1) - 1` fits in a signed `i64`.
pub const MAX_EXPONENT_BITS: u32 = 62;

/// Maximum exponent bit width canonicalized into exact spelled data (`fSpellBox`: `M <= 20`).
pub const MAX_CANONICAL_SPELL_EXPONENT_BITS: u32 = 20;

/// High-precision decimal expansion of pi (110 fractional digits).
pub const PI_DECIMAL: &str = "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651";

/// High-precision decimal expansion of `ln(2)` (110 fractional digits).
pub const LN2_DECIMAL: &str = "0.69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102";

/// IEEE 754 rounding modes for floating-point operations.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RoundingMode {
    /// Round to nearest representable value, ties to even significand (`roundNearestTiesToEven`).
    #[default]
    NearestTiesToEven,
    /// Round toward zero (`roundTowardZero`).
    TowardZero,
    /// Round toward positive infinity (`roundTowardPositive`).
    TowardPositive,
    /// Round toward negative infinity (`roundTowardNegative`).
    TowardNegative,
}

/// Compact `u64`-packed IEEE-like float format storing `(precision: u32, exponent_bits: u32)`.
///
/// The upper 32 bits store `precision` (including the implicit leading significand bit) and
/// the lower 32 bits store `exponent_bits`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct FloatFormat(u64);

const _: () = assert!(size_of::<FloatFormat>() == 8);

impl FloatFormat {
    /// IEEE 754 binary16 (`p11x5`).
    pub const F16: Self = Self::pack(11, 5);

    /// IEEE 754 binary32 (`p24x8`, suffix `f`).
    pub const F32: Self = Self::pack(24, 8);

    /// IEEE 754 binary64 (`p53x11`, suffix `d` or omitted).
    pub const F64: Self = Self::pack(53, 11);

    /// IEEE 754 binary128 (`p113x15`).
    pub const F128: Self = Self::pack(113, 15);

    const fn pack(precision: u32, exponent_bits: u32) -> Self {
        Self(((precision as u64) << 32) | (exponent_bits as u64))
    }

    /// Constructs a validated `FloatFormat`.
    ///
    /// Supports both standard IEEE formats (`precision >= 2, exponent_bits >= 2`) and thin
    /// formats (`precision >= 1, exponent_bits >= 1`) up to `exponent_bits <= 62` so the bias
    /// `2^(exponent_bits - 1) - 1` fits in `i64`.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `precision < 1` or `exponent_bits` is outside
    /// `1..=62`.
    pub fn new(precision: u32, exponent_bits: u32) -> Result<Self, HookError> {
        if precision < 1 {
            return Err(HookError::DomainError(format!(
                "float precision {precision} must be at least 1"
            )));
        }
        if !(1..=MAX_EXPONENT_BITS).contains(&exponent_bits) {
            return Err(HookError::DomainError(format!(
                "float exponent_bits {exponent_bits} must be in 1..={MAX_EXPONENT_BITS}"
            )));
        }
        Ok(Self::pack(precision, exponent_bits))
    }

    /// Returns `true` when this format has at least 2 significand bits and 2 exponent bits.
    #[must_use]
    pub const fn is_standard_ieee(self) -> bool {
        self.precision() >= 2 && self.exponent_bits() >= 2
    }

    /// Returns the significand precision in bits (including the implicit leading bit).
    #[must_use]
    pub const fn precision(self) -> u32 {
        (self.0 >> 32) as u32
    }

    /// Returns the exponent field width in bits.
    #[must_use]
    pub const fn exponent_bits(self) -> u32 {
        (self.0 & 0xFFFF_FFFF) as u32
    }

    /// Returns the IEEE exponent bias (`2^(exponent_bits - 1) - 1`).
    #[must_use]
    pub const fn bias(self) -> i64 {
        (1_i64 << (self.exponent_bits() - 1)) - 1
    }

    /// Returns the maximum normal binary exponent (`emax = bias`).
    #[must_use]
    pub const fn max_exponent(self) -> i64 {
        self.bias()
    }

    /// Returns the minimum normal binary exponent (`emin = 1 - emax`).
    #[must_use]
    pub const fn min_exponent(self) -> i64 {
        1 - self.max_exponent()
    }

    /// Returns `true` when this format is IEEE binary32 (`p24x8`).
    #[must_use]
    pub const fn is_binary32(self) -> bool {
        self.0 == Self::F32.0
    }

    /// Returns `true` when this format is IEEE binary64 (`p53x11`).
    #[must_use]
    pub const fn is_binary64(self) -> bool {
        self.0 == Self::F64.0
    }

    /// Parses a K float format suffix: empty, `d`/`D` (binary64), `f`/`F` (binary32),
    /// canonical `p<P>x<E>` (Reference-K 7.1.337 `FLOAT-SYNTAX`), or `p<P>e<E>`.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] when `suffix` is syntactically invalid or names an
    /// out-of-range format.
    pub fn parse_suffix(suffix: &str) -> Result<Self, HookError> {
        match suffix {
            "" | "d" | "D" => Ok(Self::F64),
            "f" | "F" => Ok(Self::F32),
            _ => {
                let rest = suffix.strip_prefix(['p', 'P']).ok_or_else(|| {
                    HookError::DomainError(format!("invalid float format suffix `{suffix}`"))
                })?;
                let (prec_str, exp_str) =
                    rest.split_once(['x', 'X', 'e', 'E']).ok_or_else(|| {
                        HookError::DomainError(format!("invalid float format suffix `{suffix}`"))
                    })?;
                if !is_ascii_digits(prec_str) || !is_ascii_digits(exp_str) {
                    return Err(HookError::DomainError(format!(
                        "invalid float format suffix `{suffix}`"
                    )));
                }
                let precision = prec_str.parse::<u32>().map_err(|_| {
                    HookError::DomainError(format!("float precision out of range in `{suffix}`"))
                })?;
                let exponent_bits = exp_str.parse::<u32>().map_err(|_| {
                    HookError::DomainError(format!(
                        "float exponent_bits out of range in `{suffix}`"
                    ))
                })?;
                Self::new(precision, exponent_bits)
            }
        }
    }

    /// Formats this format in canonical Reference-K 7.1.337 suffix form (`p<P>x<E>`).
    #[must_use]
    pub fn format_suffix(self) -> String {
        format!("p{}x{}", self.precision(), self.exponent_bits())
    }

    /// Formats this format using compact shorthand (`f`, `d`) when binary32/binary64, or
    /// `p<P>x<E>` otherwise.
    #[must_use]
    pub fn format_short_suffix(self) -> String {
        if self.is_binary32() {
            "f".to_owned()
        } else if self.is_binary64() {
            "d".to_owned()
        } else {
            self.format_suffix()
        }
    }
}

impl fmt::Debug for FloatFormat {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FloatFormat")
            .field("precision", &self.precision())
            .field("exponent_bits", &self.exponent_bits())
            .finish()
    }
}

impl fmt::Display for FloatFormat {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "p{}x{}", self.precision(), self.exponent_bits())
    }
}

/// Classification of a parsed K float literal body.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FloatValueKind {
    /// Not-a-Number (`NaN`).
    NaN,
    /// Positive or negative infinity (`Infinity`, `+Infinity`, `-Infinity`).
    Infinity {
        /// `true` for `-Infinity`.
        negative: bool,
    },
    /// Signed zero (`0.0`, `-0.0`, `0`, `-0`).
    Zero {
        /// `true` for negative zero (`-0.0`).
        negative: bool,
    },
    /// Finite nonzero decimal literal body (without format suffix).
    Finite(String),
}

/// Parsed K floating-point literal pairing its classified value with its [`FloatFormat`].
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct FloatLiteral {
    /// Classified value body.
    pub kind: FloatValueKind,
    /// Target IEEE-like format.
    pub format: FloatFormat,
}

impl FloatLiteral {
    /// Parses a K `FLOAT-SYNTAX` literal in prose-form mode (accepting `[+-]?.digits` as well
    /// as `NaN`, `Infinity`, `-Infinity`, `-0.0`, and suffixes `f`, `d`, `p<P>x<E>`, or `p<P>e<E>`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `token` does not conform to K `FLOAT-SYNTAX` or
    /// names an invalid format.
    pub fn parse(token: &str) -> Result<Self, HookError> {
        Self::parse_with_signed_dot(token, true)
    }

    /// Parses a K `FLOAT-SYNTAX` literal in productions-only mode (rejecting `[+-]?.digits`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `token` does not conform to productions-only syntax.
    pub fn parse_productions_only(token: &str) -> Result<Self, HookError> {
        Self::parse_with_signed_dot(token, false)
    }

    fn parse_with_signed_dot(token: &str, allow_signed_dot: bool) -> Result<Self, HookError> {
        let (body, format) = split_literal_and_format(token)?;
        let kind = classify_body(body, token, allow_signed_dot)?;
        Ok(Self { kind, format })
    }

    /// Formats the literal with its canonical Reference-K suffix (`p<P>x<E>`), normalizing
    /// special values and signed zero.
    #[must_use]
    pub fn format_canonical(&self) -> String {
        let suffix = self.format.format_suffix();
        match &self.kind {
            FloatValueKind::NaN => format!("NaN{suffix}"),
            FloatValueKind::Infinity { negative: true } => format!("-Infinity{suffix}"),
            FloatValueKind::Infinity { negative: false } => format!("Infinity{suffix}"),
            FloatValueKind::Zero { negative: true } => format!("-0.0{suffix}"),
            FloatValueKind::Zero { negative: false } => format!("0.0{suffix}"),
            FloatValueKind::Finite(body) => format!("{body}{suffix}"),
        }
    }

    /// Formats the literal in exact canonical KORE decimal spelling across ALL `(p, e)` formats
    /// inside `fSpellBox` (`e <= 20`), rounding exact decimal rationals via [`ExactFloat`],
    /// preserving `original` on unruled `p == 1` ties or `e > 20`, and spelling past-range
    /// overflow literals in canonical exact decimal or canonical scientific notation.
    #[must_use]
    pub fn format_exact_decimal_preserving(&self, original: &str) -> String {
        if self.format.exponent_bits() > MAX_CANONICAL_SPELL_EXPONENT_BITS {
            return original.to_owned();
        }
        let suffix = self.format.format_suffix();
        match &self.kind {
            FloatValueKind::NaN => format!("NaN{suffix}"),
            FloatValueKind::Infinity { negative: true } => format!("-Infinity{suffix}"),
            FloatValueKind::Infinity { negative: false } => format!("Infinity{suffix}"),
            FloatValueKind::Zero { negative: true } => format!("-0.0{suffix}"),
            FloatValueKind::Zero { negative: false } => format!("0.0{suffix}"),
            FloatValueKind::Finite(body) => {
                match ExactFloat::parse_decimal_for_canonical(body, self.format) {
                    Some(RationalRound::Finite(datum)) => datum.to_kore_string(),
                    Some(RationalRound::UnruledP1Tie) => original.to_owned(),
                    Some(RationalRound::Overflow { .. }) | None => {
                        if let Some(expanded) = normalize_decimal_body(body) {
                            format!("{expanded}{suffix}")
                        } else if let Some(sci) = format_canonical_scientific_decimal(body) {
                            format!("{sci}{suffix}")
                        } else {
                            format!("{body}{suffix}")
                        }
                    }
                }
            }
        }
    }

    /// Formats the literal in exact canonical KORE decimal spelling across all `(p, e)` formats.
    #[must_use]
    pub fn format_exact_decimal(&self) -> String {
        let fallback = self.format_canonical();
        self.format_exact_decimal_preserving(&fallback)
    }

    /// Returns `Some(negative)` when this literal denotes positive or negative infinity in its
    /// format, including decimal literals that overflow the format to infinity.
    #[must_use]
    pub fn infinity_sign(&self) -> Option<bool> {
        match &self.kind {
            FloatValueKind::Infinity { negative } => Some(*negative),
            FloatValueKind::Finite(body) => {
                match ExactFloat::parse_decimal_for_canonical(body, self.format) {
                    Some(RationalRound::Overflow { negative }) => Some(negative),
                    _ => None,
                }
            }
            FloatValueKind::NaN | FloatValueKind::Zero { .. } => None,
        }
    }

    /// Compares two float literals by semantic IEEE value and format (treating overflow-to-infinity
    /// literals as equal to the matching signed infinity in the same format).
    ///
    /// Two computed data compare by their canonical binary representation, which is equivalent
    /// to comparing their [`Self::format_exact_decimal`] spellings without rendering them.
    #[must_use]
    pub fn semantic_eq(&self, other: &Self) -> bool {
        if self.format != other.format {
            return false;
        }
        match (self.canonical_class(), other.canonical_class()) {
            (CanonicalClass::Infinite(neg_a), CanonicalClass::Infinite(neg_b)) => neg_a == neg_b,
            (CanonicalClass::Infinite(_), _) | (_, CanonicalClass::Infinite(_)) => false,
            (CanonicalClass::Datum(a), CanonicalClass::Datum(b))
                if self.format.exponent_bits() <= MAX_CANONICAL_SPELL_EXPONENT_BITS =>
            {
                a == b
            }
            _ => self.format_exact_decimal() == other.format_exact_decimal(),
        }
    }

    /// Classifies the literal as [`Self::infinity_sign`] does, and otherwise as the exact datum
    /// whose [`ExactFloat::to_kore_string`] is the [`Self::format_exact_decimal`] spelling.
    fn canonical_class(&self) -> CanonicalClass {
        match &self.kind {
            FloatValueKind::Infinity { negative } => CanonicalClass::Infinite(*negative),
            FloatValueKind::NaN => CanonicalClass::Datum(ExactFloat::nan(self.format)),
            FloatValueKind::Zero { negative } => {
                CanonicalClass::Datum(ExactFloat::zero(self.format, *negative))
            }
            FloatValueKind::Finite(body) => {
                match ExactFloat::parse_decimal_for_canonical(body, self.format) {
                    Some(RationalRound::Overflow { negative }) => {
                        CanonicalClass::Infinite(negative)
                    }
                    Some(RationalRound::Finite(datum)) => CanonicalClass::Datum(datum),
                    Some(RationalRound::UnruledP1Tie) | None => CanonicalClass::Spelled,
                }
            }
        }
    }
}

/// Semantic class of a [`FloatLiteral`] used by [`FloatLiteral::semantic_eq`].
enum CanonicalClass {
    /// Infinity, or a decimal past the format's overflow threshold.
    Infinite(bool),
    /// Exactly rounded datum (`NaN`, signed zero, or finite).
    Datum(ExactFloat),
    /// Kept as written (unruled `p == 1` tie or an uncomputed decimal).
    Spelled,
}

/// Formats any valid finite nonzero decimal body in canonical scientific notation
/// (`[-]d.frace[+-]EXP`, one leading nonzero digit, `.0` if no trailing nonzero fractional digits,
/// explicit `+` or `-` on the exponent) without expanding `10^|exp|`.
fn format_canonical_scientific_decimal(body: &str) -> Option<String> {
    let (negative, rest) = if let Some(r) = body.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = body.strip_prefix('+') {
        (false, r)
    } else {
        (false, body)
    };
    let (mantissa, exp10): (&str, i128) = match rest.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i128>().ok()?),
        None => (rest, 0),
    };
    let (whole, frac) = match mantissa.split_once('.') {
        Some((w, f)) => (w, f),
        None => (mantissa, ""),
    };
    let mut all_digits = String::with_capacity(whole.len() + frac.len());
    all_digits.push_str(whole);
    all_digits.push_str(frac);
    let first_nz = all_digits.bytes().position(|b| b != b'0')?;
    let last_nz = all_digits.bytes().rposition(|b| b != b'0')?;
    let sig = &all_digits[first_nz..=last_nz];
    let whole_len = i128::try_from(whole.len()).ok()?;
    let lead_pos = i128::try_from(first_nz).ok()?;
    let sci_exp = exp10.checked_add(whole_len)?.checked_sub(lead_pos)?.checked_sub(1)?;

    let sign = if negative { "-" } else { "" };
    let first_ch = &sig[..1];
    let frac_part = if sig.len() > 1 { &sig[1..] } else { "0" };
    let exp_sign = if sci_exp >= 0 { "+" } else { "" };
    Some(format!("{sign}{first_ch}.{frac_part}e{exp_sign}{sci_exp}"))
}

fn normalize_decimal_body(body: &str) -> Option<String> {
    let (negative, rest) = if let Some(r) = body.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = body.strip_prefix('+') {
        (false, r)
    } else {
        (false, body)
    };
    let (mantissa, exp10): (&str, i32) = match rest.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i32>().ok()?),
        None => (rest, 0),
    };
    if exp10.abs() > 2_000 {
        return None;
    }
    let (whole, frac) = match mantissa.split_once('.') {
        Some((w, f)) => (w, f),
        None => (mantissa, ""),
    };
    let mut digits = String::with_capacity(whole.len() + frac.len());
    digits.push_str(whole);
    digits.push_str(frac);
    let frac_len = i32::try_from(frac.len()).ok()?;
    let point_pos = i32::try_from(digits.len()).ok()?.checked_sub(frac_len)?.checked_add(exp10)?;

    let sign = if negative { "-" } else { "" };
    if point_pos <= 0 {
        let zeros = usize::try_from(-point_pos).ok()?;
        let mut frac_str = String::with_capacity(zeros + digits.len());
        for _ in 0..zeros {
            frac_str.push('0');
        }
        frac_str.push_str(&digits);
        let trimmed = frac_str.trim_end_matches('0');
        let frac_out = if trimmed.is_empty() { "0" } else { trimmed };
        return Some(format!("{sign}0.{frac_out}"));
    }
    let pos = usize::try_from(point_pos).ok()?;
    if pos >= digits.len() {
        let zeros = pos - digits.len();
        let trimmed_int = digits.trim_start_matches('0');
        if trimmed_int.is_empty() {
            return Some(format!("{sign}0.0"));
        }
        let mut int_str = String::with_capacity(trimmed_int.len() + zeros);
        int_str.push_str(trimmed_int);
        for _ in 0..zeros {
            int_str.push('0');
        }
        return Some(format!("{sign}{int_str}.0"));
    }
    let int_part = digits[..pos].trim_start_matches('0');
    let int_out = if int_part.is_empty() { "0" } else { int_part };
    let frac_part = digits[pos..].trim_end_matches('0');
    let frac_out = if frac_part.is_empty() { "0" } else { frac_part };
    Some(format!("{sign}{int_out}.{frac_out}"))
}

fn split_literal_and_format(token: &str) -> Result<(&str, FloatFormat), HookError> {
    if let Some((body, _)) = token.rsplit_once(['p', 'P']) {
        let format = FloatFormat::parse_suffix(&token[body.len()..])?;
        return Ok((body, format));
    }
    if let Some(body) = token.strip_suffix(['f', 'F']) {
        return Ok((body, FloatFormat::F32));
    }
    if let Some(body) = token.strip_suffix(['d', 'D']) {
        return Ok((body, FloatFormat::F64));
    }
    Ok((token, FloatFormat::F64))
}

fn classify_body(
    body: &str,
    original: &str,
    allow_signed_dot: bool,
) -> Result<FloatValueKind, HookError> {
    if body == "NaN" {
        return Ok(FloatValueKind::NaN);
    }
    if body == "Infinity" || body == "+Infinity" {
        return Ok(FloatValueKind::Infinity { negative: false });
    }
    if body == "-Infinity" {
        return Ok(FloatValueKind::Infinity { negative: true });
    }
    if !is_decimal_float_body(body, allow_signed_dot) {
        return Err(HookError::DomainError(format!(
            "invalid K float literal `{original}`"
        )));
    }
    let negative = body.starts_with('-');
    let mantissa = body.split_once(['e', 'E']).map_or(body, |(m, _)| m);
    let unsigned_mantissa = mantissa.strip_prefix(['+', '-']).unwrap_or(mantissa);
    let all_zero_digits = unsigned_mantissa
        .bytes()
        .all(|byte| byte == b'0' || byte == b'.');
    if all_zero_digits {
        Ok(FloatValueKind::Zero { negative })
    } else {
        Ok(FloatValueKind::Finite(body.to_owned()))
    }
}

/// Validates Reference-K `FLOAT-SYNTAX` decimal bodies:
/// - Prose-form (`allow_signed_dot = true`): `[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?`
/// - Productions-only (`allow_signed_dot = false`): `([+-]?[0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?`
fn is_decimal_float_body(body: &str, allow_signed_dot: bool) -> bool {
    let (mantissa, exponent) = match body.split_once(['e', 'E']) {
        Some((m, e)) => (m, Some(e)),
        None => (body, None),
    };
    let exponent_ok =
        exponent.is_none_or(|exp| is_ascii_digits(exp.strip_prefix(['+', '-']).unwrap_or(exp)));
    if !exponent_ok {
        return false;
    }
    if allow_signed_dot {
        let unsigned = mantissa.strip_prefix(['+', '-']).unwrap_or(mantissa);
        if let Some(fraction) = unsigned.strip_prefix('.') {
            return is_ascii_digits(fraction);
        }
        return match unsigned.split_once('.') {
            Some((whole, fraction)) => {
                is_ascii_digits(whole) && (fraction.is_empty() || is_ascii_digits(fraction))
            }
            None => is_ascii_digits(unsigned),
        };
    }
    if let Some(fraction) = mantissa.strip_prefix('.') {
        return is_ascii_digits(fraction);
    }
    let unsigned = mantissa.strip_prefix(['+', '-']).unwrap_or(mantissa);
    match unsigned.split_once('.') {
        Some((whole, fraction)) => {
            is_ascii_digits(whole) && (fraction.is_empty() || is_ascii_digits(fraction))
        }
        None => is_ascii_digits(unsigned),
    }
}

fn is_ascii_digits(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit())
}

#[cfg(test)]
mod tests {
    use std::mem::size_of;

    use super::{
        FloatFormat, FloatLiteral, FloatValueKind, LN2_DECIMAL, PI_DECIMAL, RoundingMode,
    };
    use crate::HookError;

    #[test]
    fn float_format_is_eight_bytes_and_packs_accurately() {
        assert_eq!(size_of::<FloatFormat>(), 8);

        assert_eq!(FloatFormat::F32.precision(), 24);
        assert_eq!(FloatFormat::F32.exponent_bits(), 8);
        assert_eq!(FloatFormat::F32.bias(), 127);
        assert_eq!(FloatFormat::F32.max_exponent(), 127);
        assert_eq!(FloatFormat::F32.min_exponent(), -126);

        assert_eq!(FloatFormat::F64.precision(), 53);
        assert_eq!(FloatFormat::F64.exponent_bits(), 11);
        assert_eq!(FloatFormat::F64.bias(), 1023);
        assert_eq!(FloatFormat::F64.max_exponent(), 1023);
        assert_eq!(FloatFormat::F64.min_exponent(), -1022);

        let f128 = FloatFormat::new(113, 15).expect("binary128 valid");
        assert_eq!(f128, FloatFormat::F128);
        assert_eq!(f128.bias(), 16_383);
        assert_eq!(f128.min_exponent(), -16_382);
    }

    #[test]
    fn semantic_eq_matches_exact_decimal_spelling_equality() {
        let spellings = [
            "1.0p53x11",
            "1.00p53x11",
            "0.1p53x11",
            "0.1000000000000000055511151231257827021181583404541015625p53x11",
            "0.2p53x11",
            "0.0p53x11",
            "-0.0p53x11",
            "1e-400p53x11",
            "-1e-400p53x11",
            "NaNp53x11",
            "Infinityp53x11",
            "-Infinityp53x11",
            "1e400p53x11",
            "-1e400p53x11",
            "1.5p24x8",
            "1.5f",
            "1.5d",
            "3.0p1x8",
            "4.0p1x8",
            "1.5p53x25",
            "1.50p53x25",
        ];
        let lits: Vec<FloatLiteral> = spellings
            .iter()
            .filter_map(|s| FloatLiteral::parse(s).ok())
            .collect();
        assert!(
            lits.len() >= 17,
            "{} of {} spellings parsed",
            lits.len(),
            spellings.len()
        );
        for a in &lits {
            for b in &lits {
                let by_spelling = a.format == b.format
                    && match (a.infinity_sign(), b.infinity_sign()) {
                        (Some(x), Some(y)) => x == y,
                        (None, None) => a.format_exact_decimal() == b.format_exact_decimal(),
                        _ => false,
                    };
                assert_eq!(a.semantic_eq(b), by_spelling, "{a:?} vs {b:?}");
            }
        }
        let one = FloatLiteral::parse("1.0p53x11").expect("1.0");
        assert!(one.semantic_eq(&FloatLiteral::parse("1.00p53x11").expect("1.00")));
        assert!(!one.semantic_eq(&FloatLiteral::parse("1.5d").expect("1.5d")));
    }

    #[test]
    fn thin_and_invalid_float_formats() {
        assert!(matches!(
            FloatFormat::new(0, 8),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            FloatFormat::new(24, 0),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            FloatFormat::new(24, 63),
            Err(HookError::DomainError(_))
        ));
        let p1x8 = FloatFormat::new(1, 8).expect("thin p1x8 valid");
        assert!(!p1x8.is_standard_ieee());
        let p3x1 = FloatFormat::new(3, 1).expect("thin p3x1 valid");
        assert_eq!(p3x1.bias(), 0);
        assert_eq!(p3x1.min_exponent(), 1);
    }

    #[test]
    fn parses_k_suffixes_and_special_values() {
        assert_eq!(FloatFormat::parse_suffix("f"), Ok(FloatFormat::F32));
        assert_eq!(FloatFormat::parse_suffix("d"), Ok(FloatFormat::F64));
        assert_eq!(FloatFormat::parse_suffix(""), Ok(FloatFormat::F64));
        assert_eq!(FloatFormat::parse_suffix("p24x8"), Ok(FloatFormat::F32));
        assert_eq!(FloatFormat::parse_suffix("p24e8"), Ok(FloatFormat::F32));
        assert_eq!(FloatFormat::parse_suffix("p53e11"), Ok(FloatFormat::F64));
        assert_eq!(FloatFormat::parse_suffix("p113e15"), Ok(FloatFormat::F128));
        assert_eq!(FloatFormat::parse_suffix("p113x15"), Ok(FloatFormat::F128));
        assert_eq!(FloatFormat::F64.format_suffix(), "p53x11");

        let nan = FloatLiteral::parse("NaNf").expect("NaNf");
        assert_eq!(nan.kind, FloatValueKind::NaN);
        assert_eq!(nan.format, FloatFormat::F32);
        assert_eq!(nan.format_canonical(), "NaNp24x8");

        let pos_inf = FloatLiteral::parse("Infinity").expect("Infinity");
        assert_eq!(pos_inf.kind, FloatValueKind::Infinity { negative: false });
        assert_eq!(pos_inf.format, FloatFormat::F64);

        let neg_inf = FloatLiteral::parse("-Infinityp53e11").expect("-Infinityp53e11");
        assert_eq!(neg_inf.kind, FloatValueKind::Infinity { negative: true });
        assert_eq!(neg_inf.format_canonical(), "-Infinityp53x11");

        let neg_zero = FloatLiteral::parse("-0.0d").expect("-0.0d");
        assert_eq!(neg_zero.kind, FloatValueKind::Zero { negative: true });
        assert_eq!(neg_zero.format_canonical(), "-0.0p53x11");

        let finite = FloatLiteral::parse("1.5e-2p113x15").expect("finite");
        assert_eq!(finite.format, FloatFormat::F128);
        assert_eq!(finite.kind, FloatValueKind::Finite("1.5e-2".into()));

        // Prose-form accepts `-.5`, productions-only rejects `-.5`, both reject `inf`.
        let signed_dot = FloatLiteral::parse("-.5").expect("prose-form -.5");
        assert_eq!(signed_dot.format_exact_decimal(), "-0.5p53x11");
        assert!(FloatLiteral::parse_productions_only("-.5").is_err());
        assert!(FloatLiteral::parse("inf").is_err());
    }

    #[test]
    fn canonical_rounding_and_constants() {
        assert_eq!(
            FloatLiteral::parse("1.0e1000000001p53x11")
                .expect("overflow")
                .format_exact_decimal_preserving("1.0e1000000001p53x11"),
            "1.0e+1000000001p53x11"
        );
        assert_eq!(
            FloatLiteral::parse("15e-1P1X8")
                .expect("p1 tie")
                .format_exact_decimal_preserving("15e-1P1X8"),
            "15e-1P1X8"
        );
        assert_eq!(
            FloatLiteral::parse("1.0P53X21")
                .expect("past spell box")
                .format_exact_decimal_preserving("1.0P53X21"),
            "1.0P53X21"
        );
        assert_eq!(
            FloatLiteral::parse("2.5p2x18")
                .expect("p2x18 tie")
                .format_exact_decimal_preserving("2.5p2x18"),
            "2.0p2x18"
        );
        assert_eq!(RoundingMode::default(), RoundingMode::NearestTiesToEven);
        assert!(PI_DECIMAL.starts_with("3.14159265358979323846"));
        assert!(LN2_DECIMAL.starts_with("0.69314718055994530941"));
    }
}
