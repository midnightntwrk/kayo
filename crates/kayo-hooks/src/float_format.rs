//! Zero-allocation `u64`-packed IEEE-like floating-point format descriptor, K float literal
//! parsing/formatting, rounding modes, and high-precision transcendental constants.

use std::fmt;
use std::mem::size_of;

use num_bigint::BigUint;
use serde::{Deserialize, Serialize};

use crate::HookError;

/// Maximum exponent bit width whose bias `2^(M-1) - 1` fits in a signed `i64`.
pub const MAX_EXPONENT_BITS: u32 = 62;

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
    /// Reference-K IEEE-like formats require `precision >= 2` and `2 <= exponent_bits <= 62`
    /// so trailing significand bits exist and `emin <= emax` fits in `i64`.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `precision < 2` or `exponent_bits` is outside
    /// `2..=62`.
    pub fn new(precision: u32, exponent_bits: u32) -> Result<Self, HookError> {
        if precision < 2 {
            return Err(HookError::DomainError(format!(
                "float precision {precision} must be at least 2"
            )));
        }
        if !(2..=MAX_EXPONENT_BITS).contains(&exponent_bits) {
            return Err(HookError::DomainError(format!(
                "float exponent_bits {exponent_bits} must be in 2..={MAX_EXPONENT_BITS}"
            )));
        }
        Ok(Self::pack(precision, exponent_bits))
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
    /// Parses a K `FLOAT-SYNTAX` literal (including `NaN`, `Infinity`, `-Infinity`, `-0.0`,
    /// and suffixes `f`, `d`, `p<P>x<E>`, or `p<P>e<E>`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `token` does not conform to K `FLOAT-SYNTAX` or
    /// names an invalid format.
    pub fn parse(token: &str) -> Result<Self, HookError> {
        let (body, format) = split_literal_and_format(token)?;
        let kind = classify_body(body, token)?;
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

    /// Formats the literal in exact canonical KORE decimal spelling (`1500.0p53x11`, `0.5p24x8`,
    /// `-0.0p53x11`, `Infinityp53x11`, `NaNp53x11`), rounding finite in-range IEEE binary32/64
    /// values and expanding out-of-range decimal mantissas without scientific notation.
    #[must_use]
    pub fn format_exact_decimal(&self) -> String {
        let suffix = self.format.format_suffix();
        match &self.kind {
            FloatValueKind::NaN => format!("NaN{suffix}"),
            FloatValueKind::Infinity { negative: true } => format!("-Infinity{suffix}"),
            FloatValueKind::Infinity { negative: false } => format!("Infinity{suffix}"),
            FloatValueKind::Zero { negative: true } => format!("-0.0{suffix}"),
            FloatValueKind::Zero { negative: false } => format!("0.0{suffix}"),
            FloatValueKind::Finite(body) => {
                if self.format.is_binary32()
                    && let Ok(v) = body.parse::<f32>()
                    && v.is_finite()
                {
                    return exact_kore_float(f64::from(v), FloatFormat::F32);
                }
                if self.format.is_binary64()
                    && let Ok(v) = body.parse::<f64>()
                    && v.is_finite()
                {
                    return exact_kore_float(v, FloatFormat::F64);
                }
                if let Some(expanded) = normalize_decimal_body(body) {
                    return format!("{expanded}{suffix}");
                }
                format!("{body}{suffix}")
            }
        }
    }

    /// Returns `Some(negative)` when this literal denotes positive or negative infinity in its
    /// format, including decimal literals that overflow binary32/binary64 to infinity.
    #[must_use]
    pub fn infinity_sign(&self) -> Option<bool> {
        match &self.kind {
            FloatValueKind::Infinity { negative } => Some(*negative),
            FloatValueKind::Finite(body) => {
                if self.format.is_binary32()
                    && let Ok(v) = body.parse::<f32>()
                    && v.is_infinite()
                {
                    return Some(v.is_sign_negative());
                }
                if self.format.is_binary64()
                    && let Ok(v) = body.parse::<f64>()
                    && v.is_infinite()
                {
                    return Some(v.is_sign_negative());
                }
                None
            }
            FloatValueKind::NaN | FloatValueKind::Zero { .. } => None,
        }
    }

    /// Compares two float literals by semantic IEEE value and format (treating overflow-to-infinity
    /// literals as equal to the matching signed infinity in the same format).
    #[must_use]
    pub fn semantic_eq(&self, other: &Self) -> bool {
        if self.format != other.format {
            return false;
        }
        if let (Some(neg_a), Some(neg_b)) = (self.infinity_sign(), other.infinity_sign()) {
            return neg_a == neg_b;
        }
        if self.infinity_sign().is_some() || other.infinity_sign().is_some() {
            return false;
        }
        self.format_exact_decimal() == other.format_exact_decimal()
    }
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

enum NativeFloatKind {
    Nan,
    Infinite { negative: bool },
    Zero { negative: bool },
    Finite(String),
}

/// Formats an IEEE binary32 value in canonical Reference-K text (`<val>p24x8`).
#[must_use]
pub fn canonical_f32(value: f32) -> String {
    let kind = if value.is_nan() {
        NativeFloatKind::Nan
    } else if value.is_infinite() {
        NativeFloatKind::Infinite {
            negative: value.is_sign_negative(),
        }
    } else if value == 0.0 {
        NativeFloatKind::Zero {
            negative: value.is_sign_negative(),
        }
    } else {
        NativeFloatKind::Finite(format!("{value:.8e}"))
    };
    format_native_float(kind, FloatFormat::F32)
}

/// Formats an IEEE binary64 value in canonical Reference-K text (`<val>p53x11`).
#[must_use]
pub fn canonical_f64(value: f64) -> String {
    let kind = if value.is_nan() {
        NativeFloatKind::Nan
    } else if value.is_infinite() {
        NativeFloatKind::Infinite {
            negative: value.is_sign_negative(),
        }
    } else if value == 0.0 {
        NativeFloatKind::Zero {
            negative: value.is_sign_negative(),
        }
    } else {
        NativeFloatKind::Finite(format!("{value:.16e}"))
    };
    format_native_float(kind, FloatFormat::F64)
}

/// Formats a finite or special IEEE float in exact decimal KORE spelling (`1.0p53x11`,
/// `0.3333333432674407958984375p24x8`, `-0.0p53x11`, `Infinityp53x11`, `NaNp53x11`).
#[must_use]
pub fn exact_kore_float(value: f64, format: FloatFormat) -> String {
    let suffix = format.format_suffix();
    if value.is_nan() {
        return format!("NaN{suffix}");
    }
    if value.is_infinite() {
        return if value.is_sign_negative() {
            format!("-Infinity{suffix}")
        } else {
            format!("Infinity{suffix}")
        };
    }
    if value == 0.0 {
        return if value.is_sign_negative() {
            format!("-0.0{suffix}")
        } else {
            format!("0.0{suffix}")
        };
    }
    let sign = if value.is_sign_negative() { "-" } else { "" };
    let (mut mantissa, mut exp): (u64, i32) = if format.is_binary32() {
        #[expect(clippy::cast_possible_truncation, reason = "explicit binary32 exact extraction")]
        let bits = (value as f32).to_bits();
        let raw_exp = ((bits >> 23) & 0xFF).cast_signed();
        let frac = u64::from(bits & 0x007F_FFFF);
        if raw_exp == 0 {
            (frac, -149)
        } else {
            (frac | (1_u64 << 23), raw_exp - 127 - 23)
        }
    } else {
        let bits = value.to_bits();
        let raw_exp = (((bits >> 52) & 0x7FF) as u32).cast_signed();
        let frac = bits & 0x000F_FFFF_FFFF_FFFF;
        if raw_exp == 0 {
            (frac, -1074)
        } else {
            (frac | (1_u64 << 52), raw_exp - 1023 - 52)
        }
    };
    while mantissa != 0 && (mantissa & 1) == 0 {
        mantissa >>= 1;
        exp += 1;
    }
    if exp >= 0 {
        let int_val = BigUint::from(mantissa) << exp.cast_unsigned();
        format!("{sign}{int_val}.0{suffix}")
    } else {
        let neg_exp = (-exp).cast_unsigned();
        let scaled = BigUint::from(mantissa) * BigUint::from(5_u32).pow(neg_exp);
        let digits = scaled.to_str_radix(10);
        let scale_len = usize::try_from(neg_exp).unwrap_or(usize::MAX);
        if digits.len() <= scale_len {
            let leading_zeros = "0".repeat(scale_len - digits.len());
            let frac_full = format!("{leading_zeros}{digits}");
            let trimmed = frac_full.trim_end_matches('0');
            let frac = if trimmed.is_empty() { "0" } else { trimmed };
            format!("{sign}0.{frac}{suffix}")
        } else {
            let split = digits.len() - scale_len;
            let int_part = &digits[..split];
            let frac_trimmed = digits[split..].trim_end_matches('0');
            let frac = if frac_trimmed.is_empty() {
                "0"
            } else {
                frac_trimmed
            };
            format!("{sign}{int_part}.{frac}{suffix}")
        }
    }
}

fn format_native_float(kind: NativeFloatKind, format: FloatFormat) -> String {
    let body = match kind {
        NativeFloatKind::Nan => "NaN".to_owned(),
        NativeFloatKind::Infinite { negative } => {
            if negative {
                "-Infinity".to_owned()
            } else {
                "Infinity".to_owned()
            }
        }
        NativeFloatKind::Zero { negative } => {
            if negative {
                "-0e+00".to_owned()
            } else {
                "0e+00".to_owned()
            }
        }
        NativeFloatKind::Finite(scientific) => {
            if let Some((mantissa, exp_str)) = scientific.split_once('e')
                && let Ok(exp) = exp_str.parse::<i32>()
            {
                format!("{mantissa}e{exp:+03}")
            } else {
                scientific
            }
        }
    };
    format!("{body}{format}")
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

fn classify_body(body: &str, original: &str) -> Result<FloatValueKind, HookError> {
    if body == "NaN" {
        return Ok(FloatValueKind::NaN);
    }
    if body == "Infinity" || body == "+Infinity" {
        return Ok(FloatValueKind::Infinity { negative: false });
    }
    if body == "-Infinity" {
        return Ok(FloatValueKind::Infinity { negative: true });
    }
    if !is_decimal_float_body(body) {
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
/// `([+-]?[0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?`.
fn is_decimal_float_body(body: &str) -> bool {
    let (mantissa, exponent) = match body.split_once(['e', 'E']) {
        Some((m, e)) => (m, Some(e)),
        None => (body, None),
    };
    let exponent_ok =
        exponent.is_none_or(|exp| is_ascii_digits(exp.strip_prefix(['+', '-']).unwrap_or(exp)));
    if !exponent_ok {
        return false;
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
        canonical_f32, canonical_f64,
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
    fn invalid_float_formats_are_rejected() {
        assert!(matches!(
            FloatFormat::new(0, 8),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            FloatFormat::new(1, 8),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            FloatFormat::new(24, 1),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            FloatFormat::new(24, 63),
            Err(HookError::DomainError(_))
        ));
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

        // Reference-K FLOAT-SYNTAX rejects `-.5` and `inf`.
        assert!(FloatLiteral::parse("-.5").is_err());
        assert!(FloatLiteral::parse("inf").is_err());
    }

    #[test]
    fn canonical_native_formatting_and_constants() {
        assert_eq!(canonical_f32(-0.0_f32), "-0e+00p24x8");
        assert_eq!(canonical_f64(f64::NAN), "NaNp53x11");
        assert_eq!(canonical_f64(f64::NEG_INFINITY), "-Infinityp53x11");
        assert_eq!(RoundingMode::default(), RoundingMode::NearestTiesToEven);
        assert!(PI_DECIMAL.starts_with("3.14159265358979323846"));
        assert!(LN2_DECIMAL.starts_with("0.69314718055994530941"));
    }
}
