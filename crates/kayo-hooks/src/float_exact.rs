//! Correctly rounded arbitrary-precision IEEE 754 floating-point evaluator for all K `FLOAT.*`
//! hooks, implemented in 100% pure Rust (zero `unsafe`, zero FFI, `wasm32-unknown-unknown` clean).
//!
//! # Guarantees
//! - Every rational/algebraic operation (`add`, `sub`, `mul`, `div`, `rem`, `int2float`,
//!   `rat2float`, `round`, `float2int`, `ceil`, `floor`, `trunc`, `abs`, `neg`, `min`, `max`,
//!   comparisons, `maxValue`, `minValue`, `root`) is computed from exact arbitrary-precision
//!   integers/rationals and rounded **once** to the target IEEE 754 format `(precision, exp_bits)`
//!   using round-to-nearest, ties-to-even (zero double rounding).
//! - Every transcendental operation (`sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`,
//!   `exp`, `log`, `pow`) and high-degree irrational `root` uses rigorous fixed-point interval
//!   arithmetic with Ziv's adaptive precision refinement: a result is returned only once the
//!   lower and upper interval endpoints round to the **identical** IEEE 754 datum in the target
//!   format, proving correct single rounding.

use std::cmp::Ordering;
use std::sync::{Mutex, OnceLock};

use crate::{FloatFormat, FloatLiteral, FloatValueKind, SmallInt};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};

/// Maximum significand precision (bits) guaranteed by the host for exact/rational `FLOAT.*` hooks.
pub const MAX_EXACT_PRECISION: u32 = 16_384;

/// Maximum exponent field width (bits) guaranteed by the host for `FLOAT.*` hooks (`emax <= 65535`).
pub const MAX_EXACT_EXPONENT_BITS: u32 = 17;

/// Maximum significand precision (bits) supported for transcendental `FLOAT.*` hooks via Ziv
/// refinement.
pub const MAX_TRANSCENDENTAL_PRECISION: u32 = 1_024;

/// Maximum binary exponent magnitude accepted by Payne-Hanek range reduction in `sin`/`cos`/`tan`.
pub const MAX_PAYNE_HANEK_EXP: i64 = 16_384;

/// Maximum extra guard bits attempted by Ziv's adaptive refinement loop before refusing.
const MAX_ZIV_EXTRA_BITS: u32 = 4_096;

/// Maximum bit width of `m * 2^s` for direct integer `BigUint::nth_root` before switching to
/// Ziv's `exp(ln(x) / n)`.
const MAX_DIRECT_ROOT_BITS: u64 = 131_072;

/// Maximum bit width of exact integer `x^y` before switching to Ziv's `exp(y * ln(x))`.
const MAX_DIRECT_POW_BITS: u64 = 131_072;

/// Maximum binary exponent magnitude expanded directly to non-scientific decimal digits.
const MAX_EXACT_DECIMAL_EXP: u64 = 24_000;

/// Maximum bit length for `FLOAT.float2int` results (matches `kayo_hooks::MAX_INT_RESULT_BITS`).
const MAX_FLOAT2INT_BITS: i64 = 1 << 24;

/// Error returned when a concrete `FLOAT.*` call exceeds the host's documented resource bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExactFloatError {
    /// Concrete arguments exceed the host format box or refinement budget.
    HostRefused(String),
}

/// Result alias for [`ExactFloat`] operations that may refuse host-box overflow.
pub type ExactResult<T> = Result<T, ExactFloatError>;

/// Outcome of rounding an exact decimal literal into an arbitrary `(p, e)` format for KORE
/// literal canonicalization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RationalRound {
    /// Exact single-rounded finite (or zero) datum.
    Finite(ExactFloat),
    /// Exact rational exceeds the format's finite overflow threshold.
    Overflow {
        /// `true` when the overflowing rational is negative.
        negative: bool,
    },
    /// Exact midpoint tie at `precision == 1` between two adjacent powers of two (`2^k` and
    /// `2^(k+1)`), left unruled by ties-to-even (must be kept as written).
    UnruledP1Tie,
}

/// Exact IEEE 754 binary datum in an arbitrary [`FloatFormat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactFloat {
    /// Target IEEE-like format `(precision, exponent_bits)`.
    pub format: FloatFormat,
    /// Canonical value payload.
    pub kind: ExactFloatKind,
}

/// Canonical value classification of an [`ExactFloat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExactFloatKind {
    /// Canonical quiet NaN.
    NaN,
    /// Positive or negative infinity.
    Infinity {
        /// `true` for `-Infinity`.
        negative: bool,
    },
    /// Positive or negative zero.
    Zero {
        /// `true` for `-0.0`.
        negative: bool,
    },
    /// Finite nonzero datum `(-1)^negative * significand * 2^exponent` stored in canonical odd
    /// form (`significand > 0`, `significand` odd, `significand.bits() <= format.precision()`,
    /// and `exponent >= format.min_exponent() - format.precision() + 1`).
    Finite {
        /// `true` when negative.
        negative: bool,
        /// Odd positive binary significand.
        significand: BigUint,
        /// Binary exponent of the least-significant bit of `significand`.
        exponent: i64,
    },
}

impl ExactFloat {
    /// Checks whether `format` lies inside the host's exact/rational box (`1 <= p <= 16384`,
    /// `1 <= e <= 17`).
    ///
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if `format` exceeds the host box.
    pub fn check_exact_box(format: FloatFormat, op: &str) -> ExactResult<()> {
        if format.precision() > MAX_EXACT_PRECISION
            || format.exponent_bits() > MAX_EXACT_EXPONENT_BITS
        {
            return Err(ExactFloatError::HostRefused(format!(
                "{op}: format {format} exceeds host box (max p{MAX_EXACT_PRECISION}x{MAX_EXACT_EXPONENT_BITS})"
            )));
        }
        Ok(())
    }

    /// Checks whether `format` lies inside the host's transcendental box (`1 <= p <= 1024`,
    /// `1 <= e <= 17`).
    ///
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if `format` exceeds the transcendental host box.
    pub fn check_transcendental_box(format: FloatFormat, op: &str) -> ExactResult<()> {
        if format.precision() > MAX_TRANSCENDENTAL_PRECISION
            || format.exponent_bits() > MAX_EXACT_EXPONENT_BITS
        {
            return Err(ExactFloatError::HostRefused(format!(
                "{op}: format {format} exceeds transcendental host box (max p{MAX_TRANSCENDENTAL_PRECISION}x{MAX_EXACT_EXPONENT_BITS})"
            )));
        }
        Ok(())
    }

    /// Constructs a canonical quiet `NaN` in `format`.
    #[must_use]
    pub const fn nan(format: FloatFormat) -> Self {
        Self {
            format,
            kind: ExactFloatKind::NaN,
        }
    }

    /// Constructs `±Infinity` in `format`.
    #[must_use]
    pub const fn infinity(format: FloatFormat, negative: bool) -> Self {
        Self {
            format,
            kind: ExactFloatKind::Infinity { negative },
        }
    }

    /// Constructs `±0.0` in `format`.
    #[must_use]
    pub const fn zero(format: FloatFormat, negative: bool) -> Self {
        Self {
            format,
            kind: ExactFloatKind::Zero { negative },
        }
    }

    /// Constructs `±1.0` in `format`.
    #[must_use]
    pub fn one(format: FloatFormat, negative: bool) -> Self {
        Self {
            format,
            kind: ExactFloatKind::Finite {
                negative,
                significand: BigUint::one(),
                exponent: 0,
            },
        }
    }

    /// Returns `true` when this value is `NaN`.
    #[must_use]
    pub const fn is_nan(&self) -> bool {
        matches!(self.kind, ExactFloatKind::NaN)
    }

    /// Returns `true` when this value is `±0.0`.
    #[must_use]
    pub const fn is_zero(&self) -> bool {
        matches!(self.kind, ExactFloatKind::Zero { .. })
    }

    /// Returns `true` when this value is `±Infinity`.
    #[must_use]
    pub const fn is_infinite(&self) -> bool {
        matches!(self.kind, ExactFloatKind::Infinity { .. })
    }

    /// Returns `true` when the sign bit is negative (`false` for canonical `NaN`).
    #[must_use]
    pub const fn is_sign_negative(&self) -> bool {
        match self.kind {
            ExactFloatKind::NaN => false,
            ExactFloatKind::Infinity { negative }
            | ExactFloatKind::Zero { negative }
            | ExactFloatKind::Finite { negative, .. } => negative,
        }
    }

    /// Constructs a canonical finite datum, stripping trailing binary zeros from `significand`.
    fn make_finite(format: FloatFormat, negative: bool, mut significand: BigUint, mut exponent: i64) -> Self {
        if significand.is_zero() {
            return Self::zero(format, negative);
        }
        if let Some(tz) = significand.trailing_zeros()
            && tz > 0
        {
            significand >>= tz;
            exponent = exponent.saturating_add(tz.cast_signed());
        }
        Self {
            format,
            kind: ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            },
        }
    }

    /// Parses any valid K float literal into its exact single-rounded [`ExactFloat`] datum.
    ///
    /// Returns `Ok(None)` if `token` is not syntactically a valid K float literal, or
    /// `Err(HostRefused)` if the format exceeds the host box.
    ///
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the literal's format exceeds the host box.
    pub fn parse(token: &str) -> ExactResult<Option<Self>> {
        let Ok(lit) = FloatLiteral::parse(token) else {
            return Ok(None);
        };
        let format = lit.format;
        Self::check_exact_box(format, "FLOAT.parse")?;
        match lit.kind {
            FloatValueKind::NaN => Ok(Some(Self::nan(format))),
            FloatValueKind::Infinity { negative } => Ok(Some(Self::infinity(format, negative))),
            FloatValueKind::Zero { negative } => Ok(Some(Self::zero(format, negative))),
            FloatValueKind::Finite(body) => Ok(Self::parse_decimal_body(&body, format)),
        }
    }

    /// Parses a finite decimal body into `format` for KORE literal canonicalization, distinguishing
    /// exact finite rounding, past-range overflow, and unruled `p == 1` midpoint ties.
    #[must_use]
    pub fn parse_decimal_for_canonical(body: &str, format: FloatFormat) -> Option<RationalRound> {
        let negative = body.starts_with('-');
        let unsigned = body.strip_prefix(['+', '-']).unwrap_or(body);
        let (mantissa, dec_exp_part) = match unsigned.split_once(['e', 'E']) {
            Some((m, e)) => (m, e.parse::<i64>().ok()?),
            None => (unsigned, 0_i64),
        };
        let (whole, frac) = match mantissa.split_once('.') {
            Some((w, f)) => (w, f),
            None => (mantissa, ""),
        };
        let frac_trimmed = frac.trim_end_matches('0');
        let mut combined = String::with_capacity(whole.len() + frac_trimmed.len());
        combined.push_str(whole);
        combined.push_str(frac_trimmed);
        let digits = combined.trim_start_matches('0');
        if digits.is_empty() {
            return Some(RationalRound::Finite(Self::zero(format, negative)));
        }
        let frac_len = i64::try_from(frac_trimmed.len()).ok()?;
        let dec_exp = dec_exp_part.checked_sub(frac_len)?;

        // Fast magnitude bounds before constructing 10^|dec_exp|.
        let digit_count = i64::try_from(digits.len()).ok()?;
        let min_sub_exp = min_subnormal_exp(format);
        let top_dec = i128::from(digit_count) + i128::from(dec_exp);
        let approx_log2_lo = if top_dec > 0 {
            (top_dec - 1) * 3
        } else {
            (top_dec - 1) * 4
        };
        let approx_log2_hi = if top_dec >= 0 {
            top_dec * 4
        } else {
            top_dec * 3
        };
        if approx_log2_lo > i128::from(format.max_exponent()) + 2 {
            return Some(RationalRound::Overflow { negative });
        }
        if approx_log2_hi < i128::from(min_sub_exp) - 4 {
            return Some(RationalRound::Finite(Self::zero(format, negative)));
        }

        // Guard against constructing enormous powers of 10 on uncomputed formats.
        if dec_exp.unsigned_abs() > 80_000 {
            return None;
        }
        let num_digits = BigUint::parse_bytes(digits.as_bytes(), 10)?;
        let (num, den) = if dec_exp >= 0 {
            let exp_u32 = u32::try_from(dec_exp).ok()?;
            let scale = BigUint::from(10_u32).pow(exp_u32);
            (num_digits * scale, BigUint::one())
        } else {
            let exp_u32 = u32::try_from(dec_exp.unsigned_abs()).ok()?;
            let scale = BigUint::from(10_u32).pow(exp_u32);
            (num_digits, scale)
        };
        Some(Self::round_rational_checked(negative, num, den, 0, format))
    }

    fn parse_decimal_body(body: &str, format: FloatFormat) -> Option<Self> {
        match Self::parse_decimal_for_canonical(body, format)? {
            RationalRound::Finite(f) => Some(f),
            RationalRound::Overflow { negative } => Some(Self::infinity(format, negative)),
            RationalRound::UnruledP1Tie => None,
        }
    }

    /// Converts an arbitrary-precision integer into `format` with exact single rounding
    /// (round-to-nearest, ties-to-even).
    ///
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if `format` exceeds the host box.
    pub fn from_small_int(val: &SmallInt, format: FloatFormat) -> ExactResult<Self> {
        Self::check_exact_box(format, "FLOAT.int2float")?;
        if val.is_zero() {
            return Ok(Self::zero(format, false));
        }
        let bi = val.to_bigint();
        let (sign, mag) = bi.into_parts();
        let negative = sign == Sign::Minus;
        Ok(Self::from_rational(negative, mag, BigUint::one(), 0, format))
    }

    /// Converts an exact rational `numer / denom` (`denom != 0`) into `format` with exact single
    /// rounding (round-to-nearest, ties-to-even).
    ///
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if `format` exceeds the host box.
    pub fn from_small_rational(
        numer: &SmallInt,
        denom: &SmallInt,
        format: FloatFormat,
    ) -> ExactResult<Self> {
        Self::check_exact_box(format, "FLOAT.rat2float")?;
        let negative = numer.is_negative() ^ denom.is_negative();
        if numer.is_zero() {
            return Ok(Self::zero(format, false));
        }
        let (_, num_mag) = numer.to_bigint().into_parts();
        let (_, den_mag) = denom.to_bigint().into_parts();
        Ok(Self::from_rational(negative, num_mag, den_mag, 0, format))
    }

    /// Core exact single-rounding primitive that also distinguishes past-range overflow and
    /// unruled `precision == 1` midpoint ties.
    #[must_use]
    pub fn round_rational_checked(
        negative: bool,
        num: BigUint,
        den: BigUint,
        pow2: i64,
        format: FloatFormat,
    ) -> RationalRound {
        if num.is_zero() {
            return RationalRound::Finite(Self::zero(format, negative));
        }
        if den.is_zero() {
            return RationalRound::Overflow { negative };
        }

        let prec = i128::from(format.precision());
        let emax = i128::from(format.max_exponent());
        let min_sub = i128::from(min_subnormal_exp(format));

        let floor_log2 = floor_log2_rational(&num, &den, pow2);

        if floor_log2 > emax {
            return RationalRound::Overflow { negative };
        }
        if floor_log2 < min_sub - 1 {
            return RationalRound::Finite(Self::zero(format, negative));
        }

        let u_i128 = (floor_log2 - prec + 1).max(min_sub);
        let shift = i128::from(pow2) - u_i128;

        // Fast exact O(1)-memory path when denominator is 1 and we are shifting right.
        let mut is_exact_tie = false;
        let mut q = if den.is_one() && shift < 0 {
            let k = u64_from_nonneg_i128(-shift);
            let mut quot = &num >> k;
            let round_bit = num.bit(k - 1);
            let sticky_bit = num.trailing_zeros().is_some_and(|tz| tz < k - 1);
            if round_bit && !sticky_bit {
                is_exact_tie = true;
            }
            if round_bit && (sticky_bit || quot.bit(0)) {
                quot += 1_u32;
            }
            quot
        } else if den.is_one() {
            // shift >= 0: exact integer, no rounding needed.
            num << u64_from_nonneg_i128(shift)
        } else {
            let (n2, d2) = if shift >= 0 {
                (num << u64_from_nonneg_i128(shift), den)
            } else {
                (num, den << u64_from_nonneg_i128(-shift))
            };
            let mut quot = &n2 / &d2;
            let rem = n2 - &quot * &d2;
            let twice_rem = rem << 1_u32;
            match twice_rem.cmp(&d2) {
                Ordering::Greater => quot += 1_u32,
                Ordering::Equal => {
                    is_exact_tie = true;
                    if quot.bit(0) {
                        quot += 1_u32;
                    }
                }
                Ordering::Less => {}
            }
            quot
        };

        // At `precision == 1`, a midpoint tie between two nonzero powers of two (`2^k` and
        // `2^(k+1)`, where pre-round `quot == 1`) has no even significand and is unruled.
        if format.precision() == 1 && is_exact_tie && floor_log2 >= min_sub {
            return RationalRound::UnruledP1Tie;
        }

        if q.is_zero() {
            return RationalRound::Finite(Self::zero(format, negative));
        }

        let mut u = i64::try_from(u_i128).unwrap_or(i64::MAX);
        let prec_u64 = u64::from(format.precision());
        while q.bits() > prec_u64 {
            q >>= 1_u32;
            u = u.saturating_add(1);
        }
        let top_exp = i128::from(u) + i128::from(q.bits()) - 1;
        if top_exp > emax {
            return RationalRound::Overflow { negative };
        }
        // For `e == 1` (subnormals only, `emax == 0, emin == 1`), `q` cannot reach `2^(p-1)`
        // (which has biased exponent 1 = Infinity/NaN).
        if format.exponent_bits() == 1 && q.bits() >= prec_u64 {
            return RationalRound::Overflow { negative };
        }

        RationalRound::Finite(Self::make_finite(format, negative, q, u))
    }

    /// Core exact single-rounding primitive: converts `(-1)^negative * (num / den) * 2^pow2`
    /// (`num > 0`, `den > 0`) to `format` using IEEE 754 round-to-nearest, ties-to-even.
    #[must_use]
    pub fn from_rational(
        negative: bool,
        num: BigUint,
        den: BigUint,
        pow2: i64,
        format: FloatFormat,
    ) -> Self {
        let tie_exponent = (format.precision() == 1 && !num.is_zero() && !den.is_zero())
            .then(|| floor_log2_rational(&num, &den, pow2) + 1);
        match Self::round_rational_checked(negative, num, den, pow2, format) {
            RationalRound::Finite(f) => f,
            RationalRound::Overflow { negative } => Self::infinity(format, negative),
            RationalRound::UnruledP1Tie => {
                // Numeric ops resolve the `p == 1` midpoint tie away from zero: `2^(k+1)`.
                match tie_exponent.and_then(|e| i64::try_from(e).ok()) {
                    Some(e)
                        if i128::from(e) <= i128::from(format.max_exponent())
                            && format.exponent_bits() > 1 =>
                    {
                        Self::make_finite(format, negative, BigUint::one(), e)
                    }
                    _ => Self::infinity(format, negative),
                }
            }
        }
    }

    /// Rounds `(-1)^negative * (mag + eps) * 2^exp2` where `0 < eps < 1` if `sticky` is true
    /// (else `eps == 0`) to `format` with exact single rounding (round-to-nearest, ties-to-even).
    ///
    /// Requires `mag > 0` and `exp2 <= target_quantum - 1` whenever `sticky` is true so `eps` lies
    /// strictly below the half-ulp boundary.
    #[must_use]
    pub fn from_int_with_sticky(
        negative: bool,
        mag: BigUint,
        exp2: i64,
        sticky: bool,
        format: FloatFormat,
    ) -> Self {
        if !sticky {
            return Self::from_rational(negative, mag, BigUint::one(), exp2, format);
        }
        if mag.is_zero() {
            // Exact real value is strictly in (0, 2^exp2).
            let min_sub = i128::from(min_subnormal_exp(format));
            if i128::from(exp2) < min_sub {
                return Self::zero(format, negative);
            }
            // Value is strictly positive, handled only if caller respected guard bits.
            return Self::zero(format, negative);
        }

        let prec = i128::from(format.precision());
        let emax = i128::from(format.max_exponent());
        let min_sub = i128::from(min_subnormal_exp(format));

        // Since mag >= 1 and 0 < eps < 1, floor(log2(mag + eps)) == floor(log2(mag)) == mag.bits() - 1.
        let floor_log2 = i128::from(mag.bits()) - 1 + i128::from(exp2);
        if floor_log2 > emax {
            return Self::infinity(format, negative);
        }
        if floor_log2 < min_sub - 1 {
            return Self::zero(format, negative);
        }

        let u_i128 = (floor_log2 - prec + 1).max(min_sub);
        let shift = i128::from(exp2) - u_i128;
        debug_assert!(shift < 0, "sticky rounding requires at least one guard bit");
        let k = u64_from_nonneg_i128(-shift);

        let mut q = &mag >> k;
        let round_bit = mag.bit(k - 1);
        // Because `sticky` is true (eps > 0), any round_bit == 1 is strictly above the midpoint!
        if round_bit {
            q += 1_u32;
        }

        if q.is_zero() {
            return Self::zero(format, negative);
        }

        let mut u = i64::try_from(u_i128).unwrap_or(i64::MAX);
        let prec_u64 = u64::from(format.precision());
        while q.bits() > prec_u64 {
            q >>= 1_u32;
            u = u.saturating_add(1);
        }
        let top_exp = i128::from(u) + i128::from(q.bits()) - 1;
        if top_exp > emax {
            return Self::infinity(format, negative);
        }

        Self::make_finite(format, negative, q, u)
    }

    /// Rounds a signed dyadic value `val * 2^exp2` into `format`.
    #[must_use]
    fn from_signed_dyadic(
        val: &BigInt,
        exp2: i64,
        zero_negative: bool,
        format: FloatFormat,
    ) -> Self {
        if val.is_zero() {
            return Self::zero(format, zero_negative);
        }
        let negative = val.is_negative();
        let mag = val.magnitude().clone();
        Self::from_rational(negative, mag, BigUint::one(), exp2, format)
    }

    /// Rounds this float into `target` format with exact single rounding.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if `target` exceeds the host box.
    pub fn round_to(&self, target: FloatFormat) -> ExactResult<Self> {
        Self::check_exact_box(target, "FLOAT.round")?;
        Ok(match &self.kind {
            ExactFloatKind::NaN => Self::nan(target),
            ExactFloatKind::Infinity { negative } => Self::infinity(target, *negative),
            ExactFloatKind::Zero { negative } => Self::zero(target, *negative),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => Self::from_rational(
                *negative,
                significand.clone(),
                BigUint::one(),
                *exponent,
                target,
            ),
        })
    }

    /// Returns the IEEE/KORE `FLOAT.exponent` value (returning `None` for `NaN`, `emin - 1` for
    /// `±0.0`, `emin` for subnormals per `exponent-emin`, and `emax + 1` for `±Infinity`).
    #[must_use]
    pub fn exponent(&self) -> Option<SmallInt> {
        let emin = self.format.min_exponent();
        let emax = self.format.max_exponent();
        match &self.kind {
            ExactFloatKind::NaN => None,
            ExactFloatKind::Infinity { .. } => Some(SmallInt::from(emax + 1)),
            ExactFloatKind::Zero { .. } => Some(SmallInt::from(emin - 1)),
            ExactFloatKind::Finite {
                significand,
                exponent,
                ..
            } => {
                let bits = i64::try_from(significand.bits()).ok()?;
                let top = exponent.checked_add(bits)?.checked_sub(1)?;
                if top < emin {
                    Some(SmallInt::from(emin))
                } else {
                    Some(SmallInt::from(top))
                }
            }
        }
    }

    /// Truncating conversion to integer (`FLOAT.float2int`).
    ///
    /// Returns `Ok(None)` for `NaN` or `±Infinity`, `Err(HostRefused)` if the integer exceeds
    /// [`MAX_FLOAT2INT_BITS`].
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the integer exceeds [`MAX_FLOAT2INT_BITS`].
    pub fn float2int(&self) -> ExactResult<Option<SmallInt>> {
        match &self.kind {
            ExactFloatKind::NaN | ExactFloatKind::Infinity { .. } => Ok(None),
            ExactFloatKind::Zero { .. } => Ok(Some(SmallInt::ZERO)),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let mag = if *exponent >= 0 {
                    let out_bits = i64::try_from(significand.bits())
                        .unwrap_or(i64::MAX)
                        .saturating_add(*exponent);
                    if out_bits > MAX_FLOAT2INT_BITS {
                        return Err(ExactFloatError::HostRefused(format!(
                            "FLOAT.float2int: result bit length {out_bits} exceeds limit {MAX_FLOAT2INT_BITS}"
                        )));
                    }
                    significand << exponent.cast_unsigned()
                } else {
                    let shift = (-*exponent).cast_unsigned();
                    if shift >= significand.bits() {
                        BigUint::zero()
                    } else {
                        significand >> shift
                    }
                };
                if mag.is_zero() {
                    return Ok(Some(SmallInt::ZERO));
                }
                let sign = if *negative { Sign::Minus } else { Sign::Plus };
                Ok(Some(SmallInt::from_bigint(BigInt::from_biguint(sign, mag))))
            }
        }
    }

    /// Returns `-self` (flipping the sign bit on finite values, zeros, and infinities; `NaN` stays `NaN`).
    #[must_use]
    pub fn neg(&self) -> Self {
        match &self.kind {
            ExactFloatKind::NaN => self.clone(),
            ExactFloatKind::Infinity { negative } => Self::infinity(self.format, !negative),
            ExactFloatKind::Zero { negative } => Self::zero(self.format, !negative),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => Self {
                format: self.format,
                kind: ExactFloatKind::Finite {
                    negative: !negative,
                    significand: significand.clone(),
                    exponent: *exponent,
                },
            },
        }
    }

    /// Returns `|self|` (clearing the sign bit on finite values, zeros, and infinities; `NaN` stays `NaN`).
    #[must_use]
    pub fn abs(&self) -> Self {
        match &self.kind {
            ExactFloatKind::NaN => self.clone(),
            ExactFloatKind::Infinity { .. } => Self::infinity(self.format, false),
            ExactFloatKind::Zero { .. } => Self::zero(self.format, false),
            ExactFloatKind::Finite {
                significand,
                exponent,
                ..
            } => Self {
                format: self.format,
                kind: ExactFloatKind::Finite {
                    negative: false,
                    significand: significand.clone(),
                    exponent: *exponent,
                },
            },
        }
    }

    /// Exact `FLOAT.trunc` (round toward zero to integral value in `self.format`).
    #[must_use]
    pub fn trunc(&self) -> Self {
        match &self.kind {
            ExactFloatKind::NaN
            | ExactFloatKind::Infinity { .. }
            | ExactFloatKind::Zero { .. } => self.clone(),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                if *exponent >= 0 {
                    return self.clone();
                }
                let shift = (-*exponent).cast_unsigned();
                if shift >= significand.bits() {
                    return Self::zero(self.format, *negative);
                }
                let int_part = significand >> shift;
                Self::from_rational(*negative, int_part, BigUint::one(), 0, self.format)
            }
        }
    }

    /// Exact `FLOAT.floor` (round toward `-Infinity` to integral value in `self.format`).
    #[must_use]
    pub fn floor(&self) -> Self {
        match &self.kind {
            ExactFloatKind::NaN
            | ExactFloatKind::Infinity { .. }
            | ExactFloatKind::Zero { .. } => self.clone(),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                if *exponent >= 0 {
                    return self.clone();
                }
                let shift = (-*exponent).cast_unsigned();
                let int_part = if shift >= significand.bits() {
                    BigUint::zero()
                } else {
                    significand >> shift
                };
                // Because `significand` is canonical odd and `exponent < 0`, the fractional part
                // is strictly nonzero.
                if *negative {
                    Self::from_rational(true, int_part + 1_u32, BigUint::one(), 0, self.format)
                } else if int_part.is_zero() {
                    Self::zero(self.format, false)
                } else {
                    Self::from_rational(false, int_part, BigUint::one(), 0, self.format)
                }
            }
        }
    }

    /// Exact `FLOAT.ceil` (round toward `+Infinity` to integral value in `self.format`).
    #[must_use]
    pub fn ceil(&self) -> Self {
        match &self.kind {
            ExactFloatKind::NaN
            | ExactFloatKind::Infinity { .. }
            | ExactFloatKind::Zero { .. } => self.clone(),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                if *exponent >= 0 {
                    return self.clone();
                }
                let shift = (-*exponent).cast_unsigned();
                let int_part = if shift >= significand.bits() {
                    BigUint::zero()
                } else {
                    significand >> shift
                };
                if *negative {
                    if int_part.is_zero() {
                        Self::zero(self.format, true)
                    } else {
                        Self::from_rational(true, int_part, BigUint::one(), 0, self.format)
                    }
                } else {
                    Self::from_rational(false, int_part + 1_u32, BigUint::one(), 0, self.format)
                }
            }
        }
    }

    /// Largest finite value of `format`: `(2^p - 1) * 2^(emax - p + 1)` (or `(2^(p-1) - 1) * 2^(2 - p)`
    /// for subnormal-only `e == 1`).
    ///
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if `format` exceeds the host box.
    pub fn max_value(format: FloatFormat) -> ExactResult<Self> {
        Self::check_exact_box(format, "FLOAT.maxValue")?;
        let p = format.precision();
        if format.exponent_bits() == 1 {
            if p <= 1 {
                return Ok(Self::zero(format, false));
            }
            let sig = (BigUint::one() << (p - 1)) - 1_u32;
            let exp = min_subnormal_exp(format);
            return Ok(Self::make_finite(format, false, sig, exp));
        }
        let sig = (BigUint::one() << p) - 1_u32;
        let exp = format.max_exponent() - i64::from(p) + 1;
        Ok(Self::make_finite(format, false, sig, exp))
    }

    /// Smallest positive subnormal value of `format`: `1 * 2^(emin - p + 1)`.
    ///
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if `format` exceeds the host box.
    pub fn min_value(format: FloatFormat) -> ExactResult<Self> {
        Self::check_exact_box(format, "FLOAT.minValue")?;
        let exp = min_subnormal_exp(format);
        Ok(Self::make_finite(format, false, BigUint::one(), exp))
    }

    /// IEEE mathematical comparison (returns `None` if either operand is `NaN`; treats `+0.0 == -0.0`).
    #[must_use]
    pub fn partial_cmp_ieee(&self, other: &Self) -> Option<Ordering> {
        match (&self.kind, &other.kind) {
            (ExactFloatKind::NaN, _) | (_, ExactFloatKind::NaN) => None,
            (
                ExactFloatKind::Infinity { negative: a },
                ExactFloatKind::Infinity { negative: b },
            ) => Some(b.cmp(a)),
            (ExactFloatKind::Infinity { negative: true }, _) => Some(Ordering::Less),
            (ExactFloatKind::Infinity { negative: false }, _)
            | (_, ExactFloatKind::Infinity { negative: true }) => Some(Ordering::Greater),
            (_, ExactFloatKind::Infinity { negative: false }) => Some(Ordering::Less),
            (ExactFloatKind::Zero { .. }, ExactFloatKind::Zero { .. }) => Some(Ordering::Equal),
            (ExactFloatKind::Zero { .. }, ExactFloatKind::Finite { negative, .. }) => {
                Some(if *negative {
                    Ordering::Greater
                } else {
                    Ordering::Less
                })
            }
            (ExactFloatKind::Finite { negative, .. }, ExactFloatKind::Zero { .. }) => {
                Some(if *negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                })
            }
            (
                ExactFloatKind::Finite {
                    negative: na,
                    significand: sa,
                    exponent: ea,
                },
                ExactFloatKind::Finite {
                    negative: nb,
                    significand: sb,
                    exponent: eb,
                },
            ) => {
                if na != nb {
                    return Some(if *na { Ordering::Less } else { Ordering::Greater });
                }
                let mag_ord = cmp_positive_dyadic(sa, *ea, sb, *eb);
                Some(if *na { mag_ord.reverse() } else { mag_ord })
            }
        }
    }

    /// Exact IEEE `FLOAT.add` with single rounding (returns `None` on format mismatch).
    #[must_use]
    pub fn add(&self, other: &Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let fmt = self.format;
        match (&self.kind, &other.kind) {
            (ExactFloatKind::NaN, _) | (_, ExactFloatKind::NaN) => Some(Self::nan(fmt)),
            (
                ExactFloatKind::Infinity { negative: a },
                ExactFloatKind::Infinity { negative: b },
            ) => {
                if a == b {
                    Some(Self::infinity(fmt, *a))
                } else {
                    Some(Self::nan(fmt))
                }
            }
            (ExactFloatKind::Infinity { negative }, _)
            | (_, ExactFloatKind::Infinity { negative }) => Some(Self::infinity(fmt, *negative)),
            (ExactFloatKind::Zero { negative: a }, ExactFloatKind::Zero { negative: b }) => {
                Some(Self::zero(fmt, *a && *b))
            }
            (ExactFloatKind::Zero { .. }, _) => Some(other.clone()),
            (_, ExactFloatKind::Zero { .. }) => Some(self.clone()),
            (
                ExactFloatKind::Finite {
                    negative: na,
                    significand: sa,
                    exponent: ea,
                },
                ExactFloatKind::Finite {
                    negative: nb,
                    significand: sb,
                    exponent: eb,
                },
            ) => {
                let top_a = i128::from(*ea) + i128::from(sa.bits()) - 1;
                let top_b = i128::from(*eb) + i128::from(sb.bits()) - 1;
                let prec_gap = i128::from(fmt.precision()) + 4;
                // When the exponent gap exceeds `prec + 4`, the smaller operand is strictly below
                // 1/4 of the half-ulp of the larger operand (even across a power-of-2 boundary),
                // so the sum rounds strictly to the larger operand in O(1).
                if top_a - top_b > prec_gap {
                    return Some(self.clone());
                }
                if top_b - top_a > prec_gap {
                    return Some(other.clone());
                }

                let base_exp = (*ea).min(*eb);
                let va = BigInt::from_biguint(
                    if *na { Sign::Minus } else { Sign::Plus },
                    sa << (*ea - base_exp).cast_unsigned(),
                );
                let vb = BigInt::from_biguint(
                    if *nb { Sign::Minus } else { Sign::Plus },
                    sb << (*eb - base_exp).cast_unsigned(),
                );
                let sum = va + vb;
                if sum.is_zero() {
                    return Some(Self::zero(fmt, false));
                }
                let (sign, mag) = sum.into_parts();
                Some(Self::from_rational(
                    sign == Sign::Minus,
                    mag,
                    BigUint::one(),
                    base_exp,
                    fmt,
                ))
            }
        }
    }

    /// Exact IEEE `FLOAT.sub` with single rounding.
    #[must_use]
    pub fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg())
    }

    /// Exact IEEE `FLOAT.mul` with single rounding.
    #[must_use]
    pub fn mul(&self, other: &Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let fmt = self.format;
        match (&self.kind, &other.kind) {
            (ExactFloatKind::NaN, _)
            | (_, ExactFloatKind::NaN)
            | (ExactFloatKind::Infinity { .. }, ExactFloatKind::Zero { .. })
            | (ExactFloatKind::Zero { .. }, ExactFloatKind::Infinity { .. }) => Some(Self::nan(fmt)),
            (ExactFloatKind::Infinity { negative: a }, _) => {
                Some(Self::infinity(fmt, a ^ other.is_sign_negative()))
            }
            (_, ExactFloatKind::Infinity { negative: b }) => {
                Some(Self::infinity(fmt, self.is_sign_negative() ^ b))
            }
            (ExactFloatKind::Zero { negative: a }, _) => {
                Some(Self::zero(fmt, a ^ other.is_sign_negative()))
            }
            (_, ExactFloatKind::Zero { negative: b }) => {
                Some(Self::zero(fmt, self.is_sign_negative() ^ b))
            }
            (
                ExactFloatKind::Finite {
                    negative: na,
                    significand: sa,
                    exponent: ea,
                },
                ExactFloatKind::Finite {
                    negative: nb,
                    significand: sb,
                    exponent: eb,
                },
            ) => Some(Self::from_rational(
                na ^ nb,
                sa * sb,
                BigUint::one(),
                ea.checked_add(*eb)?,
                fmt,
            )),
        }
    }

    /// Exact IEEE `FLOAT.div` with single rounding.
    #[must_use]
    pub fn div(&self, other: &Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let fmt = self.format;
        match (&self.kind, &other.kind) {
            (ExactFloatKind::NaN, _)
            | (_, ExactFloatKind::NaN)
            | (ExactFloatKind::Infinity { .. }, ExactFloatKind::Infinity { .. })
            | (ExactFloatKind::Zero { .. }, ExactFloatKind::Zero { .. }) => Some(Self::nan(fmt)),
            (ExactFloatKind::Infinity { negative: a }, _) => {
                Some(Self::infinity(fmt, a ^ other.is_sign_negative()))
            }
            (_, ExactFloatKind::Infinity { negative: b }) => {
                Some(Self::zero(fmt, self.is_sign_negative() ^ b))
            }
            (_, ExactFloatKind::Zero { negative: b }) => {
                Some(Self::infinity(fmt, self.is_sign_negative() ^ b))
            }
            (ExactFloatKind::Zero { negative: a }, _) => {
                Some(Self::zero(fmt, a ^ other.is_sign_negative()))
            }
            (
                ExactFloatKind::Finite {
                    negative: na,
                    significand: sa,
                    exponent: ea,
                },
                ExactFloatKind::Finite {
                    negative: nb,
                    significand: sb,
                    exponent: eb,
                },
            ) => Some(Self::from_rational(
                na ^ nb,
                sa.clone(),
                sb.clone(),
                ea.checked_sub(*eb)?,
                fmt,
            )),
        }
    }

    /// Exact IEEE 754 `FLOAT.rem` (`x - n * y` where `n = round_ties_even(x / y)`).
    ///
    /// Uses modular exponentiation modulo `2 * my` when `ex > ey` so arbitrarily large exponent
    /// gaps (such as `1e300 % 3.0` or `1e10000p16384x17 % 3.0p16384x17`) execute in `O(log(ex - ey))`
    /// time and `O(prec)` memory with 100% exactness, including ties-to-even parity.
    #[must_use]
    pub fn rem(&self, other: &Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let fmt = self.format;
        match (&self.kind, &other.kind) {
            (ExactFloatKind::NaN | ExactFloatKind::Infinity { .. }, _)
            | (_, ExactFloatKind::NaN | ExactFloatKind::Zero { .. }) => Some(Self::nan(fmt)),
            (_, ExactFloatKind::Infinity { .. }) | (ExactFloatKind::Zero { .. }, _) => {
                Some(self.clone())
            }
            (
                ExactFloatKind::Finite {
                    negative: sx,
                    significand: mx,
                    exponent: ex,
                },
                ExactFloatKind::Finite {
                    significand: my,
                    exponent: ey,
                    ..
                },
            ) => {
                let top_x = i128::from(*ex) + i128::from(mx.bits()) - 1;
                let top_y = i128::from(*ey) + i128::from(my.bits()) - 1;

                // If |x| < |y| / 2 strictly, nearest integer quotient is 0 so rem = x.
                if top_x <= top_y - 2 {
                    return Some(self.clone());
                }

                if *ex <= *ey {
                    let shift = (*ey - *ex).cast_unsigned();
                    let denom = my << shift;
                    let q = mx / &denom;
                    let r = mx - &q * &denom;
                    if r.is_zero() {
                        return Some(Self::zero(fmt, *sx));
                    }
                    let twice_r = &r << 1_u32;
                    let round_up = match twice_r.cmp(&denom) {
                        Ordering::Greater => true,
                        Ordering::Equal => q.bit(0),
                        Ordering::Less => false,
                    };
                    if round_up {
                        let mag = denom - r;
                        Some(Self::from_rational(!*sx, mag, BigUint::one(), *ex, fmt))
                    } else {
                        Some(Self::from_rational(*sx, r, BigUint::one(), *ex, fmt))
                    }
                } else {
                    // ex > ey: compute (mx * 2^d) mod (2 * my) in O(log d) via modpow.
                    // Writing mx * 2^d = Q * (2 * my) + rem2 with 0 <= rem2 < 2 * my:
                    //   rem2 < my  => q = 2Q (even), rem = rem2
                    //   rem2 >= my => q = 2Q + 1 (odd), rem = rem2 - my
                    let d = (*ex - *ey).cast_unsigned();
                    let two_my = my << 1_u32;
                    let pow2_mod = BigUint::from(2_u32).modpow(&BigUint::from(d), &two_my);
                    let rem2 = ((mx % &two_my) * pow2_mod) % &two_my;
                    let (q_odd, r) = if rem2 >= *my {
                        (true, rem2 - my)
                    } else {
                        (false, rem2)
                    };
                    if r.is_zero() {
                        return Some(Self::zero(fmt, *sx));
                    }
                    let twice_r = &r << 1_u32;
                    let round_up = match twice_r.cmp(my) {
                        Ordering::Greater => true,
                        Ordering::Equal => q_odd,
                        Ordering::Less => false,
                    };
                    if round_up {
                        let mag = my - r;
                        Some(Self::from_rational(!*sx, mag, BigUint::one(), *ey, fmt))
                    } else {
                        Some(Self::from_rational(*sx, r, BigUint::one(), *ey, fmt))
                    }
                }
            }
        }
    }

    /// Correctly rounded `FLOAT.root(self, n)` for positive integer `n >= 1`.
    ///
    /// Uses exact `BigUint::nth_root` + exact sticky bit whenever `n * (prec + 6) <= 131_072`
    /// (covering all binary64 roots up to degree > 2,200), exact power-of-2 reduction, fast
    /// asymptotic-to-1 short-circuit for huge degrees (`10^30`), and Ziv's `exp(ln(x) / n)`
    /// for intermediate high degrees.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host
    /// limits, or if `degree` is negative (outside the unsigned `mpfr_rootn_ui` domain).
    /// `degree == 0` yields NaN, matching `mpfr_rootn_ui(x, 0)`.
    pub fn root(&self, degree: &SmallInt) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_exact_box(fmt, "FLOAT.root")?;
        if degree.is_negative() {
            return Err(ExactFloatError::HostRefused(format!(
                "FLOAT.root: negative degree {degree} is outside the unsigned root domain"
            )));
        }
        if self.is_nan() || degree.is_zero() {
            return Ok(Self::nan(fmt));
        }
        let is_odd = degree.bit_and(&SmallInt::ONE) == SmallInt::ONE;
        if degree == &SmallInt::ONE {
            return Ok(self.clone());
        }
        match &self.kind {
            ExactFloatKind::NaN => Ok(Self::nan(fmt)),
            ExactFloatKind::Zero { .. } => Ok(self.clone()),
            ExactFloatKind::Infinity { negative } => {
                if *negative && !is_odd {
                    Ok(Self::nan(fmt))
                } else {
                    Ok(self.clone())
                }
            }
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                if *negative && !is_odd {
                    return Ok(Self::nan(fmt));
                }
                let neg = *negative;

                // Exact power-of-2 base check: (2^e)^(1/n) = 2^(e/n) when n | e.
                if significand.is_one() {
                    if *exponent == 0 {
                        return Ok(Self::one(fmt, neg));
                    }
                    if let Some(n_i64) = degree.to_i64()
                        && *exponent % n_i64 == 0
                    {
                        return Ok(Self::from_rational(
                            neg,
                            BigUint::one(),
                            BigUint::one(),
                            *exponent / n_i64,
                            fmt,
                        ));
                    }
                }

                let prec_u64 = u64::from(fmt.precision());
                // Direct exact integer nth_root whenever `n <= prec` (the only regime where a
                // non-power-of-2 datum can have an exact dyadic root or midpoint) and within bit budget.
                if let Some(n_u32) = degree.to_u32()
                    && n_u32 <= fmt.precision()
                    && u64::from(n_u32).saturating_mul(prec_u64 + 6) <= MAX_DIRECT_ROOT_BITS
                {
                    return Ok(exact_nth_root_direct(neg, significand, *exponent, n_u32, fmt));
                }

                // Fast asymptotic-to-1 check for huge degrees (e.g. n = 10^30):
                // |log2(x)| <= |top_x| + 1, so |ln(x)/n| < (|top_x| + 1) / n.
                // If (|top_x| + 1) * 2^(prec + 3) < n, then |x^(1/n) - 1| < 2^-(prec + 2),
                // strictly inside the rounding interval of 1.0!
                let top_x = exponent.saturating_add(i64::try_from(significand.bits()).unwrap_or(0) - 1);
                let bound_lhs = BigUint::from(top_x.unsigned_abs().saturating_add(1))
                    << (fmt.precision() + 3);
                let (_, n_mag) = degree.to_bigint().into_parts();
                if bound_lhs < n_mag {
                    return Ok(Self::one(fmt, neg));
                }

                // General high-degree case: for n > prec, x^(1/n) is provably never a dyadic
                // rational (the only power-of-2 case was already handled above), so Ziv's
                // strategy on exp(ln(|x|) / n) is guaranteed to converge to the unique nearest datum.
                Self::check_transcendental_box(fmt, "FLOAT.root")?;
                let abs_self = self.abs();
                let res = ziv_root_via_exp_ln(&abs_self, &n_mag, fmt)?;
                Ok(if neg { res.neg() } else { res })
            }
        }
    }

    /// Correctly rounded `FLOAT.exp(self)` via Ziv's strategy.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn exp(&self) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.exp")?;
        match &self.kind {
            ExactFloatKind::NaN => Ok(Self::nan(fmt)),
            ExactFloatKind::Infinity { negative: false } => Ok(Self::infinity(fmt, false)),
            ExactFloatKind::Infinity { negative: true } => Ok(Self::zero(fmt, false)),
            ExactFloatKind::Zero { .. } => Ok(Self::one(fmt, false)),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let top_x = i128::from(*exponent) + i128::from(significand.bits()) - 1;
                let emax = i128::from(fmt.max_exponent());
                let min_sub = i128::from(min_subnormal_exp(fmt));
                let prec = i128::from(fmt.precision());

                // Fast tiny |x| -> 1.0: |exp(x) - 1| < 2 * |x| < 2^-(prec + 2) < ulp_below(1)/2.
                if top_x < -(prec + 3) {
                    return Ok(Self::one(fmt, false));
                }

                // Fast overflow/underflow using ln(2) in (0.69, 0.70):
                // |x| >= 2^top_x. If 2^top_x > (emax + 2) * 0.70 (i.e. 100 * 2^top_x > 70 * (emax + 2))
                // then exp(|x|) > 2^(emax + 2).
                if top_x >= 0 {
                    let threshold = if *negative {
                        (-min_sub + 2).max(1)
                    } else {
                        emax + 2
                    };
                    if top_x > 30 || (100_i128 << top_x) > 70 * threshold {
                        return Ok(if *negative {
                            Self::zero(fmt, false)
                        } else {
                            Self::infinity(fmt, false)
                        });
                    }
                }

                ziv_eval(fmt, "FLOAT.exp", Some(false), |w| {
                    exp_dyadic_interval(*negative, significand, *exponent, w)
                })
            }
        }
    }

    /// Correctly rounded natural logarithm `FLOAT.log(self)` via Ziv's strategy.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn log(&self) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.log")?;
        match &self.kind {
            ExactFloatKind::NaN
            | ExactFloatKind::Infinity { negative: true }
            | ExactFloatKind::Finite { negative: true, .. } => Ok(Self::nan(fmt)),
            ExactFloatKind::Infinity { negative: false } => Ok(Self::infinity(fmt, false)),
            ExactFloatKind::Zero { .. } => Ok(Self::infinity(fmt, true)),
            ExactFloatKind::Finite {
                negative: false,
                significand,
                exponent,
            } => {
                if significand.is_one() && *exponent == 0 {
                    return Ok(Self::zero(fmt, false));
                }
                let result_neg = cmp_positive_dyadic(significand, *exponent, &BigUint::one(), 0)
                    == Ordering::Less;
                ziv_eval(fmt, "FLOAT.log", Some(result_neg), |w| {
                    ln_positive_dyadic_interval(significand, *exponent, w)
                })
            }
        }
    }

    /// Correctly rounded `FLOAT.sin(self)` via Payne-Hanek range reduction + Ziv's strategy.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn sin(&self) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.sin")?;
        match &self.kind {
            ExactFloatKind::NaN | ExactFloatKind::Infinity { .. } => Ok(Self::nan(fmt)),
            ExactFloatKind::Zero { .. } => Ok(self.clone()),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let top_x = i128::from(*exponent) + i128::from(significand.bits()) - 1;
                if top_x > i128::from(MAX_PAYNE_HANEK_EXP) {
                    return Err(ExactFloatError::HostRefused(format!(
                        "FLOAT.sin: exponent {top_x} exceeds Payne-Hanek limit {MAX_PAYNE_HANEK_EXP}"
                    )));
                }
                // For |x| < 2^-(prec/2 + 3), |x - sin(x)| < |x|^3 / 6 < |x| * 2^-(prec + 2),
                // so sin(x) rounds strictly to x.
                if top_x < -(i128::from(fmt.precision()) / 2 + 3) {
                    return Ok(self.clone());
                }
                ziv_eval(fmt, "FLOAT.sin", None, |w| {
                    let (s, _) = sin_cos_dyadic_interval(*negative, significand, *exponent, w);
                    (s, 0)
                })
            }
        }
    }

    /// Correctly rounded `FLOAT.cos(self)` via Payne-Hanek range reduction + Ziv's strategy.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn cos(&self) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.cos")?;
        match &self.kind {
            ExactFloatKind::NaN | ExactFloatKind::Infinity { .. } => Ok(Self::nan(fmt)),
            ExactFloatKind::Zero { .. } => Ok(Self::one(fmt, false)),
            ExactFloatKind::Finite {
                significand,
                exponent,
                ..
            } => {
                let top_x = i128::from(*exponent) + i128::from(significand.bits()) - 1;
                if top_x > i128::from(MAX_PAYNE_HANEK_EXP) {
                    return Err(ExactFloatError::HostRefused(format!(
                        "FLOAT.cos: exponent {top_x} exceeds Payne-Hanek limit {MAX_PAYNE_HANEK_EXP}"
                    )));
                }
                if top_x < -(i128::from(fmt.precision()) / 2 + 3) {
                    return Ok(Self::one(fmt, false));
                }
                ziv_eval(fmt, "FLOAT.cos", None, |w| {
                    let (_, c) = sin_cos_dyadic_interval(false, significand, *exponent, w);
                    (c, 0)
                })
            }
        }
    }

    /// Correctly rounded `FLOAT.tan(self)` via Payne-Hanek range reduction + Ziv's strategy.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn tan(&self) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.tan")?;
        match &self.kind {
            ExactFloatKind::NaN | ExactFloatKind::Infinity { .. } => Ok(Self::nan(fmt)),
            ExactFloatKind::Zero { .. } => Ok(self.clone()),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let top_x = i128::from(*exponent) + i128::from(significand.bits()) - 1;
                if top_x > i128::from(MAX_PAYNE_HANEK_EXP) {
                    return Err(ExactFloatError::HostRefused(format!(
                        "FLOAT.tan: exponent {top_x} exceeds Payne-Hanek limit {MAX_PAYNE_HANEK_EXP}"
                    )));
                }
                if top_x < -(i128::from(fmt.precision()) / 2 + 3) {
                    return Ok(self.clone());
                }
                ziv_eval_opt(fmt, "FLOAT.tan", None, |w| {
                    let (s, c) = sin_cos_dyadic_interval(*negative, significand, *exponent, w);
                    let t = s.div_interval(&c)?;
                    Some((t, 0))
                })
            }
        }
    }

    /// Correctly rounded `FLOAT.atan(self)` via half-angle reduction + Ziv's strategy.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn atan(&self) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.atan")?;
        match &self.kind {
            ExactFloatKind::NaN => Ok(Self::nan(fmt)),
            ExactFloatKind::Zero { .. } => Ok(self.clone()),
            ExactFloatKind::Infinity { negative } => {
                let neg = *negative;
                ziv_eval(fmt, "FLOAT.atan", Some(neg), |w| {
                    let mut ph = cached_pi(w + 8).shr_exact(1).rescale(w);
                    if neg {
                        ph = ph.neg();
                    }
                    (ph, 0)
                })
            }
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let neg = *negative;
                let top_x = i128::from(*exponent) + i128::from(significand.bits()) - 1;
                if top_x < -(i128::from(fmt.precision()) / 2 + 3) {
                    return Ok(self.clone());
                }
                ziv_eval(fmt, "FLOAT.atan", Some(neg), |w| {
                    let (mut iv, exp2) = atan_positive_dyadic_interval(significand, *exponent, w);
                    if neg {
                        iv = iv.neg();
                    }
                    (iv, exp2)
                })
            }
        }
    }

    /// Correctly rounded `FLOAT.asin(self)` via zero-cancellation `atan` + Ziv's strategy.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn asin(&self) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.asin")?;
        match &self.kind {
            ExactFloatKind::NaN | ExactFloatKind::Infinity { .. } => Ok(Self::nan(fmt)),
            ExactFloatKind::Zero { .. } => Ok(self.clone()),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let cmp1 = cmp_positive_dyadic(significand, *exponent, &BigUint::one(), 0);
                match cmp1 {
                    Ordering::Greater => return Ok(Self::nan(fmt)),
                    Ordering::Equal => {
                        let neg = *negative;
                        return ziv_eval(fmt, "FLOAT.asin", Some(neg), |w| {
                            let mut ph = cached_pi(w + 8).shr_exact(1).rescale(w);
                            if neg {
                                ph = ph.neg();
                            }
                            (ph, 0)
                        });
                    }
                    Ordering::Less => {}
                }
                let neg = *negative;
                let top_x = i128::from(*exponent) + i128::from(significand.bits()) - 1;
                if top_x < -(i128::from(fmt.precision()) / 2 + 3) {
                    return Ok(self.clone());
                }
                ziv_eval_opt(fmt, "FLOAT.asin", Some(neg), |w| {
                    // asin(|x|) = atan(|x| / sqrt((1 - |x|)*(1 + |x|)))
                    // Compute (1 - |x|) and (1 + |x|) exactly as dyadics to eliminate cancellation!
                    let (mut iv, exp2) = asin_positive_unit_interval(significand, *exponent, w)?;
                    if neg {
                        iv = iv.neg();
                    }
                    Some((iv, exp2))
                })
            }
        }
    }

    /// Correctly rounded `FLOAT.acos(self)` via `2 * atan(sqrt((1 - x)/(1 + x)))` + Ziv's strategy.
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn acos(&self) -> ExactResult<Self> {
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.acos")?;
        match &self.kind {
            ExactFloatKind::NaN | ExactFloatKind::Infinity { .. } => Ok(Self::nan(fmt)),
            ExactFloatKind::Zero { .. } => ziv_eval(fmt, "FLOAT.acos", Some(false), |w| {
                (cached_pi(w + 8).shr_exact(1).rescale(w), 0)
            }),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let cmp1 = cmp_positive_dyadic(significand, *exponent, &BigUint::one(), 0);
                match cmp1 {
                    Ordering::Greater => return Ok(Self::nan(fmt)),
                    Ordering::Equal => {
                        if !*negative {
                            return Ok(Self::zero(fmt, false));
                        }
                        return ziv_eval(fmt, "FLOAT.acos", Some(false), |w| {
                            (cached_pi(w + 8).rescale(w), 0)
                        });
                    }
                    Ordering::Less => {}
                }
                let neg = *negative;
                ziv_eval_opt(fmt, "FLOAT.acos", Some(false), |w| {
                    acos_unit_interval(neg, significand, *exponent, w)
                })
            }
        }
    }

    /// Correctly rounded `FLOAT.atan2(y, x)` (where `self` is `y` and `x_arg` is `x`).
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn atan2(&self, x_arg: &Self) -> ExactResult<Option<Self>> {
        if self.format != x_arg.format {
            return Ok(None);
        }
        let fmt = self.format;
        Self::check_transcendental_box(fmt, "FLOAT.atan2")?;
        if self.is_nan() || x_arg.is_nan() {
            return Ok(Some(Self::nan(fmt)));
        }
        let sy = self.is_sign_negative();
        let sx = x_arg.is_sign_negative();

        match (&self.kind, &x_arg.kind) {
            (ExactFloatKind::Infinity { .. }, ExactFloatKind::Infinity { .. }) => {
                ziv_eval(fmt, "FLOAT.atan2", Some(sy), |w| {
                    let p = cached_pi(w + 8);
                    let mut res = if sx {
                        p.mul_u64(3).shr_exact(2).rescale(w)
                    } else {
                        p.shr_exact(2).rescale(w)
                    };
                    if sy {
                        res = res.neg();
                    }
                    (res, 0)
                })
                .map(Some)
            }
            (ExactFloatKind::Zero { .. }, _) | (_, ExactFloatKind::Infinity { .. }) => {
                if sx {
                    ziv_eval(fmt, "FLOAT.atan2", Some(sy), |w| {
                        let mut p = cached_pi(w + 8).rescale(w);
                        if sy {
                            p = p.neg();
                        }
                        (p, 0)
                    })
                    .map(Some)
                } else {
                    Ok(Some(Self::zero(fmt, sy)))
                }
            }
            (_, ExactFloatKind::Zero { .. })
            | (ExactFloatKind::Infinity { .. }, ExactFloatKind::Finite { .. }) => {
                ziv_eval(fmt, "FLOAT.atan2", Some(sy), |w| {
                    let mut ph = cached_pi(w + 8).shr_exact(1).rescale(w);
                    if sy {
                        ph = ph.neg();
                    }
                    (ph, 0)
                })
                .map(Some)
            }
            (
                ExactFloatKind::Finite {
                    significand: my,
                    exponent: ey,
                    ..
                },
                ExactFloatKind::Finite {
                    significand: mx,
                    exponent: ex,
                    ..
                },
            ) => {
                // Fast underflow check when x > 0 and |y| / |x| < 2^(min_sub_exp - 2).
                let top_y = i128::from(*ey) + i128::from(my.bits()) - 1;
                let top_x = i128::from(*ex) + i128::from(mx.bits()) - 1;
                let min_sub = i128::from(min_subnormal_exp(fmt));
                if !sx && top_y - top_x < min_sub - 3 {
                    return Ok(Some(Self::zero(fmt, sy)));
                }
                let cmp_mag = cmp_positive_dyadic(my, *ey, mx, *ex);
                ziv_eval_opt(fmt, "FLOAT.atan2", Some(sy), |w| {
                    let (mut iv, exp2) =
                        atan2_finite_positive(my, *ey, mx, *ex, sx, cmp_mag, w)?;
                    if sy {
                        iv = iv.neg();
                    }
                    Some((iv, exp2))
                })
                .map(Some)
            }
            (ExactFloatKind::NaN, _) | (_, ExactFloatKind::NaN) => Ok(Some(Self::nan(fmt))),
        }
    }

    /// Correctly rounded `FLOAT.pow(self, exp_arg)` (`self ^ exp_arg`) across all IEEE 754 cases.
    #[expect(
        clippy::too_many_lines,
        reason = "complete IEEE 754 special-value, exact-power, and Ziv pow evaluation"
    )]
    /// # Errors
    ///
    /// Returns [`ExactFloatError::HostRefused`] if the format or refinement budget exceeds host limits.
    pub fn pow(&self, exp_arg: &Self) -> ExactResult<Option<Self>> {
        if self.format != exp_arg.format {
            return Ok(None);
        }
        let fmt = self.format;
        Self::check_exact_box(fmt, "FLOAT.pow")?;

        // IEEE 754 pow special cases:
        // pow(x, ±0) = 1 (even for NaN? Note: hooks_eval checks NaN semantics; let's handle NaN first).
        if self.is_nan() || exp_arg.is_nan() {
            return Ok(Some(Self::nan(fmt)));
        }
        if exp_arg.is_zero() {
            return Ok(Some(Self::one(fmt, false)));
        }
        // pow(+1, y) = +1 for all non-NaN y.
        if let ExactFloatKind::Finite {
            negative: false,
            significand,
            exponent,
        } = &self.kind
            && significand.is_one()
            && *exponent == 0
        {
            return Ok(Some(Self::one(fmt, false)));
        }
        // pow(x, +1) = x.
        if let ExactFloatKind::Finite {
            negative: false,
            significand,
            exponent,
        } = &exp_arg.kind
            && significand.is_one()
            && *exponent == 0
        {
            return Ok(Some(self.clone()));
        }

        let y_is_odd_int = matches!(
            &exp_arg.kind,
            ExactFloatKind::Finite { exponent: 0, .. }
        );
        let y_is_int = matches!(
            &exp_arg.kind,
            ExactFloatKind::Finite { exponent, .. } if *exponent >= 0
        );
        let y_neg = exp_arg.is_sign_negative();

        match (&self.kind, &exp_arg.kind) {
            (ExactFloatKind::Zero { negative: sx }, _) => {
                let res_neg = *sx && y_is_odd_int;
                if y_neg {
                    Ok(Some(Self::infinity(fmt, res_neg)))
                } else {
                    Ok(Some(Self::zero(fmt, res_neg)))
                }
            }
            (ExactFloatKind::Infinity { negative: sx }, _) => {
                let res_neg = *sx && y_is_odd_int;
                if y_neg {
                    Ok(Some(Self::zero(fmt, res_neg)))
                } else {
                    Ok(Some(Self::infinity(fmt, res_neg)))
                }
            }
            (
                ExactFloatKind::Finite {
                    significand: mx,
                    exponent: ex,
                    ..
                },
                ExactFloatKind::Infinity { negative: sy },
            ) => {
                let cmp1 = cmp_positive_dyadic(mx, *ex, &BigUint::one(), 0);
                Ok(Some(match cmp1 {
                    Ordering::Equal => Self::one(fmt, false),
                    Ordering::Greater => {
                        if *sy {
                            Self::zero(fmt, false)
                        } else {
                            Self::infinity(fmt, false)
                        }
                    }
                    Ordering::Less => {
                        if *sy {
                            Self::infinity(fmt, false)
                        } else {
                            Self::zero(fmt, false)
                        }
                    }
                }))
            }
            (
                ExactFloatKind::Finite {
                    negative: sx,
                    significand: mx,
                    exponent: ex,
                },
                ExactFloatKind::Finite {
                    negative: sy,
                    significand: my,
                    exponent: ey,
                },
            ) => {
                if *sx && !y_is_int {
                    return Ok(Some(Self::nan(fmt)));
                }
                let res_neg = *sx && y_is_odd_int;

                // |x| == 1 (so x == -1 since x == +1 already handled):
                if mx.is_one() && *ex == 0 {
                    return Ok(Some(Self::one(fmt, res_neg)));
                }

                // Exact power-of-2 base: x = 2^ex => |x|^y = 2^(ex * y).
                if mx.is_one() {
                    let prod_num = BigInt::from(*ex) * BigInt::from_biguint(
                        if *sy { Sign::Minus } else { Sign::Plus },
                        my.clone(),
                    );
                    if *ey >= 0 {
                        // ex * y is an exact integer (possibly huge).
                        let emax = i128::from(fmt.max_exponent());
                        let min_sub = i128::from(min_subnormal_exp(fmt));
                        let total_bits = i128::from(prod_num.bits()) + i128::from(*ey);
                        if total_bits > 60 {
                            return Ok(Some(if prod_num.is_negative() {
                                Self::zero(fmt, res_neg)
                            } else {
                                Self::infinity(fmt, res_neg)
                            }));
                        }
                        let shifted = &prod_num << ey.cast_unsigned();
                        if let Some(k) = shifted.to_i64() {
                            return Ok(Some(Self::from_rational(
                                res_neg,
                                BigUint::one(),
                                BigUint::one(),
                                k,
                                fmt,
                            )));
                        }
                        let _ = (emax, min_sub);
                        return Ok(Some(if prod_num.is_negative() {
                            Self::zero(fmt, res_neg)
                        } else {
                            Self::infinity(fmt, res_neg)
                        }));
                    }
                    // ey < 0: check if 2^(-ey) divides ex!
                    let k_shift = (-*ey).cast_unsigned();
                    if k_shift < 64 && u64::from(ex.unsigned_abs().trailing_zeros()) >= k_shift {
                        let exact_int = prod_num >> k_shift;
                        if let Some(k) = exact_int.to_i64() {
                            return Ok(Some(Self::from_rational(
                                res_neg,
                                BigUint::one(),
                                BigUint::one(),
                                k,
                                fmt,
                            )));
                        }
                        return Ok(Some(if exact_int.is_negative() {
                            Self::zero(fmt, res_neg)
                        } else {
                            Self::infinity(fmt, res_neg)
                        }));
                    }
                }

                // Exact dyadic reduction: when ey < 0 and |x| is an exact 2^(-ey)-th power,
                // reduce to an exact integer power (resolves EVERY possible exact midpoint!).
                let mut base_m = mx.clone();
                let mut base_e = *ex;
                let mut int_exp_opt: Option<BigUint> = None;
                if *ey >= 0 {
                    if i128::from(my.bits()) + i128::from(*ey) <= 64 {
                        int_exp_opt = Some(my << ey.cast_unsigned());
                    }
                } else {
                    let k = (-*ey).cast_unsigned();
                    if k <= 16 && (1_u64 << k) <= u64::from(fmt.precision()) {
                        let mask = (1_u64 << k) - 1;
                        if (base_e.unsigned_abs() & mask) == 0 {
                            let mut cur = base_m.clone();
                            let mut exact_root = true;
                            for _ in 0..k {
                                let s = cur.sqrt();
                                if &s * &s != cur {
                                    exact_root = false;
                                    break;
                                }
                                cur = s;
                            }
                            if exact_root {
                                base_m = cur;
                                base_e /= 1_i64 << k;
                                int_exp_opt = Some(my.clone());
                            }
                        }
                    }
                }

                // Direct exact integer power when result bit size is bounded.
                if let Some(n_exp) = int_exp_opt
                    && let Some(n_u32) = n_exp.to_u32()
                    && u64::from(n_u32).saturating_mul(base_m.bits().max(1)) <= MAX_DIRECT_POW_BITS
                {
                    let pow_m = base_m.pow(n_u32);
                    let pow_e_i128 = i128::from(base_e) * i128::from(n_u32);
                    if !*sy {
                        if let Ok(pow_e) = i64::try_from(pow_e_i128) {
                            return Ok(Some(Self::from_rational(
                                res_neg,
                                pow_m,
                                BigUint::one(),
                                pow_e,
                                fmt,
                            )));
                        }
                    } else if let Ok(pow_e) = i64::try_from(-pow_e_i128) {
                        return Ok(Some(Self::from_rational(
                            res_neg,
                            BigUint::one(),
                            pow_m,
                            pow_e,
                            fmt,
                        )));
                    }
                }

                // Fast overflow / underflow / near-1 short-circuits before entering Ziv.
                let emax = i128::from(fmt.max_exponent());
                let min_sub = i128::from(min_subnormal_exp(fmt));
                let prec = i128::from(fmt.precision());

                // Rough bounds on |log2(|x|)|:
                let x_gt_1 = cmp_positive_dyadic(mx, *ex, &BigUint::one(), 0) == Ordering::Greater;
                let top_x = i128::from(*ex) + i128::from(mx.bits()) - 1;
                let top_y = i128::from(*ey) + i128::from(my.bits()) - 1;

                // Upper bound on |log2(|x|)|: <= max(|top_x| + 1, 1), tighter if |x - 1| is tiny.
                let (log2_lo_exp, log2_hi_exp) = rough_abs_log2_exponents(mx, *ex, top_x);
                // |y * log2(|x|)| >= 2^(top_y + log2_lo_exp) and < 2^(top_y + 1 + log2_hi_exp).
                let prod_is_neg = x_gt_1 == *sy;
                let lo_mag_exp = top_y + log2_lo_exp;
                let hi_mag_exp = top_y + 1 + log2_hi_exp;

                // If |y * log2(|x|)| < 2^-(prec + 3), then |x^y - 1| < 2^-(prec + 2), rounds to ±1.0.
                if hi_mag_exp < -(prec + 3) {
                    return Ok(Some(Self::one(fmt, res_neg)));
                }
                // Overflow / underflow check:
                if lo_mag_exp > 30
                    || (lo_mag_exp >= 0
                        && (1_i128 << lo_mag_exp)
                            > if prod_is_neg { -min_sub + 4 } else { emax + 4 })
                {
                    return Ok(Some(if prod_is_neg {
                        Self::zero(fmt, res_neg)
                    } else {
                        Self::infinity(fmt, res_neg)
                    }));
                }

                // General case via Ziv's strategy on exp(y * ln(|x|)).
                // Note: `pow_positive_dyadic_interval` computes the positive magnitude `|x|^y`,
                // so the sign hint passed to `ziv_eval` MUST be `Some(false)` before applying
                // `res_neg` once at the end.
                Self::check_transcendental_box(fmt, "FLOAT.pow")?;
                let res = ziv_eval(fmt, "FLOAT.pow", Some(false), |w| {
                    pow_positive_dyadic_interval(mx, *ex, *sy, my, *ey, w)
                })?;
                Ok(Some(if res_neg { res.neg() } else { res }))
            }
            _ => Ok(Some(Self::nan(fmt))),
        }
    }

    /// Formats this [`ExactFloat`] in exact KORE float literal syntax that round-trips cleanly back
    /// to the identical IEEE datum in `self.format`.
    #[must_use]
    pub fn to_kore_string(&self) -> String {
        let suffix = self.format.format_suffix();
        match &self.kind {
            ExactFloatKind::NaN => format!("NaN{suffix}"),
            ExactFloatKind::Infinity { negative: true } => format!("-Infinity{suffix}"),
            ExactFloatKind::Infinity { negative: false } => format!("Infinity{suffix}"),
            ExactFloatKind::Zero { negative: true } => format!("-0.0{suffix}"),
            ExactFloatKind::Zero { negative: false } => format!("0.0{suffix}"),
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let sign = if *negative { "-" } else { "" };
                let e = *exponent;
                if e >= 0 {
                    let pos_e = e.cast_unsigned();
                    if pos_e <= MAX_EXACT_DECIMAL_EXP {
                        let int_val = significand << pos_e;
                        return format!("{sign}{int_val}.0{suffix}");
                    }
                    format_scientific_dyadic(sign, significand, e, self.format.precision(), &suffix)
                } else {
                    let neg_e = (-e).cast_unsigned();
                    if neg_e <= MAX_EXACT_DECIMAL_EXP
                        && let Ok(neg_e_u32) = u32::try_from(neg_e)
                    {
                        let five_pow = BigUint::from(5_u32).pow(neg_e_u32);
                        let scaled = significand * five_pow;
                        let digits = scaled.to_str_radix(10);
                        let scale_len = usize::try_from(neg_e).unwrap_or(usize::MAX);
                        if digits.len() <= scale_len {
                            let leading_zeros = "0".repeat(scale_len - digits.len());
                            let frac_full = format!("{leading_zeros}{digits}");
                            let trimmed = frac_full.trim_end_matches('0');
                            let frac = if trimmed.is_empty() { "0" } else { trimmed };
                            return format!("{sign}0.{frac}{suffix}");
                        }
                        let split = digits.len() - scale_len;
                        let int_part = &digits[..split];
                        let frac_trimmed = digits[split..].trim_end_matches('0');
                        let frac = if frac_trimmed.is_empty() {
                            "0"
                        } else {
                            frac_trimmed
                        };
                        return format!("{sign}{int_part}.{frac}{suffix}");
                    }
                    format_scientific_dyadic(sign, significand, e, self.format.precision(), &suffix)
                }
            }
        }
    }

    /// Formats this [`ExactFloat`] using exact arbitrary-precision MPFR `STRING.floatFormat`
    /// conversion specifiers (`%Ra`/`%RA`, `%Re`/`%RE`, `%Rf`/`%RF`, `%Rg`/`%RG`, with optional
    /// `.prec`) without any `f64` intermediate truncation.
    #[must_use]
    pub fn format_mpfr(&self, spec: &str) -> Option<String> {
        let rest = spec.strip_prefix('%')?;
        let (prec_opt, tail) = if let Some(after_dot) = rest.strip_prefix('.') {
            let r_pos = after_dot.find('R')?;
            let p_str = &after_dot[..r_pos];
            let p_val = if p_str.is_empty() {
                0_usize
            } else {
                p_str.parse::<usize>().ok()?
            };
            if p_val > MAX_MPFR_FORMAT_PRECISION {
                return None;
            }
            (Some(p_val), &after_dot[r_pos..])
        } else {
            (None, rest)
        };
        let conv = tail.strip_prefix('R')?;
        if conv.len() != 1 {
            return None;
        }
        let ch = conv.as_bytes()[0];
        if ch == b'b' || ch == b'B' {
            return None;
        }
        let upper = ch.is_ascii_uppercase();
        match &self.kind {
            ExactFloatKind::NaN => Some(if upper { "NAN" } else { "nan" }.to_owned()),
            ExactFloatKind::Infinity { negative } => Some(
                match (*negative, upper) {
                    (true, true) => "-INF",
                    (true, false) => "-inf",
                    (false, true) => "INF",
                    (false, false) => "inf",
                }
                .to_owned(),
            ),
            ExactFloatKind::Zero { negative } => {
                let sign = if *negative { "-" } else { "" };
                let default_digits = default_mpfr_frac_digits(self.format);
                let digits = prec_opt.unwrap_or(default_digits);
                match ch {
                    b'a' | b'A' => Some(
                        match (*negative, upper) {
                            (true, true) => "-0X0P+0",
                            (true, false) => "-0x0p+0",
                            (false, true) => "0X0P+0",
                            (false, false) => "0x0p+0",
                        }
                        .to_owned(),
                    ),
                    b'e' | b'E' => {
                        let e_ch = if upper { 'E' } else { 'e' };
                        if digits == 0 {
                            Some(format!("{sign}0{e_ch}+00"))
                        } else {
                            Some(format!("{sign}0.{}{e_ch}+00", "0".repeat(digits)))
                        }
                    }
                    b'f' | b'F' => {
                        if digits == 0 {
                            Some(format!("{sign}0"))
                        } else {
                            Some(format!("{sign}0.{}", "0".repeat(digits)))
                        }
                    }
                    b'g' | b'G' => Some(format!("{sign}0")),
                    _ => None,
                }
            }
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let sign = if *negative { "-" } else { "" };
                let default_digits = default_mpfr_frac_digits(self.format);
                match ch {
                    b'a' | b'A' => Some(format_hex_dyadic(sign, significand, *exponent, upper)),
                    b'e' | b'E' => {
                        let digits = prec_opt.unwrap_or(default_digits);
                        format_mpfr_scientific(sign, significand, *exponent, digits, upper)
                    }
                    b'f' | b'F' => {
                        let digits = prec_opt.unwrap_or(default_digits);
                        format_mpfr_fixed(sign, significand, *exponent, digits)
                    }
                    b'g' | b'G' => {
                        let sig = prec_opt.map_or(default_digits + 1, |p| p.max(1));
                        format_mpfr_general(sign, significand, *exponent, sig, upper)
                    }
                    _ => None,
                }
            }
        }
    }

    /// Reconstructs an [`ExactFloat`] in `FloatFormat::F32` from raw IEEE 754 binary32 bits,
    /// canonicalizing any NaN bit pattern.
    #[must_use]
    pub fn from_f32_bits(bits: u32) -> Self {
        let negative = (bits >> 31) != 0;
        let raw_exp = (bits >> 23) & 0xFF;
        let frac = bits & 0x007F_FFFF;
        if raw_exp == 0xFF {
            if frac != 0 {
                return Self::nan(FloatFormat::F32);
            }
            return Self::infinity(FloatFormat::F32, negative);
        }
        if raw_exp == 0 {
            if frac == 0 {
                return Self::zero(FloatFormat::F32, negative);
            }
            return Self::make_finite(FloatFormat::F32, negative, BigUint::from(frac), -149);
        }
        let sig = frac | (1_u32 << 23);
        let exp = i64::from(raw_exp) - 127 - 23;
        Self::make_finite(FloatFormat::F32, negative, BigUint::from(sig), exp)
    }

    /// Encodes an [`ExactFloat`] in `FloatFormat::F32` into canonical IEEE 754 binary32 bits
    /// (with canonical quiet NaN `0x7fc0_0000`).
    #[must_use]
    pub fn to_f32_bits(&self) -> u32 {
        const CANON_NAN_32: u32 = 0x7fc0_0000;
        let rounded = if self.format == FloatFormat::F32 {
            self.clone()
        } else {
            self.round_to(FloatFormat::F32)
                .unwrap_or_else(|_| Self::nan(FloatFormat::F32))
        };
        match rounded.kind {
            ExactFloatKind::NaN => CANON_NAN_32,
            ExactFloatKind::Infinity { negative } => {
                (u32::from(negative) << 31) | (0xFF_u32 << 23)
            }
            ExactFloatKind::Zero { negative } => u32::from(negative) << 31,
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let sign_bit = u32::from(negative) << 31;
                let sig_u32 = significand.to_u32().unwrap_or(0);
                let top = exponent + i64::try_from(significand.bits()).unwrap_or(0) - 1;
                if top < -126 {
                    let shift = exponent - (-149);
                    let frac = if shift >= 0 {
                        sig_u32 << u32::try_from(shift).unwrap_or(0)
                    } else {
                        sig_u32 >> u32::try_from(-shift).unwrap_or(0)
                    };
                    sign_bit | (frac & 0x007F_FFFF)
                } else {
                    let raw_exp = u32::try_from(top + 127).unwrap_or(0xFF);
                    let shift = 23 - (i64::try_from(significand.bits()).unwrap_or(0) - 1);
                    let norm_sig = sig_u32 << u32::try_from(shift.max(0)).unwrap_or(0);
                    sign_bit | ((raw_exp & 0xFF) << 23) | (norm_sig & 0x007F_FFFF)
                }
            }
        }
    }

    /// Reconstructs an [`ExactFloat`] in `FloatFormat::F64` from raw IEEE 754 binary64 bits,
    /// canonicalizing any NaN bit pattern.
    #[must_use]
    pub fn from_f64_bits(bits: u64) -> Self {
        let negative = (bits >> 63) != 0;
        let raw_exp = (bits >> 52) & 0x7FF;
        let frac = bits & 0x000F_FFFF_FFFF_FFFF;
        if raw_exp == 0x7FF {
            if frac != 0 {
                return Self::nan(FloatFormat::F64);
            }
            return Self::infinity(FloatFormat::F64, negative);
        }
        if raw_exp == 0 {
            if frac == 0 {
                return Self::zero(FloatFormat::F64, negative);
            }
            return Self::make_finite(FloatFormat::F64, negative, BigUint::from(frac), -1074);
        }
        let sig = frac | (1_u64 << 52);
        let exp = i64::try_from(raw_exp).unwrap_or(0) - 1023 - 52;
        Self::make_finite(FloatFormat::F64, negative, BigUint::from(sig), exp)
    }

    /// Encodes an [`ExactFloat`] in `FloatFormat::F64` into canonical IEEE 754 binary64 bits
    /// (with canonical quiet NaN `0x7ff8_0000_0000_0000`).
    #[must_use]
    pub fn to_f64_bits(&self) -> u64 {
        const CANON_NAN_64: u64 = 0x7ff8_0000_0000_0000;
        let rounded = if self.format == FloatFormat::F64 {
            self.clone()
        } else {
            self.round_to(FloatFormat::F64)
                .unwrap_or_else(|_| Self::nan(FloatFormat::F64))
        };
        match rounded.kind {
            ExactFloatKind::NaN => CANON_NAN_64,
            ExactFloatKind::Infinity { negative } => {
                (u64::from(negative) << 63) | (0x7FF_u64 << 52)
            }
            ExactFloatKind::Zero { negative } => u64::from(negative) << 63,
            ExactFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let sign_bit = u64::from(negative) << 63;
                let sig_u64 = significand.to_u64().unwrap_or(0);
                let top = exponent + i64::try_from(significand.bits()).unwrap_or(0) - 1;
                if top < -1022 {
                    let shift = exponent - (-1074);
                    let frac = if shift >= 0 {
                        sig_u64 << u32::try_from(shift).unwrap_or(0)
                    } else {
                        sig_u64 >> u32::try_from(-shift).unwrap_or(0)
                    };
                    sign_bit | (frac & 0x000F_FFFF_FFFF_FFFF)
                } else {
                    let raw_exp = u64::try_from(top + 1023).unwrap_or(0x7FF);
                    let shift = 52 - (i64::try_from(significand.bits()).unwrap_or(0) - 1);
                    let norm_sig = sig_u64 << u32::try_from(shift.max(0)).unwrap_or(0);
                    sign_bit | ((raw_exp & 0x7FF) << 52) | (norm_sig & 0x000F_FFFF_FFFF_FFFF)
                }
            }
        }
    }

    /// Parses a decimal literal string directly into canonical IEEE 754 binary32 bits (single
    /// rounding, round-to-nearest ties-to-even).
    #[must_use]
    pub fn parse_decimal_to_f32_bits(body: &str) -> Option<u32> {
        let datum = Self::parse_decimal_body(body, FloatFormat::F32)?;
        Some(datum.to_f32_bits())
    }

    /// Parses a decimal literal string directly into canonical IEEE 754 binary64 bits (single
    /// rounding, round-to-nearest ties-to-even).
    #[must_use]
    pub fn parse_decimal_to_f64_bits(body: &str) -> Option<u64> {
        let datum = Self::parse_decimal_body(body, FloatFormat::F64)?;
        Some(datum.to_f64_bits())
    }
}

fn default_mpfr_frac_digits(format: FloatFormat) -> usize {
    if format.is_binary32() {
        8
    } else if format.is_binary64() {
        16
    } else {
        // ceil(p * log10(2)) + 1 significant digits => frac digits = ceil(p * 0.30103) + 1.
        usize::try_from((u64::from(format.precision()) * 30_103).div_ceil(100_000) + 1)
            .unwrap_or(16)
    }
}

fn format_hex_dyadic(sign: &str, m: &BigUint, e: i64, upper: bool) -> String {
    let bits = m.bits();
    let top_exp = e + i64::try_from(bits).unwrap_or(0) - 1;
    let prefix = if upper { "0X" } else { "0x" };
    let p_ch = if upper { 'P' } else { 'p' };
    let exp_sign = if top_exp >= 0 { "+" } else { "" };
    if bits <= 1 {
        return format!("{sign}{prefix}1{p_ch}{exp_sign}{top_exp}");
    }
    let frac_bits = bits - 1;
    let pad = (4 - (frac_bits % 4)) % 4;
    let mask = (BigUint::one() << frac_bits) - 1_u32;
    let frac_val = (m & mask) << pad;
    let hex_len = usize::try_from((frac_bits + pad) / 4).unwrap_or(0);
    let raw_hex = if upper {
        format!("{frac_val:0hex_len$X}")
    } else {
        format!("{frac_val:0hex_len$x}")
    };
    let trimmed = raw_hex.trim_end_matches('0');
    if trimmed.is_empty() {
        format!("{sign}{prefix}1{p_ch}{exp_sign}{top_exp}")
    } else {
        format!("{sign}{prefix}1.{trimmed}{p_ch}{exp_sign}{top_exp}")
    }
}

/// Rounds positive dyadic `m * 2^e` to an integer scaled by `10^scale` (i.e. `round_even(m * 2^e * 10^scale)`).
fn round_dyadic_scaled_dec(m: &BigUint, e: i64, scale: i64) -> Option<BigUint> {
    if scale.unsigned_abs() > 80_000 || e.unsigned_abs() > 120_000 {
        return None;
    }
    let (mut num, mut den) = if e >= 0 {
        (m << e.cast_unsigned(), BigUint::one())
    } else {
        (m.clone(), BigUint::one() << (-e).cast_unsigned())
    };
    if scale >= 0 {
        let p10 = BigUint::from(10_u32).pow(u32::try_from(scale).ok()?);
        num *= p10;
    } else {
        let p10 = BigUint::from(10_u32).pow(u32::try_from((-scale).cast_unsigned()).ok()?);
        den *= p10;
    }
    let mut q = &num / &den;
    let rem = num - &q * &den;
    match (rem << 1_u32).cmp(&den) {
        Ordering::Greater => q += 1_u32,
        Ordering::Equal if q.bit(0) => q += 1_u32,
        Ordering::Less | Ordering::Equal => {}
    }
    Some(q)
}

/// Computes exact `(digits_str, dec_exp)` for `sig_digits` significant decimal digits of `m * 2^e`.
fn round_dyadic_sig_digits(m: &BigUint, e: i64, sig_digits: usize) -> Option<(String, i64)> {
    let sig_i64 = i64::try_from(sig_digits).ok()?;
    let top_bin = e.saturating_add(m.bits().cast_signed()).saturating_sub(1);
    let mut dec_exp = i64::try_from((i128::from(top_bin) * 30_103).div_euclid(100_000)).ok()?;
    loop {
        let scale = sig_i64 - 1 - dec_exp;
        let q = round_dyadic_scaled_dec(m, e, scale)?;
        let s = q.to_str_radix(10);
        if s.len() > sig_digits {
            dec_exp += 1;
        } else if s.len() < sig_digits && !q.is_zero() {
            dec_exp -= 1;
        } else {
            return Some((s, dec_exp));
        }
    }
}

fn format_mpfr_scientific(
    sign: &str,
    m: &BigUint,
    e: i64,
    frac_digits: usize,
    upper: bool,
) -> Option<String> {
    let (s, dec_exp) = round_dyadic_sig_digits(m, e, frac_digits + 1)?;
    let e_ch = if upper { 'E' } else { 'e' };
    let exp_str = if dec_exp >= 0 {
        format!("+{dec_exp:02}")
    } else {
        format!("-{:02}", dec_exp.unsigned_abs())
    };
    if frac_digits == 0 {
        Some(format!("{sign}{}{e_ch}{exp_str}", &s[..1]))
    } else {
        Some(format!("{sign}{}.{}{e_ch}{exp_str}", &s[..1], &s[1..]))
    }
}

fn format_mpfr_fixed(sign: &str, m: &BigUint, e: i64, frac_digits: usize) -> Option<String> {
    let scale = i64::try_from(frac_digits).ok()?;
    let q = round_dyadic_scaled_dec(m, e, scale)?;
    let s = q.to_str_radix(10);
    if frac_digits == 0 {
        return Some(format!("{sign}{s}"));
    }
    if s.len() <= frac_digits {
        let zeros = "0".repeat(frac_digits - s.len());
        Some(format!("{sign}0.{zeros}{s}"))
    } else {
        let split = s.len() - frac_digits;
        Some(format!("{sign}{}.{}", &s[..split], &s[split..]))
    }
}

fn format_mpfr_general(
    sign: &str,
    m: &BigUint,
    e: i64,
    sig_digits: usize,
    upper: bool,
) -> Option<String> {
    let (s, dec_exp) = round_dyadic_sig_digits(m, e, sig_digits)?;
    let sig_i64 = i64::try_from(sig_digits).ok()?;
    if dec_exp < -4 || dec_exp >= sig_i64 {
        let e_ch = if upper { 'E' } else { 'e' };
        let exp_str = if dec_exp >= 0 {
            format!("+{dec_exp:02}")
        } else {
            format!("-{:02}", dec_exp.unsigned_abs())
        };
        let frac = s[1..].trim_end_matches('0');
        if frac.is_empty() {
            Some(format!("{sign}{}{e_ch}{exp_str}", &s[..1]))
        } else {
            Some(format!("{sign}{}.{frac}{e_ch}{exp_str}", &s[..1]))
        }
    } else if dec_exp < 0 {
        let zeros = "0".repeat(usize::try_from(-dec_exp - 1).ok()?);
        let frac = format!("{zeros}{s}");
        let trimmed = frac.trim_end_matches('0');
        if trimmed.is_empty() {
            Some(format!("{sign}0"))
        } else {
            Some(format!("{sign}0.{trimmed}"))
        }
    } else {
        let int_len = usize::try_from(dec_exp + 1).ok()?;
        if int_len >= s.len() {
            let zeros = "0".repeat(int_len - s.len());
            Some(format!("{sign}{s}{zeros}"))
        } else {
            let frac = s[int_len..].trim_end_matches('0');
            if frac.is_empty() {
                Some(format!("{sign}{}", &s[..int_len]))
            } else {
                Some(format!("{sign}{}.{frac}", &s[..int_len]))
            }
        }
    }
}

/// Minimum subnormal binary exponent `emin - prec + 1`.
#[must_use]
const fn min_subnormal_exp(format: FloatFormat) -> i64 {
    format.min_exponent() - (format.precision() as i64) + 1
}

/// Largest explicit `%.<prec>R?` precision accepted by [`ExactFloat::format_mpfr`]; larger
/// requests are refused instead of allocating unbounded digit strings.
pub const MAX_MPFR_FORMAT_PRECISION: usize = 1 << 16;

/// Exact `floor(log2(num / den)) + pow2` for `num > 0`, `den > 0`, in `O(bit_len)`.
fn floor_log2_rational(num: &BigUint, den: &BigUint, pow2: i64) -> i128 {
    let diff = i128::from(num.bits()) - i128::from(den.bits());
    let log2_q = if diff >= 0 {
        if *num < (den << u64_from_nonneg_i128(diff)) { diff - 1 } else { diff }
    } else if (num << u64_from_nonneg_i128(-diff)) < *den {
        diff - 1
    } else {
        diff
    };
    log2_q + i128::from(pow2)
}

#[inline]
fn u64_from_nonneg_i128(val: i128) -> u64 {
    debug_assert!(val >= 0);
    u64::try_from(val).unwrap_or(u64::MAX)
}

fn cmp_positive_dyadic(sa: &BigUint, ea: i64, sb: &BigUint, eb: i64) -> Ordering {
    let top_a = i128::from(ea) + i128::from(sa.bits());
    let top_b = i128::from(eb) + i128::from(sb.bits());
    if top_a != top_b {
        return top_a.cmp(&top_b);
    }
    if ea >= eb {
        let shifted_a = sa << (ea - eb).cast_unsigned();
        shifted_a.cmp(sb)
    } else {
        let shifted_b = sb << (eb - ea).cast_unsigned();
        sa.cmp(&shifted_b)
    }
}

/// Returns `(lo_exp, hi_exp)` such that `2^lo_exp <= |log2(m * 2^e)| < 2^hi_exp` for positive
/// `m * 2^e != 1`.
fn rough_abs_log2_exponents(m: &BigUint, e: i64, top_x: i128) -> (i128, i128) {
    if top_x >= 1 {
        // x >= 2^top_x >= 2 => top_x <= log2(x) < top_x + 1.
        let lo = 127 - i128::from(top_x.leading_zeros());
        let hi = 128 - i128::from((top_x + 1).leading_zeros());
        return (lo, hi);
    }
    if top_x <= -2 {
        // x < 2^(top_x + 1) <= 1/2 => -top_x - 1 < -log2(x) <= -top_x.
        let mag_lo = (-top_x - 1).max(1);
        let mag_hi = -top_x;
        let lo = 127 - i128::from(mag_lo.leading_zeros());
        let hi = 128 - i128::from(mag_hi.leading_zeros());
        return (lo, hi);
    }
    // 0.5 <= x < 2: compute exact |x - 1| = m_d * 2^e_d.
    let (m_d, e_d) = abs_diff_from_one(m, e);
    let top_d = i128::from(e_d) + i128::from(m_d.bits()) - 1;
    // For x in [0.5, 2), 0.72 * |x - 1| <= |log2(x)| <= 2.89 * |x - 1|.
    (top_d - 1, top_d + 3)
}

/// Computes exact `|m * 2^e - 1|` as `(m_d, e_d)` where `m * 2^e != 1` is in `[0.5, 2)`.
fn abs_diff_from_one(m: &BigUint, e: i64) -> (BigUint, i64) {
    if e >= 0 {
        let val = m << e.cast_unsigned();
        let one = BigUint::one();
        let diff = if val >= one { val - one } else { one - val };
        (diff, 0)
    } else {
        let shift = (-e).cast_unsigned();
        let one_shifted = BigUint::one() << shift;
        let diff = if *m >= one_shifted {
            m - &one_shifted
        } else {
            &one_shifted - m
        };
        (diff, e)
    }
}

/// Exact integer `n`-th root with single rounding via `BigUint::nth_root` + exact sticky bit.
fn exact_nth_root_direct(
    negative: bool,
    m: &BigUint,
    e: i64,
    n: u32,
    format: FloatFormat,
) -> ExactFloat {
    let n_i64 = i64::from(n);
    let top_x = e + i64::try_from(m.bits()).unwrap_or(0) - 1;
    let floor_log2_root = top_x.div_euclid(n_i64);
    let min_sub = min_subnormal_exp(format);

    // Choose target exponent strictly below both the normal LSB and min_subnormal_exp so the
    // sticky bit is strictly below the half-ulp boundary.
    let mut target_exp2 = (floor_log2_root - i64::from(format.precision()) - 2).min(min_sub - 2);
    let mut shift = i128::from(e) - i128::from(n_i64) * i128::from(target_exp2);
    if shift < 0 {
        let step = (-shift + i128::from(n_i64) - 1) / i128::from(n_i64);
        target_exp2 -= i64::try_from(step).unwrap_or(0);
        shift = i128::from(e) - i128::from(n_i64) * i128::from(target_exp2);
    }

    let scaled = m << u64_from_nonneg_i128(shift);
    let root = scaled.nth_root(n);
    let exact_pow = root.pow(n);
    let sticky = exact_pow < scaled;
    ExactFloat::from_int_with_sticky(negative, root, target_exp2, sticky, format)
}

fn format_scientific_dyadic(
    sign: &str,
    m: &BigUint,
    e: i64,
    precision: u32,
    suffix: &str,
) -> String {
    let sig_digits = ((u64::from(precision) * 30_103) / 100_000) + 6;
    let sig_digits_i64 = sig_digits.cast_signed();
    let top_bin = e.saturating_add(m.bits().cast_signed()).saturating_sub(1);
    let approx_dec_exp = (i128::from(top_bin) * 30_103).div_euclid(100_000);
    let dec_exp = i64::try_from(approx_dec_exp).unwrap_or(0);
    let target_scale = sig_digits_i64.saturating_sub(1).saturating_sub(dec_exp);

    let (num, den) = if target_scale >= 0 {
        let Ok(ts_u32) = u32::try_from(target_scale) else {
            return format!("{sign}0.0{suffix}");
        };
        let p10 = BigUint::from(10_u32).pow(ts_u32);
        if e >= 0 {
            ((m << e.cast_unsigned()) * p10, BigUint::one())
        } else {
            (m * p10, BigUint::one() << (-e).cast_unsigned())
        }
    } else {
        let Ok(ts_u32) = u32::try_from((-target_scale).cast_unsigned()) else {
            return format!("{sign}0.0{suffix}");
        };
        let p10 = BigUint::from(10_u32).pow(ts_u32);
        if e >= 0 {
            (m << e.cast_unsigned(), p10)
        } else {
            (m.clone(), p10 << (-e).cast_unsigned())
        }
    };

    let mut q = &num / &den;
    let rem = num - &q * &den;
    let twice = rem << 1_u32;
    if twice > den || (twice == den && q.bit(0)) {
        q += 1_u32;
    }
    let digits = q.to_str_radix(10);
    let final_exp = (i64::try_from(digits.len()).unwrap_or(0) - 1).saturating_sub(target_scale);
    let trimmed = digits.trim_end_matches('0');
    let first = &trimmed[..1];
    let rest = if trimmed.len() > 1 {
        &trimmed[1..]
    } else {
        "0"
    };
    format!("{sign}{first}.{rest}e{final_exp}{suffix}")
}

// ============================================================================
// Rigorous Fixed-Point Interval Arithmetic & Ziv's Refinement Engine
// ============================================================================

/// Closed real interval `[lo / 2^scale, hi / 2^scale]` with `lo <= hi`.
#[derive(Clone, Debug)]
struct FixInterval {
    lo: BigInt,
    hi: BigInt,
    scale: u32,
}

#[inline]
fn floor_div_pow2(x: &BigInt, shift: u32) -> BigInt {
    if shift == 0 {
        return x.clone();
    }
    x >> shift
}

#[inline]
fn ceil_div_pow2(x: &BigInt, shift: u32) -> BigInt {
    if shift == 0 {
        return x.clone();
    }
    -((-x) >> shift)
}

fn floor_div_pos(a: &BigInt, b: &BigInt) -> BigInt {
    debug_assert!(b.is_positive());
    let q = a / b;
    let r = a - &q * b;
    if r.is_negative() { q - 1_u32 } else { q }
}

fn ceil_div_pos(a: &BigInt, b: &BigInt) -> BigInt {
    debug_assert!(b.is_positive());
    let q = a / b;
    let r = a - &q * b;
    if r.is_positive() { q + 1_u32 } else { q }
}

fn ceil_sqrt_nonneg(x: &BigInt) -> BigInt {
    debug_assert!(!x.is_negative());
    let s = x.sqrt();
    if &s * &s == *x { s } else { s + 1_u32 }
}

impl FixInterval {
    fn exact_int(n: i64, scale: u32) -> Self {
        let v = BigInt::from(n) << scale;
        Self {
            lo: v.clone(),
            hi: v,
            scale,
        }
    }

    fn zero(scale: u32) -> Self {
        Self {
            lo: BigInt::zero(),
            hi: BigInt::zero(),
            scale,
        }
    }

    fn from_dyadic(negative: bool, m: &BigUint, e: i64, scale: u32) -> Self {
        let shift = i128::from(e) + i128::from(scale);
        if shift >= 0 {
            let v = BigInt::from_biguint(
                if negative { Sign::Minus } else { Sign::Plus },
                m << u64_from_nonneg_i128(shift),
            );
            Self {
                lo: v.clone(),
                hi: v,
                scale,
            }
        } else {
            let k = u64_from_nonneg_i128(-shift);
            let q = m >> k;
            let exact = m.trailing_zeros().is_none_or(|tz| tz >= k);
            if negative {
                let hi = -BigInt::from(q);
                let lo = if exact { hi.clone() } else { &hi - 1_u32 };
                Self { lo, hi, scale }
            } else {
                let lo = BigInt::from(q);
                let hi = if exact { lo.clone() } else { &lo + 1_u32 };
                Self { lo, hi, scale }
            }
        }
    }

    fn rescale(&self, new_scale: u32) -> Self {
        match new_scale.cmp(&self.scale) {
            Ordering::Equal => self.clone(),
            Ordering::Greater => {
                let diff = new_scale - self.scale;
                Self {
                    lo: &self.lo << diff,
                    hi: &self.hi << diff,
                    scale: new_scale,
                }
            }
            Ordering::Less => {
                let diff = self.scale - new_scale;
                Self {
                    lo: floor_div_pow2(&self.lo, diff),
                    hi: ceil_div_pow2(&self.hi, diff),
                    scale: new_scale,
                }
            }
        }
    }

    fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
            scale: self.scale,
        }
    }

    fn add(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.scale, rhs.scale);
        Self {
            lo: &self.lo + &rhs.lo,
            hi: &self.hi + &rhs.hi,
            scale: self.scale,
        }
    }

    fn sub(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.scale, rhs.scale);
        Self {
            lo: &self.lo - &rhs.hi,
            hi: &self.hi - &rhs.lo,
            scale: self.scale,
        }
    }

    fn widen(&self, delta: &BigInt) -> Self {
        Self {
            lo: &self.lo - delta,
            hi: &self.hi + delta,
            scale: self.scale,
        }
    }

    fn shr_exact(&self, bits: u32) -> Self {
        Self {
            lo: floor_div_pow2(&self.lo, bits),
            hi: ceil_div_pow2(&self.hi, bits),
            scale: self.scale,
        }
    }

    fn shl_exact(&self, bits: u32) -> Self {
        Self {
            lo: &self.lo << bits,
            hi: &self.hi << bits,
            scale: self.scale,
        }
    }

    fn mul_u64(&self, k: u64) -> Self {
        let bk = BigInt::from(k);
        Self {
            lo: &self.lo * &bk,
            hi: &self.hi * &bk,
            scale: self.scale,
        }
    }

    fn mul_i64(&self, k: i64) -> Self {
        if k >= 0 {
            self.mul_u64(k.cast_unsigned())
        } else {
            self.mul_u64(k.unsigned_abs()).neg()
        }
    }

    fn mul_bigint(&self, k: &BigInt) -> Self {
        if k.is_negative() {
            let pos = -k;
            Self {
                lo: &self.hi * &pos,
                hi: &self.lo * &pos,
                scale: self.scale,
            }
            .neg()
        } else {
            Self {
                lo: &self.lo * k,
                hi: &self.hi * k,
                scale: self.scale,
            }
        }
    }

    fn div_pos_u64(&self, d: u64) -> Self {
        let bd = BigInt::from(d);
        Self {
            lo: floor_div_pos(&self.lo, &bd),
            hi: ceil_div_pos(&self.hi, &bd),
            scale: self.scale,
        }
    }

    fn div_pos_biguint(&self, d: &BigUint) -> Self {
        let bd = BigInt::from(d.clone());
        Self {
            lo: floor_div_pos(&self.lo, &bd),
            hi: ceil_div_pos(&self.hi, &bd),
            scale: self.scale,
        }
    }

    fn mul(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.scale, rhs.scale);
        let p0 = &self.lo * &rhs.lo;
        let p1 = &self.lo * &rhs.hi;
        let p2 = &self.hi * &rhs.lo;
        let p3 = &self.hi * &rhs.hi;
        let min_p = p0.clone().min(p1.clone()).min(p2.clone()).min(p3.clone());
        let max_p = p0.max(p1).max(p2).max(p3);
        Self {
            lo: floor_div_pow2(&min_p, self.scale),
            hi: ceil_div_pow2(&max_p, self.scale),
            scale: self.scale,
        }
    }

    fn square(&self) -> Self {
        let (min_p, max_p) = if !self.lo.is_negative() {
            (&self.lo * &self.lo, &self.hi * &self.hi)
        } else if !self.hi.is_positive() {
            (&self.hi * &self.hi, &self.lo * &self.lo)
        } else {
            let a = &self.lo * &self.lo;
            let b = &self.hi * &self.hi;
            (BigInt::zero(), a.max(b))
        };
        Self {
            lo: floor_div_pow2(&min_p, self.scale),
            hi: ceil_div_pow2(&max_p, self.scale),
            scale: self.scale,
        }
    }

    /// Divides `self / rhs`, returning `None` if `0` lies inside `rhs`.
    fn div_interval(&self, rhs: &Self) -> Option<Self> {
        debug_assert_eq!(self.scale, rhs.scale);
        if rhs.lo.is_positive() {
            let num_lo = &self.lo << self.scale;
            let num_hi = &self.hi << self.scale;
            let den_for_lo = if self.lo.is_negative() {
                &rhs.lo
            } else {
                &rhs.hi
            };
            let den_for_hi = if self.hi.is_negative() {
                &rhs.hi
            } else {
                &rhs.lo
            };
            Some(Self {
                lo: floor_div_pos(&num_lo, den_for_lo),
                hi: ceil_div_pos(&num_hi, den_for_hi),
                scale: self.scale,
            })
        } else if rhs.hi.is_negative() {
            self.neg().div_interval(&rhs.neg())
        } else {
            None
        }
    }

    /// Square root of a non-negative interval (`self.lo >= 0`).
    fn sqrt_nonneg(&self) -> Option<Self> {
        if self.lo.is_negative() {
            return None;
        }
        let s_lo = (&self.lo << self.scale).sqrt();
        let s_hi = ceil_sqrt_nonneg(&(&self.hi << self.scale));
        Some(Self {
            lo: s_lo,
            hi: s_hi,
            scale: self.scale,
        })
    }

    fn max_abs_scaled(&self) -> BigInt {
        self.lo.abs().max(self.hi.abs())
    }
}

/// Checks if both endpoints of `iv * 2^exp2` round to the identical `ExactFloat` in `fmt`.
fn try_round_interval(
    iv: &FixInterval,
    exp2: i64,
    exact_sign_neg: Option<bool>,
    fmt: FloatFormat,
) -> Option<ExactFloat> {
    if let Some(neg) = exact_sign_neg {
        if neg && !iv.hi.is_negative() {
            return None;
        }
        if !neg && !iv.lo.is_positive() {
            return None;
        }
    } else if iv.lo.is_negative() && iv.hi.is_positive() {
        // Sign not yet resolved around zero.
        return None;
    }
    let eff_exp = exp2.checked_sub(i64::from(iv.scale))?;
    let zero_neg = exact_sign_neg.unwrap_or_else(|| iv.lo.is_negative());
    let r_lo = ExactFloat::from_signed_dyadic(&iv.lo, eff_exp, zero_neg, fmt);
    let r_hi = ExactFloat::from_signed_dyadic(&iv.hi, eff_exp, zero_neg, fmt);
    if r_lo == r_hi { Some(r_lo) } else { None }
}

/// Ziv's adaptive precision refinement loop for a total interval producer.
fn ziv_eval<F>(
    fmt: FloatFormat,
    op: &str,
    exact_sign_neg: Option<bool>,
    mut f: F,
) -> ExactResult<ExactFloat>
where
    F: FnMut(u32) -> (FixInterval, i64),
{
    ziv_eval_opt(fmt, op, exact_sign_neg, |w| Some(f(w)))
}

/// Ziv's adaptive precision refinement loop for a fallible interval producer (e.g. division near 0).
fn ziv_eval_opt<F>(
    fmt: FloatFormat,
    op: &str,
    exact_sign_neg: Option<bool>,
    mut f: F,
) -> ExactResult<ExactFloat>
where
    F: FnMut(u32) -> Option<(FixInterval, i64)>,
{
    let prec = fmt.precision();
    let mut extra = 44_u32;
    loop {
        let w = prec.saturating_add(extra);
        if let Some((iv, exp2)) = f(w)
            && let Some(rounded) = try_round_interval(&iv, exp2, exact_sign_neg, fmt)
        {
            return Ok(rounded);
        }
        if extra >= MAX_ZIV_EXTRA_BITS {
            return Err(ExactFloatError::HostRefused(format!(
                "{op}: Ziv refinement exceeded {MAX_ZIV_EXTRA_BITS} guard bits at {fmt}"
            )));
        }
        extra = (extra * 2).min(MAX_ZIV_EXTRA_BITS);
    }
}

// ============================================================================
// Cached High-Precision Transcendental Constants (`pi`, `ln(2)`)
// ============================================================================

static PI_CACHE: OnceLock<Mutex<Option<(u32, FixInterval)>>> = OnceLock::new();
static LN2_CACHE: OnceLock<Mutex<Option<(u32, FixInterval)>>> = OnceLock::new();

/// Computes `atan(1 / q)` (`q >= 5`) rigorously at scale `scale`.
fn atan_recip_u64(q: u64, scale: u32) -> FixInterval {
    let guard = 24_u32;
    let s = scale + guard;
    let q_big = BigInt::from(q);
    let q2 = BigInt::from(q * q);
    let one = BigInt::one() << s;

    // Track exact interval for 1 / q^(2k + 1).
    let mut p_lo = floor_div_pos(&one, &q_big);
    let mut p_hi = ceil_div_pos(&one, &q_big);
    let mut sum_lo = BigInt::zero();
    let mut sum_hi = BigInt::zero();
    let mut k = 0_u64;

    loop {
        let denom = BigInt::from(2 * k + 1);
        let t_lo = floor_div_pos(&p_lo, &denom);
        let t_hi = ceil_div_pos(&p_hi, &denom);
        if t_hi <= BigInt::one() {
            // Alternating tail bounded by [0, t_hi] or [-t_hi, 0] at scale s.
            if k.is_multiple_of(2) {
                sum_hi += &t_hi;
            } else {
                sum_lo -= &t_hi;
            }
            break;
        }
        if k.is_multiple_of(2) {
            sum_lo += &t_lo;
            sum_hi += &t_hi;
        } else {
            sum_lo -= &t_hi;
            sum_hi -= &t_lo;
        }
        p_lo = floor_div_pos(&p_lo, &q2);
        p_hi = ceil_div_pos(&p_hi, &q2);
        k += 1;
    }

    FixInterval {
        lo: sum_lo,
        hi: sum_hi,
        scale: s,
    }
    .rescale(scale)
}

/// Computes `atanh(1 / q) = sum_{k>=0} 1 / ((2k + 1) * q^(2k + 1))` (`q >= 5`) at scale `scale`.
fn atanh_recip_u64(q: u64, scale: u32) -> FixInterval {
    let guard = 24_u32;
    let s = scale + guard;
    let q_big = BigInt::from(q);
    let q2 = BigInt::from(q * q);
    let one = BigInt::one() << s;

    let mut p_lo = floor_div_pos(&one, &q_big);
    let mut p_hi = ceil_div_pos(&one, &q_big);
    let mut sum_lo = BigInt::zero();
    let mut sum_hi = BigInt::zero();
    let mut k = 0_u64;

    loop {
        let denom = BigInt::from(2 * k + 1);
        let t_lo = floor_div_pos(&p_lo, &denom);
        let t_hi = ceil_div_pos(&p_hi, &denom);
        if t_hi <= BigInt::one() {
            // Geometric tail: sum_{j>=k} <= t_hi * q^2 / (q^2 - 1) <= 2 * t_hi <= 2.
            sum_hi += 2_u32;
            break;
        }
        sum_lo += &t_lo;
        sum_hi += &t_hi;
        p_lo = floor_div_pos(&p_lo, &q2);
        p_hi = ceil_div_pos(&p_hi, &q2);
        k += 1;
    }

    FixInterval {
        lo: sum_lo,
        hi: sum_hi,
        scale: s,
    }
    .rescale(scale)
}

/// Returns a rigorous interval enclosing `pi` at fractional precision `scale`, using Machin's
/// formula `pi = 16 * atan(1/5) - 4 * atan(1/239)` with monotonic precision caching.
fn cached_pi(scale: u32) -> FixInterval {
    let lock = PI_CACHE.get_or_init(|| Mutex::new(None));
    if let Ok(guard) = lock.lock()
        && let Some((cached_bits, ref cached_iv)) = *guard
        && cached_bits >= scale
    {
        return cached_iv.rescale(scale);
    }
    let compute_bits = scale.max(256).next_power_of_two();
    let work = compute_bits + 16;
    let a = atan_recip_u64(5, work).mul_u64(16);
    let b = atan_recip_u64(239, work).mul_u64(4);
    let iv = a.sub(&b).rescale(compute_bits);
    if let Ok(mut guard) = lock.lock()
        && guard.as_ref().is_none_or(|(b, _)| *b < compute_bits)
    {
        *guard = Some((compute_bits, iv.clone()));
    }
    iv.rescale(scale)
}

/// Returns a rigorous interval enclosing `ln(2)` at fractional precision `scale`, using the exact
/// Machin-like identity `ln(2) = 18 * atanh(1/26) - 2 * atanh(1/4801) + 8 * atanh(1/8749)`.
fn cached_ln2(scale: u32) -> FixInterval {
    let lock = LN2_CACHE.get_or_init(|| Mutex::new(None));
    if let Ok(guard) = lock.lock()
        && let Some((cached_bits, ref cached_iv)) = *guard
        && cached_bits >= scale
    {
        return cached_iv.rescale(scale);
    }
    let compute_bits = scale.max(256).next_power_of_two();
    let work = compute_bits + 16;
    let a = atanh_recip_u64(26, work).mul_u64(18);
    let b = atanh_recip_u64(4801, work).mul_u64(2);
    let c = atanh_recip_u64(8749, work).mul_u64(8);
    let iv = a.sub(&b).add(&c).rescale(compute_bits);
    if let Ok(mut guard) = lock.lock()
        && guard.as_ref().is_none_or(|(b, _)| *b < compute_bits)
    {
        *guard = Some((compute_bits, iv.clone()));
    }
    iv.rescale(scale)
}

// ============================================================================
// Core Transcendental Interval Evaluators
// ============================================================================

/// Computes `exp(u)` for an interval `u` with `|u| <= 1` at internal scale `scale`.
fn exp_small_interval(u: &FixInterval) -> FixInterval {
    let s = u.scale;
    let h = 8_u32;
    let work = s + h + 16;
    let u_s = u.rescale(work).shr_exact(h);

    let mut sum = FixInterval::exact_int(1, work);
    let mut term = FixInterval::exact_int(1, work);
    let mut k = 1_u64;
    loop {
        term = term.mul(&u_s).div_pos_u64(k);
        let mag = term.max_abs_scaled();
        if mag <= BigInt::one() {
            // Remainder bounded by 2 * |u_s|^k / k! since |u_s| < 1/2.
            let tail = BigInt::from(2_u32);
            sum = sum.widen(&tail);
            break;
        }
        sum = sum.add(&term);
        k += 1;
    }

    for _ in 0..h {
        sum = sum.square();
    }
    sum.rescale(s)
}

/// Computes `exp(x)` for dyadic `x = (-1)^neg * m * 2^e`, returning `(iv, exp2)` representing
/// `iv * 2^exp2`.
fn exp_dyadic_interval(neg: bool, sig: &BigUint, exp: i64, prec_w: u32) -> (FixInterval, i64) {
    let work = prec_w + 24;
    let x_iv = FixInterval::from_dyadic(neg, sig, exp, work);
    let ln2 = cached_ln2(work + 16).rescale(work);
    // Estimate k = round(x / ln(2)) using integer division at scale `work`.
    let k_big = if x_iv.lo.is_negative() {
        -((-(&x_iv.hi) + (&ln2.lo >> 1_u32)) / &ln2.lo)
    } else {
        (&x_iv.lo + (&ln2.lo >> 1_u32)) / &ln2.lo
    };
    let shift_k = k_big.to_i64().unwrap_or(0);
    let rem = x_iv.sub(&ln2.mul_i64(shift_k));
    let out = exp_small_interval(&rem);
    (out.rescale(prec_w), shift_k)
}

/// Computes `exp(p)` where `p` is an arbitrary `FixInterval` (used by `pow` and high-degree `root`).
fn exp_interval_general(arg: &FixInterval, prec_w: u32) -> (FixInterval, i64) {
    let work = arg.scale.max(prec_w + 24);
    let arg_w = arg.rescale(work);
    let ln2 = cached_ln2(work + 16).rescale(work);
    let mid = (&arg_w.lo + &arg_w.hi) >> 1_u32;
    let k_big = if mid.is_negative() {
        -((-mid + (&ln2.lo >> 1_u32)) / &ln2.lo)
    } else {
        (&mid + (&ln2.lo >> 1_u32)) / &ln2.lo
    };
    let shift_k = k_big.to_i64().unwrap_or(0);
    let rem = arg_w.sub(&ln2.mul_i64(shift_k));
    let out = exp_small_interval(&rem);
    (out.rescale(prec_w), shift_k)
}

/// Computes `ln(f)` for an interval `f` in `[0.5, 2.0]` using `sqrt` halving + `atanh` Taylor series.
fn ln_reduced_interval(val: &FixInterval) -> Option<FixInterval> {
    let out_scale = val.scale;
    let halvings = 5_u32;
    let work = out_scale + halvings + 24;
    let mut cur = val.rescale(work);
    for _ in 0..halvings {
        cur = cur.sqrt_nonneg()?;
    }
    let one = FixInterval::exact_int(1, work);
    let num = cur.sub(&one);
    let den = cur.add(&one);
    let ratio = num.div_interval(&den)?;
    let ratio2 = ratio.square();

    // ln(cur) = 2 * ratio * (1 + ratio^2/3 + ratio^4/5 + ...)
    let mut sum = ratio.clone();
    let mut pow_u = ratio;
    let mut step = 1_u64;
    loop {
        pow_u = pow_u.mul(&ratio2);
        let term = pow_u.div_pos_u64(2 * step + 1);
        let mag = term.max_abs_scaled();
        if mag <= BigInt::one() {
            // Geometric tail bounded by 2 * |term| <= 2 since |ratio| < 1/32.
            sum = sum.widen(&BigInt::from(2_u32));
            break;
        }
        sum = sum.add(&term);
        step += 1;
    }
    // Multiply by 2^(halvings + 1) = 2 * 2^halvings.
    Some(sum.shl_exact(halvings + 1).rescale(out_scale))
}

/// Computes `ln(m * 2^e)` (`m * 2^e > 0`, `!= 1`), returning `(iv, exp2)` representing `iv * 2^exp2`.
///
/// Uses a zero-cancellation relative-precision path when `x` is close to `1` (`0.75 <= x <= 1.25`).
fn ln_positive_dyadic_interval(m: &BigUint, e: i64, w: u32) -> (FixInterval, i64) {
    let top_x = e + i64::try_from(m.bits()).unwrap_or(0) - 1;

    // Near-1 relative-precision path: x in [0.75, 1.25].
    let in_near_one = (top_x == 0
        && cmp_positive_dyadic(m, e, &BigUint::from(5_u32), -2) != Ordering::Greater)
        || (top_x == -1
            && cmp_positive_dyadic(m, e, &BigUint::from(3_u32), -2) != Ordering::Less);
    if in_near_one {
        let x_gt_1 = top_x == 0;
        let (m_d, e_d) = abs_diff_from_one(m, e);
        let top_d = e_d + i64::try_from(m_d.bits()).unwrap_or(0) - 1;
        let work = w + 28;

        // Compute d_hat = d * 2^(-top_d) with |d_hat| in [1, 2).
        let d_hat = FixInterval::from_dyadic(!x_gt_1, &m_d, e_d - top_d, work);
        // 2 + d = 2 + d_hat * 2^top_d (exact in [1.75, 2.25]).
        let two_plus_d = FixInterval::exact_int(2, work)
            .add(&FixInterval::from_dyadic(!x_gt_1, &m_d, e_d, work));
        let u_hat = d_hat
            .div_interval(&two_plus_d)
            .unwrap_or_else(|| FixInterval::zero(work));

        // ln(1 + d) = 2 * u_hat * 2^top_d * (1 + u^2/3 + u^4/5 + ...),
        // where u^2 = u_hat^2 * 2^(2 * top_d).
        let mut series = FixInterval::exact_int(1, work);
        let neg_shift_2 = (-2 * top_d).max(0);
        if neg_shift_2 <= i64::from(work) + 4 {
            let u_hat_sq = u_hat.square();
            let u2 = u_hat_sq.shr_exact(u32::try_from(neg_shift_2).unwrap_or(work));
            let mut pow_u2 = FixInterval::exact_int(1, work);
            let mut k = 1_u64;
            loop {
                pow_u2 = pow_u2.mul(&u2);
                let term = pow_u2.div_pos_u64(2 * k + 1);
                if term.max_abs_scaled() <= BigInt::one() {
                    series = series.widen(&BigInt::from(2_u32));
                    break;
                }
                series = series.add(&term);
                k += 1;
            }
        } else {
            // u^2 < 2^-(work + 4), so 1 <= series <= 1 + 1 ulp at scale `work`.
            series.hi += 1_u32;
        }
        let res = u_hat.mul(&series).shl_exact(1).rescale(w);
        return (res, top_d);
    }

    // General path: write x = f * 2^k with f in [0.75, 1.5], so ln(x) = k * ln(2) + ln(f).
    let work = w + 28;
    let gt_one_half = cmp_positive_dyadic(m, e - top_x, &BigUint::from(3_u32), -1) == Ordering::Greater;
    let k = if gt_one_half { top_x + 1 } else { top_x };
    let f_iv = FixInterval::from_dyadic(false, m, e - k, work);
    let ln_f = ln_reduced_interval(&f_iv).unwrap_or_else(|| FixInterval::zero(work));
    let ln2 = cached_ln2(work + 16).rescale(work);
    let total = ln_f.add(&ln2.mul_i64(k));
    (total.rescale(w), 0)
}

/// Computes `(sin(r), cos(r))` for `|r| <= 1` using argument halving + Taylor + double angle.
fn sin_cos_small_interval(angle: &FixInterval) -> (FixInterval, FixInterval) {
    let out_scale = angle.scale;
    let halvings = 7_u32;
    let work = out_scale + 2 * halvings + 20;
    let red = angle.rescale(work).shr_exact(halvings);
    let red2 = red.square();

    // sin(red) = red - red^3/3! + red^5/5! - ...
    let mut sin_sum = red.clone();
    let mut sin_term = red;
    let mut sin_step = 1_u64;
    loop {
        sin_term = sin_term
            .mul(&red2)
            .div_pos_u64((2 * sin_step) * (2 * sin_step + 1));
        if sin_term.max_abs_scaled() <= BigInt::one() {
            sin_sum = sin_sum.widen(&BigInt::from(2_u32));
            break;
        }
        if sin_step % 2 == 1 {
            sin_sum = sin_sum.sub(&sin_term);
        } else {
            sin_sum = sin_sum.add(&sin_term);
        }
        sin_step += 1;
    }

    // cos(red) = 1 - red^2/2! + red^4/4! - ...
    let mut cos_sum = FixInterval::exact_int(1, work);
    let mut cos_term = FixInterval::exact_int(1, work);
    let mut cos_step = 1_u64;
    loop {
        cos_term = cos_term
            .mul(&red2)
            .div_pos_u64((2 * cos_step - 1) * (2 * cos_step));
        if cos_term.max_abs_scaled() <= BigInt::one() {
            cos_sum = cos_sum.widen(&BigInt::from(2_u32));
            break;
        }
        if cos_step % 2 == 1 {
            cos_sum = cos_sum.sub(&cos_term);
        } else {
            cos_sum = cos_sum.add(&cos_term);
        }
        cos_step += 1;
    }

    // Double angle `halvings` times.
    for _ in 0..halvings {
        let next_sin = sin_sum.mul(&cos_sum).shl_exact(1);
        let next_cos = cos_sum.square().sub(&sin_sum.square());
        sin_sum = next_sin;
        cos_sum = next_cos;
    }

    (sin_sum.rescale(out_scale), cos_sum.rescale(out_scale))
}

/// Computes `(sin(x), cos(x))` for arbitrary dyadic `x = (-1)^neg * m * 2^e` using Payne-Hanek
/// exact range reduction modulo `pi/2`.
fn sin_cos_dyadic_interval(
    neg: bool,
    m: &BigUint,
    e: i64,
    w: u32,
) -> (FixInterval, FixInterval) {
    let top_x = e + i64::try_from(m.bits()).unwrap_or(0) - 1;
    let extra_int_bits = if top_x > 0 {
        u32::try_from(top_x).unwrap_or(0) + 16
    } else {
        16
    };
    let s_red = w + extra_int_bits + 24;
    let pi_half = cached_pi(s_red + 8).shr_exact(1).rescale(s_red);
    let x_abs = FixInterval::from_dyadic(false, m, e, s_red);

    // Quadrant q = round(|x| / (pi/2)).
    let q_big = (&x_abs.lo + (&pi_half.lo >> 1_u32)) / &pi_half.lo;
    let r = x_abs.sub(&pi_half.mul_bigint(&q_big));

    let (sr, cr) = sin_cos_small_interval(&r.rescale(w + 16));
    let quad = ((&q_big % 4_u32).to_u32()).unwrap_or(0);
    let (mut s_abs, c_abs) = match quad {
        0 => (sr, cr),
        1 => (cr, sr.neg()),
        2 => (sr.neg(), cr.neg()),
        _ => (cr.neg(), sr),
    };
    if neg {
        s_abs = s_abs.neg();
    }
    (s_abs.rescale(w), c_abs.rescale(w))
}

/// Computes `atan(u)` for an interval `0 <= u <= 1` using half-angle reduction + Taylor series.
fn atan_unit_interval(u: &FixInterval) -> Option<FixInterval> {
    let s = u.scale;
    let h = 6_u32;
    let work = s + h + 24;
    let one = FixInterval::exact_int(1, work);
    let mut cur = u.rescale(work);
    for _ in 0..h {
        let denom = one.add(&one.add(&cur.square()).sqrt_nonneg()?);
        cur = cur.div_interval(&denom)?;
    }

    // Now |cur| <= 1/64: atan(cur) = cur - cur^3/3 + cur^5/5 - ...
    let cur2 = cur.square();
    let mut sum = cur.clone();
    let mut pow_cur = cur;
    let mut k = 1_u64;
    loop {
        pow_cur = pow_cur.mul(&cur2);
        let term = pow_cur.div_pos_u64(2 * k + 1);
        if term.max_abs_scaled() <= BigInt::one() {
            sum = sum.widen(&BigInt::from(2_u32));
            break;
        }
        if k % 2 == 1 {
            sum = sum.sub(&term);
        } else {
            sum = sum.add(&term);
        }
        k += 1;
    }

    Some(sum.shl_exact(h).rescale(s))
}

/// Computes `atan(u_hat * 2^exp2)` for tiny `u_hat * 2^exp2 > 0` (`exp2 <= -8`, `u_hat in [0.5, 2)`)
/// preserving full relative precision `w`.
fn atan_tiny_scaled(u_hat: &FixInterval, exp2: i64, w: u32) -> (FixInterval, i64) {
    let work = w + 24;
    let u_h = u_hat.rescale(work);
    let mut series = FixInterval::exact_int(1, work);
    let neg_shift_2 = (-2 * exp2).max(0);
    if neg_shift_2 <= i64::from(work) + 4 {
        let u2 = u_h
            .square()
            .shr_exact(u32::try_from(neg_shift_2).unwrap_or(work));
        let mut pow_u2 = FixInterval::exact_int(1, work);
        let mut k = 1_u64;
        loop {
            pow_u2 = pow_u2.mul(&u2);
            let term = pow_u2.div_pos_u64(2 * k + 1);
            if term.max_abs_scaled() <= BigInt::one() {
                series = series.widen(&BigInt::from(2_u32));
                break;
            }
            if k % 2 == 1 {
                series = series.sub(&term);
            } else {
                series = series.add(&term);
            }
            k += 1;
        }
    } else {
        series.lo -= 1_u32;
    }
    (u_h.mul(&series).rescale(w), exp2)
}

/// Computes `atan(m * 2^e)` for positive `m * 2^e`, returning `(iv, exp2)`.
fn atan_positive_dyadic_interval(m: &BigUint, e: i64, w: u32) -> (FixInterval, i64) {
    let top_x = e + i64::try_from(m.bits()).unwrap_or(0) - 1;
    let work = w + 24;
    if top_x <= -8 {
        let u_hat = FixInterval::from_dyadic(false, m, e - top_x, work);
        return atan_tiny_scaled(&u_hat, top_x, w);
    }
    if cmp_positive_dyadic(m, e, &BigUint::one(), 0) != Ordering::Greater {
        let u = FixInterval::from_dyadic(false, m, e, work);
        let res = atan_unit_interval(&u).unwrap_or_else(|| FixInterval::zero(work));
        return (res.rescale(w), 0);
    }
    // |x| > 1: atan(x) = pi/2 - atan(1 / x).
    let pi_half = cached_pi(work + 8).shr_exact(1).rescale(work);
    // 1 / x = (1 / m) * 2^(-e), computed directly at scale `work`.
    let inv_x = inv_positive_dyadic_interval(m, e, work);
    let atan_inv = atan_unit_interval(&inv_x).unwrap_or_else(|| FixInterval::zero(work));
    (pi_half.sub(&atan_inv).rescale(w), 0)
}

/// Computes `1 / (m * 2^e)` rigorously in `FixInterval` at scale `scale` (for `m * 2^e >= 1`).
fn inv_positive_dyadic_interval(m: &BigUint, e: i64, scale: u32) -> FixInterval {
    let num_shift = i128::from(scale) - i128::from(e);
    if num_shift >= 0 {
        let num = BigInt::one() << u64_from_nonneg_i128(num_shift);
        let den = BigInt::from(m.clone());
        FixInterval {
            lo: floor_div_pos(&num, &den),
            hi: ceil_div_pos(&num, &den),
            scale,
        }
    } else {
        let den = BigInt::from(m.clone()) << u64_from_nonneg_i128(-num_shift);
        let one = BigInt::one();
        FixInterval {
            lo: floor_div_pos(&one, &den),
            hi: ceil_div_pos(&one, &den),
            scale,
        }
    }
}

/// Computes `asin(x)` for `0 < x < 1` with zero cancellation near `x = 1`.
fn asin_positive_unit_interval(m: &BigUint, e: i64, w: u32) -> Option<(FixInterval, i64)> {
    let top_x = e + i64::try_from(m.bits()).unwrap_or(0) - 1;
    let work = w + 28;
    // Exact 1 - x and 1 + x:
    let (m_diff, e_diff) = abs_diff_from_one(m, e);
    let top_diff = e_diff + i64::try_from(m_diff.bits()).unwrap_or(0) - 1;
    let extra_bits = if top_diff < -4 {
        u32::try_from((-top_diff) / 2).unwrap_or(0) + 16
    } else {
        0
    };
    let s = work + extra_bits;

    let one_minus_x = FixInterval::from_dyadic(false, &m_diff, e_diff, s);
    let x_iv = FixInterval::from_dyadic(false, m, e, s);
    let one_plus_x = FixInterval::exact_int(1, s).add(&x_iv);
    let radical = one_minus_x.mul(&one_plus_x).sqrt_nonneg()?;

    if top_x <= -8 {
        // Tiny x: asin(x) = atan(x / sqrt(1 - x^2)) at relative precision!
        let x_hat = FixInterval::from_dyadic(false, m, e - top_x, work);
        let rad_w = radical.rescale(work);
        let ratio_hat = x_hat.div_interval(&rad_w)?;
        return Some(atan_tiny_scaled(&ratio_hat, top_x, w));
    }

    if x_iv.hi <= radical.lo {
        let ratio = x_iv.div_interval(&radical)?;
        let res = atan_unit_interval(&ratio)?;
        Some((res.rescale(w), 0))
    } else {
        // x / radical >= 1: asin(x) = pi/2 - atan(radical / x).
        let pi_half = cached_pi(s + 8).shr_exact(1).rescale(s);
        let inv_ratio = radical.div_interval(&x_iv)?;
        let res = pi_half.sub(&atan_unit_interval(&inv_ratio)?);
        Some((res.rescale(w), 0))
    }
}

/// Computes `acos(x) = 2 * atan(sqrt((1 - x) / (1 + x)))` for `-1 < x < 1` with zero cancellation
/// near both `+1` and `-1`.
fn acos_unit_interval(neg: bool, m: &BigUint, e: i64, w: u32) -> Option<(FixInterval, i64)> {
    let (m_diff, e_diff) = abs_diff_from_one(m, e);
    let top_diff = e_diff + i64::try_from(m_diff.bits()).unwrap_or(0) - 1;
    let work = w + 32;

    if neg {
        // -1 < x < 0: acos(x) = pi - acos(|x|).
        let (a_pos, a_exp) = acos_unit_interval(false, m, e, work)?;
        let a_scaled = match a_exp.cmp(&0) {
            Ordering::Equal => a_pos.rescale(work),
            Ordering::Less => {
                let sh = u32::try_from(-a_exp).unwrap_or(work);
                a_pos.rescale(work).shr_exact(sh.min(work + 8))
            }
            Ordering::Greater => a_pos.rescale(work).shl_exact(u32::try_from(a_exp).unwrap_or(0)),
        };
        let pi = cached_pi(work + 8).rescale(work);
        Some((pi.sub(&a_scaled).rescale(w), 0))
    } else {
        // 0 < x < 1: num = 1 - x = m_diff * 2^e_diff, den = 1 + x in (1, 2).
        let den = FixInterval::exact_int(1, work).add(&FixInterval::from_dyadic(false, m, e, work));
        if top_diff <= -16 {
            // Very close to 1: keep relative precision on sqrt((1-x)/(1+x))!
            let half_exp = top_diff.div_euclid(2);
            let rem_exp = e_diff - 2 * half_exp;
            let num_hat = FixInterval::from_dyadic(false, &m_diff, rem_exp, work);
            let t_hat = num_hat.div_interval(&den)?.sqrt_nonneg()?;
            let (at, at_exp) = atan_tiny_scaled(&t_hat, half_exp, w);
            return Some((at, at_exp + 1));
        }
        let num = FixInterval::from_dyadic(false, &m_diff, e_diff, work);
        let t = num.div_interval(&den)?.sqrt_nonneg()?;
        let res = atan_unit_interval(&t)?.shl_exact(1);
        Some((res.rescale(w), 0))
    }
}

/// Computes `|atan2(y, x)|` for finite nonzero `|y| = my * 2^ey`, `|x| = mx * 2^ex` and `sx = (x < 0)`.
fn atan2_finite_positive(
    my: &BigUint,
    ey: i64,
    mx: &BigUint,
    ex: i64,
    sx: bool,
    cmp_mag: Ordering,
    w: u32,
) -> Option<(FixInterval, i64)> {
    let work = w + 28;
    if cmp_mag == Ordering::Greater {
        // |y| > |x|: compute phi = atan(|x| / |y|) in (0, pi/4).
        let r = positive_ratio_interval(mx, ex, my, ey, work);
        let phi = atan_unit_interval(&r)?;
        let pi_half = cached_pi(work + 8).shr_exact(1).rescale(work);
        let res = if sx {
            pi_half.add(&phi)
        } else {
            pi_half.sub(&phi)
        };
        Some((res.rescale(w), 0))
    } else {
        // |y| <= |x|: compute ratio r = |y| / |x| in (0, 1].
        let top_y = ey + i64::try_from(my.bits()).unwrap_or(0) - 1;
        let top_x = ex + i64::try_from(mx.bits()).unwrap_or(0) - 1;
        let approx_exp = top_y - top_x;
        if !sx && approx_exp <= -8 {
            // Relative-precision atan(|y| / |x|).
            let r_hat = positive_ratio_interval(my, ey - approx_exp, mx, ex, work);
            return Some(atan_tiny_scaled(&r_hat, approx_exp, w));
        }
        let r = positive_ratio_interval(my, ey, mx, ex, work);
        let theta = atan_unit_interval(&r)?;
        if sx {
            let pi = cached_pi(work + 8).rescale(work);
            Some((pi.sub(&theta).rescale(w), 0))
        } else {
            Some((theta.rescale(w), 0))
        }
    }
}

/// Computes exact interval for `(ma * 2^ea) / (mb * 2^eb)` at scale `scale`.
fn positive_ratio_interval(
    ma: &BigUint,
    ea: i64,
    mb: &BigUint,
    eb: i64,
    scale: u32,
) -> FixInterval {
    let shift = i128::from(ea) - i128::from(eb) + i128::from(scale);
    if shift >= 0 {
        let num = BigInt::from(ma << u64_from_nonneg_i128(shift));
        let den = BigInt::from(mb.clone());
        FixInterval {
            lo: floor_div_pos(&num, &den),
            hi: ceil_div_pos(&num, &den),
            scale,
        }
    } else {
        let neg_shift = u64_from_nonneg_i128(-shift);
        // Fast zero-interval check when ratio < 2^(-scale - 2).
        let top_a = i128::from(ma.bits());
        let top_b = i128::from(mb.bits()) + i128::from(neg_shift);
        if top_a < top_b - 1 {
            return FixInterval {
                lo: BigInt::zero(),
                hi: BigInt::one(),
                scale,
            };
        }
        let num = BigInt::from(ma.clone());
        let den = BigInt::from(mb << neg_shift);
        FixInterval {
            lo: floor_div_pos(&num, &den),
            hi: ceil_div_pos(&num, &den),
            scale,
        }
    }
}

/// Computes `|x|^y = exp(y * ln(|x|))` in `FixInterval` for positive `x = mx * 2^ex` and `y = ±my * 2^ey`.
fn pow_positive_dyadic_interval(
    mx: &BigUint,
    ex: i64,
    sy: bool,
    my: &BigUint,
    ey: i64,
    w: u32,
) -> (FixInterval, i64) {
    let top_y = ey + i64::try_from(my.bits()).unwrap_or(0) - 1;
    let extra = if top_y > 0 {
        u32::try_from(top_y.min(2048)).unwrap_or(0) + 32
    } else {
        32
    };
    let work = w + extra;
    let (ln_iv, ln_exp) = ln_positive_dyadic_interval(mx, ex, work);
    // Product y * ln(x) = (y * 2^ln_exp) * ln_iv.
    let eff_ey = ey.saturating_add(ln_exp);
    let y_iv = FixInterval::from_dyadic(sy, my, eff_ey, work);
    let prod = y_iv.mul(&ln_iv);
    exp_interval_general(&prod, w)
}

/// Computes `x^(1/n) = exp(ln(x) / n)` via Ziv's strategy for positive `x` and large `n`.
fn ziv_root_via_exp_ln(x: &ExactFloat, n: &BigUint, fmt: FloatFormat) -> ExactResult<ExactFloat> {
    let ExactFloatKind::Finite {
        significand: mx,
        exponent: ex,
        ..
    } = &x.kind
    else {
        return Ok(x.clone());
    };
    ziv_eval(fmt, "FLOAT.root", Some(false), |w| {
        let work = w + 32;
        let (ln_iv, ln_exp) = ln_positive_dyadic_interval(mx, *ex, work);
        // Scale ln_iv by 2^ln_exp then divide by n.
        let scaled_ln = if ln_exp >= 0 {
            ln_iv.shl_exact(u32::try_from(ln_exp).unwrap_or(0))
        } else {
            let sh = u32::try_from(-ln_exp).unwrap_or(work);
            ln_iv.shr_exact(sh.min(work + 16))
        };
        let quot = scaled_ln.div_pos_biguint(n);
        exp_interval_general(&quot, w)
    })
}

#[cfg(test)]
mod tests {
    use crate::float_format::{LN2_DECIMAL, PI_DECIMAL};
    use crate::{FloatFormat, SmallInt};
    use num_bigint::BigInt;

    use super::{
        ExactFloat, cached_ln2, cached_pi, ceil_div_pos, ceil_div_pow2, floor_div_pos,
        floor_div_pow2,
    };

    fn parse_f(s: &str) -> ExactFloat {
        ExactFloat::parse(s)
            .expect("within host box")
            .expect("valid float literal")
    }

    #[test]
    fn root_degree_zero_is_nan_and_negative_degree_is_refused() {
        for lit in ["3.0p53x11", "4.0p53x11", "1.0p53x11", "-8.0p53x11", "0.0p53x11"] {
            let x = parse_f(lit);
            assert!(x.root(&SmallInt::from(0_i64)).expect(lit).is_nan(), "{lit}");
            for deg in [-1_i64, -2, -3] {
                assert!(x.root(&SmallInt::from(deg)).is_err(), "{lit} root {deg}");
            }
        }
        assert_eq!(
            parse_f("9.0p53x11").root(&SmallInt::from(2_i64)).expect("sqrt").to_kore_string(),
            "3.0p53x11"
        );
    }

    #[test]
    fn precision_one_midpoint_ties_round_away_from_zero() {
        use num_bigint::BigUint;

        let fmt = FloatFormat::new(1, 5).expect("p1x5");
        let emax = fmt.max_exponent();
        for negative in [false, true] {
            let tie = ExactFloat::from_rational(negative, BigUint::from(3_u32), BigUint::from(1_u32), 0, fmt);
            let away = ExactFloat::from_rational(negative, BigUint::from(4_u32), BigUint::from(1_u32), 0, fmt);
            assert!(!tie.is_infinite(), "1.5 * 2^1 must stay finite");
            assert_eq!(tie, away);

            let three_quarters =
                ExactFloat::from_rational(negative, BigUint::from(3_u32), BigUint::from(4_u32), 0, fmt);
            let one = ExactFloat::from_rational(negative, BigUint::from(1_u32), BigUint::from(1_u32), 0, fmt);
            assert_eq!(three_quarters, one);

            let below_max = ExactFloat::from_rational(negative, BigUint::from(3_u32), BigUint::from(1_u32), emax - 2, fmt);
            let max = ExactFloat::from_rational(negative, BigUint::from(1_u32), BigUint::from(1_u32), emax, fmt);
            assert!(!max.is_infinite());
            assert_eq!(below_max, max);

            let at_max = ExactFloat::from_rational(negative, BigUint::from(3_u32), BigUint::from(1_u32), emax - 1, fmt);
            assert!(at_max.is_infinite(), "away-from-zero past emax overflows");
            assert_eq!(at_max, ExactFloat::infinity(fmt, negative));
        }
    }

    #[test]
    fn format_mpfr_refuses_unbounded_precision() {
        let zero = parse_f("0.0p53x11");
        let one = parse_f("1.5p53x11");
        for spec in [
            "%.10000000000Rf",
            "%.18446744073709551615Re",
            "%.18446744073709551615Rg",
            "%.99999999999999999999999Rf",
        ] {
            assert_eq!(zero.format_mpfr(spec), None, "{spec}");
            assert_eq!(one.format_mpfr(spec), None, "{spec}");
        }
        let at_limit = format!("%.{}Rf", super::MAX_MPFR_FORMAT_PRECISION);
        let rendered = one.format_mpfr(&at_limit).expect("limit precision is accepted");
        assert_eq!(rendered.len(), 2 + super::MAX_MPFR_FORMAT_PRECISION);
        assert_eq!(one.format_mpfr("%.3Rf").as_deref(), Some("1.500"));
        assert_eq!(one.format_mpfr("%.2Re").as_deref(), Some("1.50e+00"));
    }

    #[test]
    fn floor_and_ceil_division_helpers_are_exact_for_all_signs() {
        for x in -15_i64..=15 {
            let bx = BigInt::from(x);
            assert_eq!(floor_div_pow2(&bx, 1), BigInt::from(x.div_euclid(2)));
            assert_eq!(ceil_div_pow2(&bx, 1), BigInt::from(-((-x).div_euclid(2))));
            assert_eq!(floor_div_pow2(&bx, 2), BigInt::from(x.div_euclid(4)));
            assert_eq!(ceil_div_pow2(&bx, 2), BigInt::from(-((-x).div_euclid(4))));
            let d = BigInt::from(3_i64);
            assert_eq!(floor_div_pos(&bx, &d), BigInt::from(x.div_euclid(3)));
            assert_eq!(ceil_div_pos(&bx, &d), BigInt::from(-((-x).div_euclid(3))));
        }
    }

    #[test]
    fn cached_pi_and_ln2_match_100_decimal_digits() {
        let scale = 400_u32;
        let ten_100 = BigInt::from(10_u32).pow(100);

        let pi = cached_pi(scale);
        let pi_lo = (&pi.lo * &ten_100) >> scale;
        let pi_hi = (&pi.hi * &ten_100) >> scale;
        assert_eq!(pi_lo, pi_hi);
        let pi_str = pi_lo.to_string();
        let expected_pi = PI_DECIMAL.replace('.', "");
        assert_eq!(&pi_str[..100], &expected_pi[..100]);

        let ln2 = cached_ln2(scale);
        let ln2_lo = (&ln2.lo * &ten_100) >> scale;
        let ln2_hi = (&ln2.hi * &ten_100) >> scale;
        assert_eq!(ln2_lo, ln2_hi);
        let ln2_str = format!("0.{ln2_lo:0>100}");
        assert_eq!(&ln2_str[..101], &LN2_DECIMAL[..101]);
    }

    // ------------------------------------------------------------------------
    // R18FS-01: F1 exact rootFloat probes
    // ------------------------------------------------------------------------
    #[test]
    fn r18fs_01_f1_root_exact_probes() {
        assert_eq!(
            parse_f("1048576.0p53x11")
                .root(&SmallInt::from(5_i64))
                .expect("F1-root-exact-2p20-5")
                .to_kore_string(),
            "16.0p53x11"
        );
        assert_eq!(
            parse_f("0.0009765625p53x11")
                .root(&SmallInt::from(5_i64))
                .expect("F1-root-exact-2pm10-5")
                .to_kore_string(),
            "0.25p53x11"
        );
        // Additional exact cubes & 5th roots mentioned in findings.toml:
        for (val, deg, expected) in [
            ("27.0p53x11", 3, "3.0p53x11"),
            ("64.0p53x11", 3, "4.0p53x11"),
            ("125.0p53x11", 3, "5.0p53x11"),
            ("1000.0p53x11", 3, "10.0p53x11"),
            ("1000000000000000.0p53x11", 3, "100000.0p53x11"),
            ("32.0p53x11", 5, "2.0p53x11"),
            ("243.0p53x11", 5, "3.0p53x11"),
            ("1024.0p53x11", 5, "4.0p53x11"),
            ("-27.0p53x11", 3, "-3.0p53x11"),
            ("-0.0p53x11", 3, "-0.0p53x11"),
            ("-0.0p53x11", 2, "-0.0p53x11"),
        ] {
            assert_eq!(
                parse_f(val)
                    .root(&SmallInt::from(deg))
                    .expect("exact root")
                    .to_kore_string(),
                expected
            );
        }
    }

    // ------------------------------------------------------------------------
    // R18FS-02: F2 inexact rootFloat probes & high-degree roots
    // ------------------------------------------------------------------------
    #[test]
    fn r18fs_02_f2_root_inexact_and_high_degree_probes() {
        assert_eq!(
            parse_f("10.0p53x11")
                .root(&SmallInt::from(5_i64))
                .expect("F2-root-inexact-10-5")
                .to_kore_string(),
            "1.584893192461113375912873380002565681934356689453125p53x11"
        );
        assert_eq!(
            parse_f("3.0p53x11")
                .root(&SmallInt::from(53_i64))
                .expect("F2-root-inexact-3-53")
                .to_kore_string(),
            "1.0209448619407017755378319634473882615566253662109375p53x11"
        );
        // o1-3-root-in (5 ulp error in old host: degree 54 at 7.796e289):
        assert_eq!(
            parse_f(
                "77962512091199983987249460976262110250274778788551979010148661881888570981623152126699701037675984444950118866475902879122385789396828477564241483478501385043419598462849756171958886604221130166325211137262936818240452815271048186004675360482164195774327121025708589572054519291395948150784.0p53x11"
            )
            .root(&SmallInt::from(54_i64))
            .expect("o1-3-root-in")
            .to_kore_string(),
            "233543.75356818109867163002490997314453125p53x11"
        );
        // rootgrid g14 (degree 1000) and g29 (degree 1000):
        assert_eq!(
            parse_f("2.0p53x11")
                .root(&SmallInt::from(1000_i64))
                .expect("g14-root-in")
                .to_kore_string(),
            "1.000693387462580741242845761007629334926605224609375p53x11"
        );
        assert_eq!(
            parse_f("3.0p53x11")
                .root(&SmallInt::from(1000_i64))
                .expect("g29-root-in")
                .to_kore_string(),
            "1.0010992159842040383210814979975111782550811767578125p53x11"
        );
        // T2 huge degrees 10^6 and 10^30 terminate cleanly:
        let r_1e6 = parse_f("2.0p53x11")
            .root(&SmallInt::from(1_000_000_i64))
            .expect("root degree 1e6");
        assert!(r_1e6.to_kore_string().starts_with("1.000000693147420"));
        let deg_1e30 = SmallInt::parse_radix("1000000000000000000000000000000", 10)
            .expect("10^30");
        assert_eq!(
            parse_f("2.0p53x11")
                .root(&deg_1e30)
                .expect("root degree 1e30")
                .to_kore_string(),
            "1.0p53x11"
        );
    }

    // ------------------------------------------------------------------------
    // R18FS-03: F3 exact rem probes
    // ------------------------------------------------------------------------
    #[test]
    fn r18fs_03_f3_rem_exact_probes() {
        assert_eq!(
            parse_f("100000000000000000000.0p53x11")
                .rem(&parse_f("3.0p53x11"))
                .expect("F3-rem-1e20-3")
                .to_kore_string(),
            "1.0p53x11"
        );
        assert_eq!(
            parse_f("100000000000000000.0p53x11")
                .rem(&parse_f("7.0p53x11"))
                .expect("F3-rem-1e17-7")
                .to_kore_string(),
            "-2.0p53x11"
        );
        assert_eq!(
            parse_f("18014398509481984.0p53x11")
                .rem(&parse_f("3.0p53x11"))
                .expect("F3-rem-2p54-3")
                .to_kore_string(),
            "1.0p53x11"
        );
        // Exact tie-to-even cases:
        assert_eq!(
            parse_f("10.0p53x11")
                .rem(&parse_f("4.0p53x11"))
                .expect("tie even")
                .to_kore_string(),
            "2.0p53x11"
        );
        assert_eq!(
            parse_f("14.0p53x11")
                .rem(&parse_f("4.0p53x11"))
                .expect("tie odd")
                .to_kore_string(),
            "-2.0p53x11"
        );
        // Exact zero remainder preserves sign of lhs:
        assert_eq!(
            parse_f("-6.0p53x11")
                .rem(&parse_f("3.0p53x11"))
                .expect("neg zero rem")
                .to_kore_string(),
            "-0.0p53x11"
        );
        // Huge exponent gap o1-27-rem-nt:
        assert_eq!(
            parse_f("-709758026459396692144704585417164745265153994671198943140343737062336105007049401364347540801688981492203520.0p53x11")
                .rem(&parse_f("-0.000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005909106315382872211770892947194995234396079372677403946688544402789435326965492689606485555311967429808165799764333376616663098055378661046799332798685240417579627285568102066169343481663344301740575363880895456627730668883476247863153973461574589053775869631697983745275939028437055728126018630001954103081462932323120185174047946929931640625p53x11"))
                .expect("o1-27-rem-nt")
                .to_kore_string(),
            "0.0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018658786580541103194727779834753298849386514768317133957769969064961297443104264043870335074800739322380801391636432768230053394440487148236785747962431894423281646873615337988715023117806555699653973391852377802657019995687232688969279745963608119832297613500235898771174570712462763641713111952068031296203542979128542356193065643310546875p53x11"
        );
    }

    // ------------------------------------------------------------------------
    // R18FS-04: F4 rat2float probes
    // ------------------------------------------------------------------------
    #[test]
    fn r18fs_04_f4_rat2float_probes() {
        let f64_fmt = FloatFormat::F64;
        assert_eq!(
            ExactFloat::from_small_rational(
                &SmallInt::parse_radix("27021597764222979", 10).expect("num"),
                &SmallInt::from(3_i64),
                f64_fmt,
            )
            .expect("F4-r2f-tie-even")
            .to_kore_string(),
            "9007199254740992.0p53x11"
        );
        assert_eq!(
            ExactFloat::from_small_rational(
                &SmallInt::parse_radix("27958145362221390125131641749", 10).expect("num"),
                &SmallInt::parse_radix("4578783864303225471", 10).expect("den"),
                f64_fmt,
            )
            .expect("F4-r2f-nearest")
            .to_kore_string(),
            "6106019893.226802825927734375p53x11"
        );
        // Huge 2^100000 rational:
        let big = SmallInt::ONE
            .shl(&SmallInt::from(100_000_i64))
            .expect("2^100000");
        assert_eq!(
            ExactFloat::from_small_rational(&big, &big.add(&SmallInt::ONE), f64_fmt)
                .expect("2^100000 / (2^100000 + 1)")
                .to_kore_string(),
            "1.0p53x11"
        );
    }

    // ------------------------------------------------------------------------
    // R18FS-05: F5 transcendental probes + all trans-1.tsv & trans-7.tsv bad rows
    // ------------------------------------------------------------------------
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies all F5 and trans-1/trans-7 libm-misrounded transcendental probes"
    )]
    fn r18fs_05_f5_transcendental_probes_all_bad_rows() {
        // F5-exp (t1-exp-1-bad):
        assert_eq!(
            parse_f("-0.00236702941559716224795284489346158807165920734405517578125p53x11")
                .exp()
                .expect("F5-exp")
                .to_kore_string(),
            "0.99763576978949408680108490443672053515911102294921875p53x11"
        );
        // t1-exp-1-good (huge exp):
        assert_eq!(
            parse_f("486.40723171212584929889999330043792724609375p53x11")
                .exp()
                .expect("t1-exp-1-good")
                .to_kore_string(),
            "17537863695528510967305469176153691806912781861426183610282450628691946821518343224187523048156584396854571752578694293442196629572661349756941839936127633979164202495775956302378040202997153989991679151696773120.0p53x11"
        );
        // t1-sin-1-bad, t1-sin-2-bad, F5-sin (t1-sin-3-bad):
        for (x, expected) in [
            (
                "76209.1410973427700810134410858154296875p53x11",
                "0.376954988908707544492671104308101348578929901123046875p53x11",
            ),
            (
                "-75804.20387890448910184204578399658203125p53x11",
                "0.65542139986964464970498056572978384792804718017578125p53x11",
            ),
            (
                "-0.81887593747890508044662283282377757132053375244140625p53x11",
                "-0.73037850869079756765955835362547077238559722900390625p53x11",
            ),
        ] {
            assert_eq!(parse_f(x).sin().expect("sin").to_kore_string(), expected);
        }
        // F5-cos (t1-cos-1-bad) & t1-cos-2-bad:
        for (x, expected) in [
            (
                "25.0644340135053624862848664633929729461669921875p53x11",
                "0.99766796913367083998736006833496503531932830810546875p53x11",
            ),
            (
                "15200.396305527188815176486968994140625p53x11",
                "0.1984231974981948976033407916474970988929271697998046875p53x11",
            ),
        ] {
            assert_eq!(parse_f(x).cos().expect("cos").to_kore_string(), expected);
        }
        // t1-tan-1-bad, F5-tan (t1-tan-2-bad), t1-tan-3-bad:
        for (x, expected) in [
            (
                "-68488.355531992725445888936519622802734375p53x11",
                "15.389675306055995207543674041517078876495361328125p53x11",
            ),
            (
                "-29465.11537882519769482314586639404296875p53x11",
                "-0.11842987802191183577260602532987832091748714447021484375p53x11",
            ),
            (
                "7014.56258877375512383878231048583984375p53x11",
                "-0.70460021948775597433467510199989192187786102294921875p53x11",
            ),
        ] {
            assert_eq!(parse_f(x).tan().expect("tan").to_kore_string(), expected);
        }
        // F5-asin (t1-asin-1-bad), t1-asin-2-bad, t1-asin-3-bad:
        for (x, expected) in [
            (
                "-0.144210987478472107969906801372417248785495758056640625p53x11",
                "-0.1447155788663882780564762242647702805697917938232421875p53x11",
            ),
            (
                "-0.1689728125235363531686516580521129071712493896484375p53x11",
                "-0.1697874026377520217945260583292110823094844818115234375p53x11",
            ),
            (
                "0.0436830215829196177867999040245194919407367706298828125p53x11",
                "0.0436969262294270854862787700767512433230876922607421875p53x11",
            ),
        ] {
            assert_eq!(parse_f(x).asin().expect("asin").to_kore_string(), expected);
        }
        // F5-acos (t1-acos-1-bad):
        assert_eq!(
            parse_f("0.97433646640974647112898310297168791294097900390625p53x11")
                .acos()
                .expect("F5-acos")
                .to_kore_string(),
            "0.227042113081976026922603750790585763752460479736328125p53x11"
        );
        // t7-atan-1-bad & F5-atan (t7-atan-2-bad):
        for (x, expected) in [
            (
                "-0.2033543874703841181084129630107781849801540374755859375p53x11",
                "-0.2006188419903372210928438335031387396156787872314453125p53x11",
            ),
            (
                "0.07147401982371544282290898308929172344505786895751953125p53x11",
                "0.07135268233184487163267561982138431631028652191162109375p53x11",
            ),
        ] {
            assert_eq!(parse_f(x).atan().expect("atan").to_kore_string(), expected);
        }
        // t7-atan2-1-bad & t7-atan2-2-bad:
        for (y, x, expected) in [
            (
                "-360.350886698744261593674309551715850830078125p53x11",
                "4525.134368452409034944139420986175537109375p53x11",
                "-0.07946549814211882611925119590523536317050457000732421875p53x11",
            ),
            (
                "-296659.654567763791419565677642822265625p53x11",
                "-95143.572457854184904135763645172119140625p53x11",
                "-1.8811488565714242771065300985355861485004425048828125p53x11",
            ),
        ] {
            assert_eq!(
                parse_f(y)
                    .atan2(&parse_f(x))
                    .expect("atan2")
                    .expect("same format")
                    .to_kore_string(),
                expected
            );
        }
        // t1-log-1-good (tiny positive log):
        assert_eq!(
            parse_f("0.00000000000000000000000000000018057872224392061617923046740560135353354668126601443807320627829990705311930267152296936128408333388506434857845306396484375p53x11")
                .log()
                .expect("t1-log-2-good")
                .to_kore_string(),
            "-70.7891412517941489568329416215419769287109375p53x11"
        );
    }

    // ------------------------------------------------------------------------
    // R18FS-08: F8 double-rounding probes + d0-add..d4-div
    // ------------------------------------------------------------------------
    #[test]
    fn r18fs_08_f8_and_dbl_zero_double_rounding_probes() {
        // d0-add / F8-add-p52x11:
        assert_eq!(
            parse_f("1.0p52x11")
                .add(&parse_f("0.0000000000000002498001805406602215953171253204345703125p52x11"))
                .expect("d0-add")
                .to_kore_string(),
            "1.000000000000000444089209850062616169452667236328125p52x11"
        );
        // d1-mul:
        assert_eq!(
            parse_f("1.675794043876938754777938811457715928554534912109375p52x11")
                .mul(&parse_f("0.4049787836181877320740341019700281322002410888671875p52x11"))
                .expect("d1-mul")
                .to_kore_string(),
            "0.6786610334838865110640426792087964713573455810546875p52x11"
        );
        // d2-sub:
        assert_eq!(
            parse_f("1.965322840780668212090631641331128776073455810546875p52x11")
                .sub(&parse_f("0.05721807692393966748856115600574412383139133453369140625p52x11"))
                .expect("d2-sub")
                .to_kore_string(),
            "1.908104763856728336435253368108533322811126708984375p52x11"
        );
        // d3-div:
        assert_eq!(
            parse_f("1.934944857488101188636164806666783988475799560546875p52x11")
                .div(&parse_f("0.0410484160251910756844750949312583543360233306884765625p52x11"))
                .expect("d3-div")
                .to_kore_string(),
            "47.1381126204880018804033170454204082489013671875p52x11"
        );
        // d4-div / F8-div-1-3-p52x11:
        assert_eq!(
            parse_f("1.0p52x11")
                .div(&parse_f("3.0p52x11"))
                .expect("F8-div-1-3-p52x11")
                .to_kore_string(),
            "0.33333333333333337034076748750521801412105560302734375p52x11"
        );
        // F8-i2f-p52x11 & F8-r2f-p52x11:
        let p52x11 = FloatFormat::new(52, 11).expect("p52x11");
        assert_eq!(
            ExactFloat::from_small_int(&SmallInt::from(18_014_398_509_481_989_i64), p52x11)
                .expect("F8-i2f-p52x11")
                .to_kore_string(),
            "18014398509481992.0p52x11"
        );
        assert_eq!(
            ExactFloat::from_small_rational(&SmallInt::ONE, &SmallInt::from(3_i64), p52x11)
                .expect("F8-r2f-p52x11")
                .to_kore_string(),
            "0.33333333333333337034076748750521801412105560302734375p52x11"
        );
        // F8-i2f-p24x8 & F8-r2f-p24x8:
        let f32_fmt = FloatFormat::F32;
        assert_eq!(
            ExactFloat::from_small_int(&SmallInt::from(18_014_399_583_223_809_i64), f32_fmt)
                .expect("F8-i2f-p24x8")
                .to_kore_string(),
            "18014400656965632.0p24x8"
        );
        assert_eq!(
            ExactFloat::from_small_rational(
                &SmallInt::from(18_014_399_583_223_809_i64),
                &SmallInt::ONE,
                f32_fmt,
            )
            .expect("F8-r2f-p24x8")
            .to_kore_string(),
            "18014400656965632.0p24x8"
        );
    }

    // ------------------------------------------------------------------------
    // F9 extended precision & j-pow-* probes
    // ------------------------------------------------------------------------
    #[test]
    fn f9_extended_and_j_pow_probes() {
        let p64x15 = FloatFormat::new(64, 15).expect("p64x15");
        assert_eq!(
            ExactFloat::from_small_int(
                &SmallInt::parse_radix("9223372036854775809", 10).expect("2^63+1"),
                p64x15,
            )
            .expect("F9-i2f-p64x15")
            .to_kore_string(),
            "9223372036854775809.0p64x15"
        );
        assert_eq!(
            parse_f("1.0p64x15")
                .add(&parse_f(
                    "0.000000000000000000108420217248550443400745280086994171142578125p64x15"
                ))
                .expect("F9-add-p64x15")
                .to_kore_string(),
            "1.000000000000000000108420217248550443400745280086994171142578125p64x15"
        );
        assert_ne!(
            parse_f("9223372036854775809.0p64x15")
                .partial_cmp_ieee(&parse_f("9223372036854775808.0p64x15")),
            Some(std::cmp::Ordering::Equal)
        );

        // j-pow-* probes:
        for (x, y, expected) in [
            ("3.0p53x11", "33.0p53x11", "5559060566555523.0p53x11"),
            ("208063.0p53x11", "3.0p53x11", "9007091372906047.0p53x11"),
            ("94906265.0p53x11", "2.0p53x11", "9007199136250225.0p53x11"),
            ("67108865.0p53x11", "2.0p53x11", "4503599761588225.0p53x11"),
            ("16.0p53x11", "0.75p53x11", "8.0p53x11"),
            ("4.0p53x11", "0.5p53x11", "2.0p53x11"),
            ("2.0p53x11", "1023.0p53x11", &ExactFloat::from_rational(false, num_bigint::BigUint::from(1_u32), num_bigint::BigUint::from(1_u32), 1023, FloatFormat::F64).to_kore_string()),
            ("0.5p53x11", "1074.0p53x11", &ExactFloat::min_value(FloatFormat::F64).expect("min f64").to_kore_string()),
            ("-3.0p53x11", "33.0p53x11", "-5559060566555523.0p53x11"),
            ("3.0f", "15.0f", "14348907.0p24x8"),
            ("1.5p5x3", "2.0p5x3", "2.25p5x3"),
            ("3.0p5x3", "3.0p5x3", "Infinityp5x3"),
            ("1.0p53x11", "1e300p53x11", "1.0p53x11"),
            ("2.0p53x11", "4.9e-324p53x11", "1.0p53x11"),
            ("2.0p53x11", "1e300p53x11", "Infinityp53x11"),
            ("0.5p53x11", "1e300p53x11", "0.0p53x11"),
            ("1.0000000000000002220446049250313080847263336181640625p53x11", "1.0p53x11", "1.0000000000000002220446049250313080847263336181640625p53x11"),
        ] {
            assert_eq!(
                parse_f(x)
                    .pow(&parse_f(y))
                    .expect("pow")
                    .expect("same format")
                    .to_kore_string(),
                expected,
                "pow({x}, {y})"
            );
        }
    }

    #[test]
    fn binary128_transcendentals_payne_hanek_and_near_one_cancellation() {
        // Binary128 (p113x15): exp(1.0), sin(1.0), cos(1.0), log(2.0), atan(1.0) = pi/4
        let f128 = FloatFormat::F128;
        let pi_q = parse_f("1.0p113x15").atan().expect("atan(1) in f128");
        let pi_from_atan = pi_q.mul(&parse_f("4.0p113x15")).expect("4*atan(1)");
        assert!(
            pi_from_atan
                .to_kore_string()
                .starts_with("3.141592653589793238462643383279502"),
            "f128 4*atan(1) = {}",
            pi_from_atan.to_kore_string()
        );
        let ln2_f128 = parse_f("2.0p113x15").log().expect("ln(2) in f128");
        assert!(
            ln2_f128
                .to_kore_string()
                .starts_with("0.693147180559945309417232121458176"),
            "f128 ln(2) = {}",
            ln2_f128.to_kore_string()
        );
        // exp(ln(2)) rounds back to 2.0 in f128:
        assert_eq!(
            ln2_f128.exp().expect("exp(ln2)").to_kore_string(),
            "2.0p113x15"
        );
        // sin(1) and cos(1) in binary128 match exact 34-digit references, and |sin^2 + cos^2 - 1| <= 1 ulp:
        let s1 = parse_f("1.0p113x15").sin().expect("sin(1) f128");
        let c1 = parse_f("1.0p113x15").cos().expect("cos(1) f128");
        assert!(
            s1.to_kore_string()
                .starts_with("0.841470984807896506652502321630298"),
            "f128 sin(1) = {}",
            s1.to_kore_string()
        );
        assert!(
            c1.to_kore_string()
                .starts_with("0.540302305868139717400936607442976"),
            "f128 cos(1) = {}",
            c1.to_kore_string()
        );
        let sum = s1
            .mul(&s1)
            .expect("s^2")
            .add(&c1.mul(&c1).expect("c^2"))
            .expect("s^2+c^2");
        let diff = sum.sub(&ExactFloat::one(f128, false)).expect("diff").abs();
        let ulp_below_1 = ExactFloat::from_rational(
            false,
            num_bigint::BigUint::from(1_u32),
            num_bigint::BigUint::from(1_u32),
            -112,
            f128,
        );
        assert_ne!(diff.partial_cmp_ieee(&ulp_below_1), Some(std::cmp::Ordering::Greater));

        // Near-1 log(1 + 2^-52) without cancellation:
        // ln(1 + 2^-52) = 2^-52 - 2^-105 + 2^-156/3 < 2^-52 - 2^-106 (midpoint below 2^-52),
        // so the exact nearest binary64 datum is 2^-52 - 2^-105 (NOT 2^-52)!
        let eps_plus = parse_f("1.0000000000000002220446049250313080847263336181640625p53x11");
        let ln_eps = eps_plus.log().expect("log(1 + 2^-52)");
        assert_eq!(
            ln_eps.to_kore_string(),
            "0.000000000000000222044604925031283432823045461545143383482334912930322712298902843031100928783416748046875p53x11"
        );
        // Payne-Hanek huge argument sin(1e20) in binary64:
        let sin_1e20 = parse_f("100000000000000000000.0p53x11")
            .sin()
            .expect("sin(1e20)");
        // Exact reference: sin(10^20) = -0.645251285265780794...
        assert_eq!(
            sin_1e20.to_kore_string(),
            "-0.6452512852657807940204293117858469486236572265625p53x11"
        );
        // Box corner p16384x17 maxValue/minValue:
        let corner = FloatFormat::new(16_384, 17).expect("p16384x17");
        let max_c = ExactFloat::max_value(corner).expect("maxValue p16384x17");
        let min_c = ExactFloat::min_value(corner).expect("minValue p16384x17");
        assert_eq!(max_c.exponent(), Some(SmallInt::from(65_535_i64)));
        assert_eq!(min_c.exponent(), Some(SmallInt::from(-65_534_i64)));
    }

    #[test]
    fn host_box_refusals_return_host_refused() {
        let too_wide = FloatFormat::new(16_385, 11).expect("p16385x11");
        assert!(ExactFloat::max_value(too_wide).is_err());
        assert!(ExactFloat::parse("1.0p16385x11").is_err());
        assert!(ExactFloat::parse("1.0p53x18").is_err());
        // Transcendental above 1024 precision refuses cleanly:
        let big_t = parse_f("1.5p2048x15");
        assert!(big_t.sin().is_err());
        assert!(big_t.exp().is_err());
        assert!(big_t.log().is_err());
        // Exact arithmetic at p2048x15 still succeeds:
        assert_eq!(
            big_t.add(&big_t).expect("add p2048x15").to_kore_string(),
            "3.0p2048x15"
        );
    }

    #[test]
    #[ignore = "verifies external float-string TSV conformance tables when KAYO_FLOAT_TSV_DIR is set"]
    #[expect(
        clippy::too_many_lines,
        reason = "drives all seven float-string TSV conformance tables in a single corpus check"
    )]
    #[expect(clippy::disallowed_methods, reason = "leaf crate without kayo-process; test corpus location")]
    fn verify_external_float_tsv_corpus_rows() {
        let Ok(base) = std::env::var("KAYO_FLOAT_TSV_DIR") else {
            return;
        };
        let mut checked = 0_usize;

        // 1. dbl.tsv
        let dbl = std::fs::read_to_string(format!("{base}/dbl.tsv")).expect("dbl.tsv");
        for line in dbl.lines().filter(|l| !l.is_empty()) {
            let c: Vec<&str> = line.split('\t').collect();
            let (name, op, a, b, expected) = (c[0], c[1], parse_f(c[2]), parse_f(c[3]), c[4]);
            let got = match op {
                "add" => a.add(&b),
                "sub" => a.sub(&b),
                "mul" => a.mul(&b),
                "div" => a.div(&b),
                _ => panic!("unexpected op {op}"),
            }
            .expect("same fmt");
            assert_eq!(got.to_kore_string(), expected, "dbl {name}");
            checked += 1;
        }

        // 2. trans-1.tsv & trans-7.tsv
        for file in ["trans-1.tsv", "trans-7.tsv"] {
            let txt = std::fs::read_to_string(format!("{base}/{file}")).expect(file);
            for line in txt.lines().filter(|l| !l.is_empty()) {
                let c: Vec<&str> = line.split('\t').collect();
                let (name, op, a_str, b_str, kind, expected) = (c[0], c[1], c[2], c[3], c[4], c[5]);
                if kind != "num" {
                    continue;
                }
                let a = parse_f(a_str);
                let got = match op {
                    "exp" => a.exp().expect(name),
                    "log" => a.log().expect(name),
                    "sin" => a.sin().expect(name),
                    "cos" => a.cos().expect(name),
                    "tan" => a.tan().expect(name),
                    "asin" => a.asin().expect(name),
                    "acos" => a.acos().expect(name),
                    "atan" => a.atan().expect(name),
                    "atan2" => a
                        .atan2(&parse_f(b_str))
                        .expect(name)
                        .expect("same fmt"),
                    _ => panic!("unexpected trans op {op}"),
                };
                assert_eq!(got.to_kore_string(), expected, "{file} {name}");
                checked += 1;
            }
        }

        // 3. rootgrid.tsv
        let rg = std::fs::read_to_string(format!("{base}/rootgrid.tsv")).expect("rootgrid.tsv");
        for line in rg.lines().filter(|l| !l.is_empty()) {
            let c: Vec<&str> = line.split('\t').collect();
            let (name, a_str, deg_str, kind, expected) = (c[0], c[2], c[3], c[4], c[5]);
            if kind != "num" {
                continue;
            }
            let deg = SmallInt::parse_radix(deg_str, 10).expect("deg");
            let got = parse_f(a_str).root(&deg).expect(name);
            assert_eq!(got.to_kore_string(), expected, "rootgrid {name}");
            checked += 1;
        }

        // 4. arith-1.tsv & arith2-3.tsv
        for file in ["arith-1.tsv", "arith2-3.tsv"] {
            let txt = std::fs::read_to_string(format!("{base}/{file}")).expect(file);
            for line in txt.lines().filter(|l| !l.is_empty()) {
                let c: Vec<&str> = line.split('\t').collect();
                let (name, op, a, b, kind, expected) =
                    (c[0], c[1], parse_f(c[2]), parse_f(c[3]), c[4], c[5]);
                let got = match op {
                    "add" => a.add(&b),
                    "sub" => a.sub(&b),
                    "mul" => a.mul(&b),
                    "div" => a.div(&b),
                    _ => panic!("unexpected arith op {op}"),
                }
                .expect("same fmt");
                match kind {
                    "num" => assert_eq!(got.to_kore_string(), expected, "{file} {name}"),
                    "inf" => assert!(got.is_infinite() && !got.is_sign_negative(), "{file} {name}"),
                    "-inf" => assert!(got.is_infinite() && got.is_sign_negative(), "{file} {name}"),
                    "zero" => assert!(got.is_zero(), "{file} {name}"),
                    _ => continue,
                }
                checked += 1;
            }
        }

        // 5. ops-1.tsv
        let ops = std::fs::read_to_string(format!("{base}/ops-1.tsv")).expect("ops-1.tsv");
        for line in ops.lines().filter(|l| !l.is_empty()) {
            let c: Vec<&str> = line.split('\t').collect();
            let (name, op, a_str, b_str, kind, expected) = (c[0], c[1], c[2], c[3], c[4], c[5]);
            if !kind.starts_with("num") {
                continue;
            }
            let got = match op {
                "root" => {
                    let deg = SmallInt::parse_radix(b_str, 10).expect("deg");
                    parse_f(a_str).root(&deg).expect(name)
                }
                "rem" => parse_f(a_str).rem(&parse_f(b_str)).expect(name),
                "r2f" => {
                    let n = SmallInt::parse_radix(a_str, 10).expect("num");
                    let d = SmallInt::parse_radix(b_str, 10).expect("den");
                    let fmt = FloatFormat::new(
                        c[6].parse::<u32>().expect("p"),
                        c[7].parse::<u32>().expect("e"),
                    )
                    .expect("fmt");
                    ExactFloat::from_small_rational(&n, &d, fmt).expect(name)
                }
                "i2f" => {
                    let n = SmallInt::parse_radix(a_str, 10).expect("int");
                    let fmt = FloatFormat::new(
                        c[6].parse::<u32>().expect("p"),
                        c[7].parse::<u32>().expect("e"),
                    )
                    .expect("fmt");
                    ExactFloat::from_small_int(&n, fmt).expect(name)
                }
                "round" => {
                    let fmt = FloatFormat::new(
                        c[6].parse::<u32>().expect("p"),
                        c[7].parse::<u32>().expect("e"),
                    )
                    .expect("fmt");
                    parse_f(a_str).round_to(fmt).expect(name)
                }
                "floor" => parse_f(a_str).floor(),
                "ceil" => parse_f(a_str).ceil(),
                "trunc" => parse_f(a_str).trunc(),
                _ => panic!("unexpected ops op {op}"),
            };
            assert_eq!(got.to_kore_string(), expected, "ops-1 {name}");
            checked += 1;
        }
        assert!(checked >= 900, "expected >= 900 checked TSV rows, got {checked}");
    }

    #[test]
    fn floor_ceil_trunc_preserve_signed_zero_at_half_and_min_subnormal() {
        for (p, e) in [(53_u32, 11_u32), (24, 8), (52, 11), (64, 15)] {
            let fmt = FloatFormat::new(p, e).expect("valid format");
            let suf = format!("p{p}x{e}");
            let pos_half = parse_f(&format!("0.5{suf}"));
            let neg_half = parse_f(&format!("-0.5{suf}"));
            let pos_min = ExactFloat::min_value(fmt).expect("min_value");
            let neg_min = pos_min.neg();
            let pos_zero = ExactFloat::zero(fmt, false);
            let neg_zero = ExactFloat::zero(fmt, true);

            let assert_zero = |got: ExactFloat, expected_neg: bool, label: &str| {
                assert_eq!(
                    got.kind,
                    super::ExactFloatKind::Zero {
                        negative: expected_neg
                    },
                    "{label}: expected signed zero (negative={expected_neg})"
                );
                assert_eq!(got.is_sign_negative(), expected_neg, "{label}: sign bit");
                let expected_str = if expected_neg {
                    format!("-0.0{suf}")
                } else {
                    format!("0.0{suf}")
                };
                assert_eq!(got.to_kore_string(), expected_str, "{label}: spelling");
            };
            let assert_one = |got: ExactFloat, expected_neg: bool, label: &str| {
                assert_eq!(got.is_sign_negative(), expected_neg, "{label}: sign bit");
                let expected_str = if expected_neg {
                    format!("-1.0{suf}")
                } else {
                    format!("1.0{suf}")
                };
                assert_eq!(got.to_kore_string(), expected_str, "{label}: spelling");
            };

            // floor: round toward -Infinity
            assert_zero(pos_half.floor(), false, &format!("floor(+0.5) {suf}"));
            assert_one(neg_half.floor(), true, &format!("floor(-0.5) {suf}"));
            assert_zero(pos_min.floor(), false, &format!("floor(+min_sub) {suf}"));
            assert_one(neg_min.floor(), true, &format!("floor(-min_sub) {suf}"));
            assert_zero(pos_zero.floor(), false, &format!("floor(+0.0) {suf}"));
            assert_zero(neg_zero.floor(), true, &format!("floor(-0.0) {suf}"));

            // ceil: round toward +Infinity
            assert_one(pos_half.ceil(), false, &format!("ceil(+0.5) {suf}"));
            assert_zero(neg_half.ceil(), true, &format!("ceil(-0.5) {suf}"));
            assert_one(pos_min.ceil(), false, &format!("ceil(+min_sub) {suf}"));
            assert_zero(neg_min.ceil(), true, &format!("ceil(-min_sub) {suf}"));
            assert_zero(pos_zero.ceil(), false, &format!("ceil(+0.0) {suf}"));
            assert_zero(neg_zero.ceil(), true, &format!("ceil(-0.0) {suf}"));

            // trunc: round toward zero
            assert_zero(pos_half.trunc(), false, &format!("trunc(+0.5) {suf}"));
            assert_zero(neg_half.trunc(), true, &format!("trunc(-0.5) {suf}"));
            assert_zero(pos_min.trunc(), false, &format!("trunc(+min_sub) {suf}"));
            assert_zero(neg_min.trunc(), true, &format!("trunc(-min_sub) {suf}"));
            assert_zero(pos_zero.trunc(), false, &format!("trunc(+0.0) {suf}"));
            assert_zero(neg_zero.trunc(), true, &format!("trunc(-0.0) {suf}"));
        }
    }

    #[test]
    fn round_underflow_to_zero_preserves_operand_sign() {
        let f32_fmt = FloatFormat::new(24, 8).expect("p24x8");
        let pos_tiny = ExactFloat::parse("1e-100p53x11")
            .expect("parse pos tiny")
            .expect("pos tiny in box");
        let neg_tiny = ExactFloat::parse("-1e-100p53x11")
            .expect("parse neg tiny")
            .expect("neg tiny in box");

        let pos_zero = pos_tiny.round_to(f32_fmt).expect("round pos tiny");
        let neg_zero = neg_tiny.round_to(f32_fmt).expect("round neg tiny");

        assert!(matches!(
            pos_zero.kind,
            super::ExactFloatKind::Zero { negative: false }
        ));
        assert!(!pos_zero.is_sign_negative());
        assert_eq!(pos_zero.to_kore_string(), "0.0p24x8");

        assert!(matches!(
            neg_zero.kind,
            super::ExactFloatKind::Zero { negative: true }
        ));
        assert!(neg_zero.is_sign_negative());
        assert_eq!(neg_zero.to_kore_string(), "-0.0p24x8");
    }

    #[test]
    fn negative_base_odd_exponent_ziv_pow_succeeds_with_negative_sign() {
        // Hits Ziv path (exponent 5001 * 53 bits > MAX_DIRECT_POW_BITS) with negative base and
        // odd integer exponent; previously failed with HostRefused due to inverted sign hint.
        let base = ExactFloat::parse("-1.0001p53x11")
            .expect("parse base")
            .expect("base");
        let exp = ExactFloat::parse("5001.0p53x11")
            .expect("parse exp")
            .expect("exp");
        let got = base
            .pow(&exp)
            .expect("pow must not HostRefused")
            .expect("pow finite");
        assert!(got.is_sign_negative(), "(-1.0001)^5001 must be negative");
        let pos_base = ExactFloat::parse("1.0001p53x11")
            .expect("parse pos base")
            .expect("pos base");
        let pos_got = pos_base
            .pow(&exp)
            .expect("pos pow")
            .expect("pos pow finite");
        assert_eq!(got, pos_got.neg());
    }

    #[test]
    fn exact_mpfr_formatting_across_f32_f64_f128_without_truncation() {
        let f128_one_third = ExactFloat::from_small_rational(
            &SmallInt::ONE,
            &SmallInt::from(3_i64),
            FloatFormat::F128,
        )
        .expect("1/3 in F128");
        let sci = f128_one_third.format_mpfr("%Re").expect("F128 %Re");
        assert!(
            sci.starts_with("3.333333333333333333333333333333333"),
            "F128 %Re must preserve >33 digits without f64 truncation, got {sci}"
        );
        let hex = ExactFloat::parse("1.5p53x11")
            .expect("1.5")
            .expect("1.5")
            .format_mpfr("%Ra")
            .expect("1.5 %Ra");
        assert_eq!(hex, "0x1.8p+0");
        let neg_hex = ExactFloat::parse("-0.25p53x11")
            .expect("-0.25")
            .expect("-0.25")
            .format_mpfr("%RA")
            .expect("-0.25 %RA");
        assert_eq!(neg_hex, "-0X1P-2");
    }

    #[test]
    fn ieee_f32_f64_bits_round_trip_and_differential_multi_format_checks() {
        for bits in [
            0x0000_0000_u32,
            0x8000_0000,
            0x0000_0001,
            0x007F_FFFF,
            0x0080_0000,
            0x3F80_0000,
            0xBF80_0000,
            0x7F7F_FFFF,
            0x7F80_0000,
            0xFF80_0000,
            0x7FC0_0000,
        ] {
            let ef = ExactFloat::from_f32_bits(bits);
            assert_eq!(ef.to_f32_bits(), bits, "f32 bits 0x{bits:08x}");
            let reparsed = ExactFloat::parse(&ef.to_kore_string())
                .expect("reparse f32")
                .expect("reparse f32 some");
            assert_eq!(reparsed.to_f32_bits(), bits, "f32 kore round-trip 0x{bits:08x}");
        }
        // Non-canonical NaN bit patterns canonicalize to quiet NaN 0x7fc0_0000.
        assert_eq!(ExactFloat::from_f32_bits(0x7FC0_0001).to_f32_bits(), 0x7FC0_0000);
        assert_eq!(ExactFloat::from_f32_bits(0xFFFF_FFFF).to_f32_bits(), 0x7FC0_0000);

        for bits in [
            0x0000_0000_0000_0000_u64,
            0x8000_0000_0000_0000,
            0x0000_0000_0000_0001,
            0x000F_FFFF_FFFF_FFFF,
            0x0010_0000_0000_0000,
            0x3FF0_0000_0000_0000,
            0xBFF0_0000_0000_0000,
            0x7FEF_FFFF_FFFF_FFFF,
            0x7FF0_0000_0000_0000,
            0xFFF0_0000_0000_0000,
            0x7FF8_0000_0000_0000,
        ] {
            let ef = ExactFloat::from_f64_bits(bits);
            assert_eq!(ef.to_f64_bits(), bits, "f64 bits 0x{bits:016x}");
        }
        assert_eq!(
            ExactFloat::from_f64_bits(0xFFF8_0000_0000_0001).to_f64_bits(),
            0x7FF8_0000_0000_0000
        );

        // Multi-format round-trip & algebraic consistency across arbitrary (p, e) formats.
        for (p, e) in [(2_u32, 2_u32), (5, 3), (11, 5), (24, 8), (52, 11), (64, 15), (113, 15), (200, 15)] {
            let fmt = FloatFormat::new(p, e).expect("valid format");
            let a = ExactFloat::from_small_rational(&SmallInt::from(7_i64), &SmallInt::from(3_i64), fmt)
                .expect("7/3");
            let b = ExactFloat::from_small_rational(&SmallInt::from(5_i64), &SmallInt::from(11_i64), fmt)
                .expect("5/11");
            let sum = a.add(&b).expect("add");
            let reparsed = ExactFloat::parse(&sum.to_kore_string())
                .expect("reparse")
                .expect("reparse some");
            assert_eq!(sum, reparsed, "format p{p}x{e} KORE round-trip");
            assert_eq!(a.add(&b), b.add(&a), "format p{p}x{e} add commutativity");
            assert_eq!(a.mul(&b), b.mul(&a), "format p{p}x{e} mul commutativity");
        }
    }
}
