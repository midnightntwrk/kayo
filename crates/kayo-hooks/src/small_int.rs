//! Zero-allocation-for-small-values arbitrary-precision integers for K `INT.*` arithmetic.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::mem::size_of;
use std::ops::{Add, BitAnd, BitOr, BitXor, Mul, Neg, Not, Sub};

use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::HookError;

/// Default bit-length ceiling for exponentiation and left-shift results (`2^24` bits), matching
/// `k-rust`'s `MAX_INT_RESULT_BITS`.
pub const MAX_INT_RESULT_BITS: u64 = 1 << 24;

/// Arbitrary-precision integer stored inline for `i64` values and heap-boxed otherwise.
#[derive(Clone, Debug)]
pub enum SmallInt {
    /// Machine-width integer stored inline without heap allocation.
    Inline(i64),
    /// Arbitrary-precision integer outside `i64::MIN..=i64::MAX`.
    Big(Box<BigInt>),
}

const _: () = assert!(size_of::<SmallInt>() <= 16);

impl SmallInt {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self::Inline(0);

    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self::Inline(1);

    /// Negative one (`-1`).
    pub const NEG_ONE: Self = Self::Inline(-1);

    /// Creates an inline `SmallInt` from an `i64`.
    #[must_use]
    pub const fn from_i64(value: i64) -> Self {
        Self::Inline(value)
    }

    /// Creates a normalized `SmallInt` from a `BigInt`, demoting to `Inline` when it fits `i64`.
    #[must_use]
    pub fn from_bigint(value: BigInt) -> Self {
        match value.to_i64() {
            Some(small) => Self::Inline(small),
            None => Self::Big(Box::new(value)),
        }
    }

    /// Converts this integer to the nearest IEEE binary64 `f64` (infinity on overflow).
    #[must_use]
    pub fn to_f64(&self) -> f64 {
        match self {
            #[expect(clippy::cast_precision_loss, reason = "explicit integer-to-f64 conversion")]
            Self::Inline(n) => *n as f64,
            Self::Big(b) => b.to_f64().unwrap_or_else(|| {
                if b.is_negative() {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                }
            }),
        }
    }

    /// Truncates a finite IEEE binary64 `f64` toward zero into an exact [`SmallInt`], returning
    /// `None` for `NaN` or `±Infinity`.
    #[must_use]
    pub fn from_f64_trunc(value: f64) -> Option<Self> {
        if !value.is_finite() {
            return None;
        }
        let trunc = value.trunc();
        if trunc == 0.0 {
            return Some(Self::ZERO);
        }
        let bits = trunc.to_bits();
        let negative = (bits >> 63) != 0;
        let exp_bits = i32::try_from((bits >> 52) & 0x7FF).ok()?;
        let frac = bits & 0x000F_FFFF_FFFF_FFFF;
        let (mantissa, exp) = if exp_bits == 0 {
            (frac, -1022 - 52)
        } else {
            (frac | (1_u64 << 52), exp_bits - 1023 - 52)
        };
        let mut mag = BigInt::from(mantissa);
        if exp > 0 {
            mag <<= usize::try_from(exp).ok()?;
        } else if exp < 0 {
            mag >>= usize::try_from(-exp).ok()?;
        }
        if negative {
            mag = -mag;
        }
        Some(Self::from_bigint(mag))
    }

    /// Normalizes `self` so any `Big` value that fits in `i64` becomes `Inline`.
    #[must_use]
    pub fn normalize(self) -> Self {
        match self {
            Self::Inline(n) => Self::Inline(n),
            Self::Big(b) => match b.to_i64() {
                Some(n) => Self::Inline(n),
                None => Self::Big(b),
            },
        }
    }

    /// Returns `true` when this value is stored inline.
    #[must_use]
    pub const fn is_inline(&self) -> bool {
        matches!(self, Self::Inline(_))
    }

    /// Returns the value as an `i64` if representable.
    #[must_use]
    pub fn to_i64(&self) -> Option<i64> {
        match self {
            Self::Inline(n) => Some(*n),
            Self::Big(b) => b.to_i64(),
        }
    }

    /// Returns the value as a `u64` if non-negative and representable.
    #[must_use]
    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Self::Inline(n) => u64::try_from(*n).ok(),
            Self::Big(b) => b.to_u64(),
        }
    }

    /// Returns the value as a `u32` if non-negative and representable.
    #[must_use]
    pub fn to_u32(&self) -> Option<u32> {
        match self {
            Self::Inline(n) => u32::try_from(*n).ok(),
            Self::Big(b) => b.to_u32(),
        }
    }

    /// Returns the value as a `u8` if in `0..=255`.
    #[must_use]
    pub fn to_u8(&self) -> Option<u8> {
        match self {
            Self::Inline(n) => u8::try_from(*n).ok(),
            Self::Big(b) => b.to_u8(),
        }
    }

    /// Returns the value as a `usize` if non-negative and representable.
    #[must_use]
    pub fn to_usize(&self) -> Option<usize> {
        match self {
            Self::Inline(n) => usize::try_from(*n).ok(),
            Self::Big(b) => b.to_usize(),
        }
    }

    /// Converts this value into an owned `BigInt`.
    #[must_use]
    pub fn to_bigint(&self) -> BigInt {
        match self {
            Self::Inline(n) => BigInt::from(*n),
            Self::Big(b) => (**b).clone(),
        }
    }

    /// Returns `true` if the value equals zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        match self {
            Self::Inline(n) => *n == 0,
            Self::Big(b) => b.is_zero(),
        }
    }

    /// Returns `true` if the value is strictly negative.
    #[must_use]
    pub fn is_negative(&self) -> bool {
        match self {
            Self::Inline(n) => *n < 0,
            Self::Big(b) => b.sign() == Sign::Minus,
        }
    }

    /// Returns `true` if the value is strictly positive.
    #[must_use]
    pub fn is_positive(&self) -> bool {
        match self {
            Self::Inline(n) => *n > 0,
            Self::Big(b) => b.sign() == Sign::Plus,
        }
    }

    /// Returns the number of bits in the unsigned magnitude (`0` for zero).
    #[must_use]
    pub fn bit_len(&self) -> u64 {
        match self {
            Self::Inline(n) => u64::from(64 - n.unsigned_abs().leading_zeros()),
            Self::Big(b) => b.bits(),
        }
    }

    /// Exact K `INT.add`.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs)
            && let Some(sum) = a.checked_add(*b)
        {
            return Self::Inline(sum);
        }
        Self::from_bigint(self.to_bigint() + rhs.to_bigint())
    }

    /// Exact K `INT.sub`.
    #[must_use]
    pub fn sub(&self, rhs: &Self) -> Self {
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs)
            && let Some(diff) = a.checked_sub(*b)
        {
            return Self::Inline(diff);
        }
        Self::from_bigint(self.to_bigint() - rhs.to_bigint())
    }

    /// Exact K `INT.mul`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs)
            && let Some(prod) = a.checked_mul(*b)
        {
            return Self::Inline(prod);
        }
        Self::from_bigint(self.to_bigint() * rhs.to_bigint())
    }

    /// Exact integer negation.
    #[must_use]
    pub fn negate(&self) -> Self {
        if let Self::Inline(a) = self
            && let Some(neg) = a.checked_neg()
        {
            return Self::Inline(neg);
        }
        Self::from_bigint(-self.to_bigint())
    }

    /// Exact K `INT.abs`.
    #[must_use]
    pub fn abs(&self) -> Self {
        if let Self::Inline(a) = self
            && let Some(abs) = a.checked_abs()
        {
            return Self::Inline(abs);
        }
        Self::from_bigint(self.to_bigint().abs())
    }

    /// Exact K `INT.min`.
    #[must_use]
    pub fn min(&self, rhs: &Self) -> Self {
        if self <= rhs {
            self.clone().normalize()
        } else {
            rhs.clone().normalize()
        }
    }

    /// Exact K `INT.max`.
    #[must_use]
    pub fn max(&self, rhs: &Self) -> Self {
        if self >= rhs {
            self.clone().normalize()
        } else {
            rhs.clone().normalize()
        }
    }

    /// Exact K `INT.tdiv` (division truncated toward zero).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DivisionByZero`] when `rhs` is zero.
    pub fn tdiv(&self, rhs: &Self) -> Result<Self, HookError> {
        if rhs.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs)
            && let Some(q) = a.checked_div(*b)
        {
            return Ok(Self::Inline(q));
        }
        Ok(Self::from_bigint(self.to_bigint() / rhs.to_bigint()))
    }

    /// Exact K `INT.tmod` (remainder paired with truncated division, sign matching dividend).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DivisionByZero`] when `rhs` is zero.
    pub fn tmod(&self, rhs: &Self) -> Result<Self, HookError> {
        if rhs.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs) {
            if let Some(r) = a.checked_rem(*b) {
                return Ok(Self::Inline(r));
            }
            // `i64::MIN % -1 == 0`.
            return Ok(Self::ZERO);
        }
        Ok(Self::from_bigint(self.to_bigint() % rhs.to_bigint()))
    }

    /// Exact K `INT.ediv` (Euclidean division where `0 <= a emod b < |b|`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DivisionByZero`] when `rhs` is zero.
    pub fn ediv(&self, rhs: &Self) -> Result<Self, HookError> {
        if rhs.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs)
            && let Some(q) = a.checked_div_euclid(*b)
        {
            return Ok(Self::Inline(q));
        }
        let a = self.to_bigint();
        let b = rhs.to_bigint();
        let r = euclidean_rem_bigint(&a, &b);
        Ok(Self::from_bigint((a - r) / b))
    }

    /// Exact K `INT.emod` (Euclidean remainder, always non-negative when `rhs != 0`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DivisionByZero`] when `rhs` is zero.
    pub fn emod(&self, rhs: &Self) -> Result<Self, HookError> {
        if rhs.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs) {
            if let Some(r) = a.checked_rem_euclid(*b) {
                return Ok(Self::Inline(r));
            }
            // `i64::MIN.rem_euclid(-1) == 0`.
            return Ok(Self::ZERO);
        }
        let a = self.to_bigint();
        let b = rhs.to_bigint();
        Ok(Self::from_bigint(euclidean_rem_bigint(&a, &b)))
    }

    /// Exact K `INT.pow` (`self ^Int exp`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] for negative exponents and
    /// [`HookError::ResultTooLarge`] when the result bit length exceeds `MAX_INT_RESULT_BITS`
    /// (relative to operand sizes).
    pub fn pow(&self, exp: &Self) -> Result<Self, HookError> {
        if exp.is_negative() {
            return Err(HookError::DomainError(format!(
                "INT.pow undefined for negative exponent {exp}"
            )));
        }
        if *self == Self::ONE {
            return Ok(Self::ONE);
        }
        if *self == Self::NEG_ONE {
            let odd = match exp {
                Self::Inline(e) => (e & 1) == 1,
                Self::Big(e) => e.bit(0),
            };
            return Ok(if odd { Self::NEG_ONE } else { Self::ONE });
        }
        if exp.is_zero() {
            return Ok(Self::ONE);
        }
        if self.is_zero() {
            return Ok(Self::ZERO);
        }

        let limit = result_size_limit(
            MAX_INT_RESULT_BITS,
            self.bit_len().saturating_add(exp.bit_len()),
        );
        let Some(mut remaining) = exp.to_u64() else {
            return Err(HookError::ResultTooLarge {
                detail: format!("INT.pow result exceeds {limit} bits"),
            });
        };

        let mut base = self.to_bigint();
        let base_bits = base.magnitude().bits();
        let min_bits = (base_bits.saturating_sub(1))
            .checked_mul(remaining)
            .and_then(|v| v.checked_add(1));
        if min_bits.is_none_or(|bits| bits > limit) {
            return Err(HookError::ResultTooLarge {
                detail: format!("INT.pow result exceeds {limit} bits"),
            });
        }

        let mut result = BigInt::one();
        while remaining != 0 {
            if remaining & 1 == 1 {
                result *= &base;
                if result.bits() > limit {
                    return Err(HookError::ResultTooLarge {
                        detail: format!("INT.pow result exceeds {limit} bits"),
                    });
                }
            }
            remaining >>= 1;
            if remaining != 0 {
                base = &base * &base;
                if base.bits() > limit {
                    return Err(HookError::ResultTooLarge {
                        detail: format!("INT.pow result exceeds {limit} bits"),
                    });
                }
            }
        }
        Ok(Self::from_bigint(result))
    }

    /// Exact K `INT.powmod`, matching `(self ^Int exp) %Int modulus` (truncating remainder).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DivisionByZero`] when `modulus` is zero and
    /// [`HookError::DomainError`] when `exp` is negative.
    pub fn powmod(&self, exp: &Self, modulus: &Self) -> Result<Self, HookError> {
        if modulus.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        if exp.is_negative() {
            return Err(HookError::DomainError(format!(
                "INT.powmod undefined for negative exponent {exp}"
            )));
        }
        let modulus_big = modulus.to_bigint();
        let exp_big = exp.to_bigint();
        let mut base = self.to_bigint() % &modulus_big;
        let mut result = BigInt::one();
        let bits = exp_big.bits();
        for bit_index in 0..bits {
            if exp_big.bit(bit_index) {
                result = (result * &base) % &modulus_big;
            }
            if bit_index + 1 < bits {
                base = (&base * &base) % &modulus_big;
            }
        }
        Ok(Self::from_bigint(result % &modulus_big))
    }

    /// Exact K `INT.and` (infinite two's-complement bitwise AND).
    #[must_use]
    pub fn bit_and(&self, rhs: &Self) -> Self {
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs) {
            return Self::Inline(a & b);
        }
        Self::from_bigint(self.to_bigint() & rhs.to_bigint())
    }

    /// Exact K `INT.or` (infinite two's-complement bitwise OR).
    #[must_use]
    pub fn bit_or(&self, rhs: &Self) -> Self {
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs) {
            return Self::Inline(a | b);
        }
        Self::from_bigint(self.to_bigint() | rhs.to_bigint())
    }

    /// Exact K `INT.xor` (infinite two's-complement bitwise XOR).
    #[must_use]
    pub fn bit_xor(&self, rhs: &Self) -> Self {
        if let (Self::Inline(a), Self::Inline(b)) = (self, rhs) {
            return Self::Inline(a ^ b);
        }
        Self::from_bigint(self.to_bigint() ^ rhs.to_bigint())
    }

    /// Exact K `INT.not` (`~Int x == -x - 1`).
    #[must_use]
    pub fn bit_not(&self) -> Self {
        if let Self::Inline(a) = self {
            return Self::Inline(!a);
        }
        Self::from_bigint(!self.to_bigint())
    }

    /// Exact K `INT.shl` (`self <<Int amount`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] for negative shift amounts and
    /// [`HookError::ResultTooLarge`] when the shifted result exceeds `MAX_INT_RESULT_BITS`.
    pub fn shl(&self, amount: &Self) -> Result<Self, HookError> {
        if amount.is_negative() {
            return Err(HookError::DomainError(format!(
                "INT.shl undefined for negative shift {amount}"
            )));
        }
        if self.is_zero() {
            return Ok(Self::ZERO);
        }
        let limit = result_size_limit(
            MAX_INT_RESULT_BITS,
            self.bit_len().saturating_add(amount.bit_len()),
        );
        let Some(shift) = amount.to_usize() else {
            return Err(HookError::ResultTooLarge {
                detail: format!("INT.shl shift {amount} exceeds {limit} bits"),
            });
        };
        let shift_u64 = u64::try_from(shift).unwrap_or(u64::MAX);
        if shift_u64
            .checked_add(self.bit_len())
            .is_none_or(|bits| bits > limit)
        {
            return Err(HookError::ResultTooLarge {
                detail: format!("INT.shl result exceeds {limit} bits"),
            });
        }
        Ok(Self::from_bigint(self.to_bigint() << shift))
    }

    /// Exact K `INT.shr` (arithmetic right shift: `floor(self / 2^amount)`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] for negative shift amounts.
    pub fn shr(&self, amount: &Self) -> Result<Self, HookError> {
        if amount.is_negative() {
            return Err(HookError::DomainError(format!(
                "INT.shr undefined for negative shift {amount}"
            )));
        }
        if let Self::Inline(a) = self {
            return match amount.to_u32() {
                Some(shift) if shift < 64 => Ok(Self::Inline(a >> shift)),
                _ => Ok(if *a < 0 { Self::NEG_ONE } else { Self::ZERO }),
            };
        }
        match amount.to_usize() {
            Some(shift) => Ok(Self::from_bigint(self.to_bigint() >> shift)),
            None => Ok(if self.is_negative() {
                Self::NEG_ONE
            } else {
                Self::ZERO
            }),
        }
    }

    /// Exact K `INT.log2` (`floor(log2(self))` for `self > 0`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] when `self <= 0`.
    pub fn log2(&self) -> Result<Self, HookError> {
        if !self.is_positive() {
            return Err(HookError::DomainError(format!(
                "INT.log2 undefined for non-positive integer {self}"
            )));
        }
        match self {
            Self::Inline(n) => Ok(Self::Inline(i64::from(63 - n.leading_zeros()))),
            Self::Big(b) => Ok(Self::from_bigint(BigInt::from(b.bits() - 1))),
        }
    }

    /// Exact K `INT.bitRange` (unsigned `length`-bit slice starting at bit `index`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] when `index < 0` or `length < 0`, and
    /// [`HookError::ResultTooLarge`] when a negative value requires more bits than allowed.
    pub fn bit_range(&self, index: &Self, length: &Self) -> Result<Self, HookError> {
        if index.is_negative() || length.is_negative() {
            return Err(HookError::DomainError(
                "INT.bitRange requires non-negative index and length".into(),
            ));
        }
        let shifted = self.shr(index)?;
        let range = length.to_u64().unwrap_or(u64::MAX);
        if !shifted.is_negative() && shifted.bit_len() <= range {
            return Ok(shifted);
        }
        let limit = result_size_limit(
            MAX_INT_RESULT_BITS,
            self.bit_len()
                .saturating_add(index.bit_len())
                .saturating_add(length.bit_len()),
        );
        let Some(width) = usize::try_from(range)
            .ok()
            .filter(|_| !shifted.is_negative() || range <= limit)
        else {
            return Err(HookError::ResultTooLarge {
                detail: format!("INT.bitRange width exceeds {limit} bits"),
            });
        };
        let mask = (BigInt::one() << width) - 1_u8;
        Ok(Self::from_bigint(shifted.to_bigint() & mask))
    }

    /// Exact K `INT.signExtendBitRange` (signed `length`-bit slice starting at bit `index`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] when `index < 0` or `length < 1`.
    pub fn sign_extend_bit_range(&self, index: &Self, length: &Self) -> Result<Self, HookError> {
        if index.is_negative() || !length.is_positive() {
            return Err(HookError::DomainError(
                "INT.signExtendBitRange requires index >= 0 and length >= 1".into(),
            ));
        }
        let shifted = self.shr(index)?.to_bigint();
        let Some(width) = length.to_usize() else {
            return Ok(Self::from_bigint(shifted));
        };
        if u64::try_from(width).is_ok_and(|w| shifted.bits() < w) {
            return Ok(Self::from_bigint(shifted));
        }
        let half = BigInt::one() << (width - 1);
        let modulus = BigInt::one() << width;
        let unsigned = shifted & (&modulus - 1_u8);
        if unsigned >= half {
            Ok(Self::from_bigint(unsigned - modulus))
        } else {
            Ok(Self::from_bigint(unsigned))
        }
    }

    /// Parses an integer in `radix` (`2..=36`) using Reference-K syntax: optional `+`/`-`
    /// sign followed by one or more valid ASCII digits of `radix` (no `_` separators or spaces).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] when `radix` is outside `2..=36` or `text` is not a
    /// valid signed digit sequence in `radix`.
    pub fn parse_radix(text: &str, radix: u32) -> Result<Self, HookError> {
        if !(2..=36).contains(&radix) {
            return Err(HookError::DomainError(format!(
                "radix {radix} is outside 2..=36"
            )));
        }
        let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
        if digits.is_empty() || !digits.chars().all(|ch| ch.is_digit(radix)) {
            return Err(HookError::DomainError(format!(
                "invalid base-{radix} integer literal `{text}`"
            )));
        }
        if let Ok(small) = i64::from_str_radix(text, radix) {
            return Ok(Self::Inline(small));
        }
        let parsed = BigInt::parse_bytes(text.as_bytes(), radix).ok_or_else(|| {
            HookError::DomainError(format!("invalid base-{radix} integer literal `{text}`"))
        })?;
        Ok(Self::from_bigint(parsed))
    }

    /// Formats this integer in `radix` (`2..=36`) with lowercase digits and a leading `-` if
    /// negative, matching Reference-K `STRING.base2string`.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] when `radix` is outside `2..=36`.
    pub fn to_radix_string(&self, radix: u32) -> Result<String, HookError> {
        if !(2..=36).contains(&radix) {
            return Err(HookError::DomainError(format!(
                "radix {radix} is outside 2..=36"
            )));
        }
        if let Self::Inline(n) = self
            && radix == 10
        {
            return Ok(n.to_string());
        }
        Ok(self.to_bigint().to_str_radix(radix))
    }
}

const fn result_size_limit(floor: u64, argument_bits: u64) -> u64 {
    let relative = argument_bits.saturating_mul(2);
    if relative > floor { relative } else { floor }
}

fn euclidean_rem_bigint(left: &BigInt, right: &BigInt) -> BigInt {
    let modulus = right.abs();
    let remainder = left % &modulus;
    if remainder.sign() == Sign::Minus {
        remainder + modulus
    } else {
        remainder
    }
}

impl Default for SmallInt {
    fn default() -> Self {
        Self::ZERO
    }
}

impl PartialEq for SmallInt {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Inline(a), Self::Inline(b)) => a == b,
            (Self::Big(a), Self::Big(b)) => a == b,
            (Self::Inline(a), Self::Big(b)) | (Self::Big(b), Self::Inline(a)) => {
                b.to_i64() == Some(*a)
            }
        }
    }
}

impl Eq for SmallInt {}

impl PartialOrd for SmallInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SmallInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Inline(a), Self::Inline(b)) => a.cmp(b),
            (Self::Big(a), Self::Big(b)) => a.cmp(b),
            (Self::Inline(a), Self::Big(b)) => match b.to_i64() {
                Some(bv) => a.cmp(&bv),
                None if b.sign() == Sign::Minus => Ordering::Greater,
                None => Ordering::Less,
            },
            (Self::Big(a), Self::Inline(b)) => match a.to_i64() {
                Some(av) => av.cmp(b),
                None if a.sign() == Sign::Minus => Ordering::Less,
                None => Ordering::Greater,
            },
        }
    }
}

impl Hash for SmallInt {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if let Some(small) = self.to_i64() {
            0_u8.hash(state);
            small.hash(state);
        } else {
            1_u8.hash(state);
            if let Self::Big(b) = self {
                b.hash(state);
            }
        }
    }
}

impl fmt::Display for SmallInt {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Inline(n) => write!(formatter, "{n}"),
            Self::Big(b) => write!(formatter, "{b}"),
        }
    }
}

impl Serialize for SmallInt {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.to_string())
    }
}

impl<'de> Deserialize<'de> for SmallInt {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        Self::parse_radix(&text, 10).map_err(serde::de::Error::custom)
    }
}

impl From<i64> for SmallInt {
    fn from(value: i64) -> Self {
        Self::Inline(value)
    }
}

impl From<i32> for SmallInt {
    fn from(value: i32) -> Self {
        Self::Inline(i64::from(value))
    }
}

impl From<u32> for SmallInt {
    fn from(value: u32) -> Self {
        Self::Inline(i64::from(value))
    }
}

impl From<u64> for SmallInt {
    fn from(value: u64) -> Self {
        match i64::try_from(value) {
            Ok(small) => Self::Inline(small),
            Err(_) => Self::Big(Box::new(BigInt::from(value))),
        }
    }
}

impl From<usize> for SmallInt {
    fn from(value: usize) -> Self {
        match i64::try_from(value) {
            Ok(small) => Self::Inline(small),
            Err(_) => Self::Big(Box::new(BigInt::from(value))),
        }
    }
}

impl From<BigInt> for SmallInt {
    fn from(value: BigInt) -> Self {
        Self::from_bigint(value)
    }
}

impl Add for &SmallInt {
    type Output = SmallInt;

    fn add(self, rhs: Self) -> SmallInt {
        SmallInt::add(self, rhs)
    }
}

impl Add for SmallInt {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        Self::add(&self, &rhs)
    }
}

impl Sub for &SmallInt {
    type Output = SmallInt;

    fn sub(self, rhs: Self) -> SmallInt {
        SmallInt::sub(self, rhs)
    }
}

impl Sub for SmallInt {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        Self::sub(&self, &rhs)
    }
}

impl Mul for &SmallInt {
    type Output = SmallInt;

    fn mul(self, rhs: Self) -> SmallInt {
        SmallInt::mul(self, rhs)
    }
}

impl Mul for SmallInt {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        Self::mul(&self, &rhs)
    }
}

impl Neg for &SmallInt {
    type Output = SmallInt;

    fn neg(self) -> SmallInt {
        self.negate()
    }
}

impl Neg for SmallInt {
    type Output = Self;

    fn neg(self) -> Self {
        self.negate()
    }
}

impl BitAnd for &SmallInt {
    type Output = SmallInt;

    fn bitand(self, rhs: Self) -> SmallInt {
        self.bit_and(rhs)
    }
}

impl BitOr for &SmallInt {
    type Output = SmallInt;

    fn bitor(self, rhs: Self) -> SmallInt {
        self.bit_or(rhs)
    }
}

impl BitXor for &SmallInt {
    type Output = SmallInt;

    fn bitxor(self, rhs: Self) -> SmallInt {
        self.bit_xor(rhs)
    }
}

impl Not for &SmallInt {
    type Output = SmallInt;

    fn not(self) -> SmallInt {
        self.bit_not()
    }
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};
    use std::mem::size_of;

    use num_bigint::BigInt;

    use super::SmallInt;
    use crate::HookError;

    fn hash_of(value: &SmallInt) -> u64 {
        let mut hasher = DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    }

    #[test]
    fn small_int_fits_in_sixteen_bytes() {
        assert!(size_of::<SmallInt>() <= 16);
    }

    #[test]
    fn overflow_promotes_to_big_and_demotes_back_to_inline() {
        let max = SmallInt::from(i64::MAX);
        let one = SmallInt::ONE;
        let overflowed = max.add(&one);
        assert!(matches!(overflowed, SmallInt::Big(_)));
        assert_eq!(overflowed.to_string(), "9223372036854775808");

        let demoted = overflowed.sub(&one);
        assert_eq!(demoted, SmallInt::Inline(i64::MAX));
        assert!(demoted.is_inline());

        let min = SmallInt::from(i64::MIN);
        let negated_min = min.negate();
        assert!(matches!(negated_min, SmallInt::Big(_)));
        assert_eq!(negated_min.to_string(), "9223372036854775808");
        assert_eq!(min.abs(), negated_min);
    }

    #[test]
    fn unnormalized_big_equals_and_hashes_like_inline() {
        let inline = SmallInt::Inline(42);
        let unnormalized = SmallInt::Big(Box::new(BigInt::from(42)));
        assert_eq!(inline, unnormalized);
        assert_eq!(inline.cmp(&unnormalized), Ordering::Equal);
        assert_eq!(hash_of(&inline), hash_of(&unnormalized));
    }

    #[test]
    fn truncated_vs_euclidean_division_across_all_sign_quadrants() {
        let cases = [
            (7_i64, 3_i64, 2_i64, 1_i64, 2_i64, 1_i64),
            (7, -3, -2, 1, -2, 1),
            (-7, 3, -2, -1, -3, 2),
            (-7, -3, 2, -1, 3, 2),
        ];
        for (a, b, exp_tdiv, exp_tmod, exp_ediv, exp_emod) in cases {
            let lhs = SmallInt::from(a);
            let rhs = SmallInt::from(b);
            let tq = lhs.tdiv(&rhs).expect("nonzero divisor");
            let tr = lhs.tmod(&rhs).expect("nonzero divisor");
            let eq = lhs.ediv(&rhs).expect("nonzero divisor");
            let er = lhs.emod(&rhs).expect("nonzero divisor");

            assert_eq!(tq, SmallInt::from(exp_tdiv));
            assert_eq!(tr, SmallInt::from(exp_tmod));
            assert_eq!(eq, SmallInt::from(exp_ediv));
            assert_eq!(er, SmallInt::from(exp_emod));
            assert!(!er.is_negative());
            assert!(er < rhs.abs());
            assert_eq!(rhs.mul(&tq).add(&tr), lhs);
            assert_eq!(rhs.mul(&eq).add(&er), lhs);
        }

        // Edge case: i64::MIN / -1 promotes cleanly to Big, remainder is 0.
        let min = SmallInt::from(i64::MIN);
        let neg_one = SmallInt::NEG_ONE;
        assert_eq!(
            min.tdiv(&neg_one).expect("nonzero divisor").to_string(),
            "9223372036854775808"
        );
        assert_eq!(min.tmod(&neg_one).expect("nonzero divisor"), SmallInt::ZERO);
        assert_eq!(
            min.ediv(&neg_one).expect("nonzero divisor").to_string(),
            "9223372036854775808"
        );
        assert_eq!(min.emod(&neg_one).expect("nonzero divisor"), SmallInt::ZERO);
    }

    #[test]
    fn division_by_zero_returns_typed_error() {
        let five = SmallInt::from(5);
        assert_eq!(five.tdiv(&SmallInt::ZERO), Err(HookError::DivisionByZero));
        assert_eq!(five.tmod(&SmallInt::ZERO), Err(HookError::DivisionByZero));
        assert_eq!(five.ediv(&SmallInt::ZERO), Err(HookError::DivisionByZero));
        assert_eq!(five.emod(&SmallInt::ZERO), Err(HookError::DivisionByZero));
        assert_eq!(
            five.powmod(&SmallInt::from(2), &SmallInt::ZERO),
            Err(HookError::DivisionByZero)
        );
    }

    #[test]
    fn pow_powmod_shifts_bitwise_and_log2() {
        assert_eq!(
            SmallInt::ZERO.pow(&SmallInt::ZERO).expect("0^0 == 1"),
            SmallInt::ONE
        );
        assert_eq!(
            SmallInt::from(2).pow(&SmallInt::from(100)).expect("2^100"),
            SmallInt::parse_radix("1267650600228229401496703205376", 10).expect("valid decimal")
        );
        assert!(matches!(
            SmallInt::from(2).pow(&SmallInt::NEG_ONE),
            Err(HookError::DomainError(_))
        ));

        // Reference-K powmod uses truncating remainder: (-2)^3 %Int 5 == -3.
        assert_eq!(
            SmallInt::from(-2)
                .powmod(&SmallInt::from(3), &SmallInt::from(5))
                .expect("powmod"),
            SmallInt::from(-3)
        );
        assert_eq!(
            SmallInt::from(2)
                .powmod(&SmallInt::ZERO, &SmallInt::ONE)
                .expect("powmod mod 1"),
            SmallInt::ZERO
        );

        assert_eq!(
            SmallInt::from(5).bit_and(&SmallInt::from(3)),
            SmallInt::from(1)
        );
        assert_eq!(
            SmallInt::from(5).bit_or(&SmallInt::from(2)),
            SmallInt::from(7)
        );
        assert_eq!(
            SmallInt::from(5).bit_xor(&SmallInt::from(3)),
            SmallInt::from(6)
        );
        assert_eq!(SmallInt::from(5).bit_not(), SmallInt::from(-6));
        assert_eq!(
            SmallInt::from(1).shl(&SmallInt::from(70)).expect("shl 70"),
            SmallInt::from(2).pow(&SmallInt::from(70)).expect("2^70")
        );
        assert_eq!(
            SmallInt::from(-1).shr(&SmallInt::from(100)).expect("shr -1"),
            SmallInt::NEG_ONE
        );
        assert!(matches!(
            SmallInt::from(1).shl(&SmallInt::NEG_ONE),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            SmallInt::from(1).shr(&SmallInt::NEG_ONE),
            Err(HookError::DomainError(_))
        ));

        assert_eq!(SmallInt::ONE.log2().expect("log2(1)"), SmallInt::ZERO);
        assert_eq!(
            SmallInt::from(1024).log2().expect("log2(1024)"),
            SmallInt::from(10)
        );
        assert!(matches!(
            SmallInt::ZERO.log2(),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            SmallInt::NEG_ONE.log2(),
            Err(HookError::DomainError(_))
        ));
    }

    #[test]
    fn parse_and_format_radix_follow_k_syntax() {
        assert_eq!(
            SmallInt::parse_radix("+007", 10).expect("leading sign/zeros"),
            SmallInt::from(7)
        );
        assert_eq!(
            SmallInt::parse_radix("-ff", 16).expect("negative hex"),
            SmallInt::from(-255)
        );
        assert_eq!(
            SmallInt::from(-5).to_radix_string(2).expect("base 2"),
            "-101"
        );
        assert_eq!(
            SmallInt::from(255).to_radix_string(16).expect("base 16"),
            "ff"
        );
        // Underscores and empty strings are rejected by K syntax.
        assert!(matches!(
            SmallInt::parse_radix("1_000", 10),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            SmallInt::parse_radix("", 10),
            Err(HookError::DomainError(_))
        ));
        assert!(matches!(
            SmallInt::parse_radix("10", 37),
            Err(HookError::DomainError(_))
        ));
    }

    #[test]
    fn bigint_float_conversions_preserve_large_magnitudes() {
        let huge = SmallInt::from(2).pow(&SmallInt::from(80)).expect("2^80");
        let f = huge.to_f64();
        assert!(f.is_finite() && f > 1e24);
        assert_eq!(SmallInt::from_f64_trunc(f), Some(huge));
        assert_eq!(SmallInt::from_f64_trunc(-3.9), Some(SmallInt::from(-3)));
        assert_eq!(SmallInt::from_f64_trunc(f64::NAN), None);
        assert_eq!(SmallInt::from_f64_trunc(f64::INFINITY), None);
    }
}
