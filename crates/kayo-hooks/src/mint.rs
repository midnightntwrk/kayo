//! Pure arbitrary-width machine integer (`MINT.*`) arithmetic over [`SmallInt`] and `BigInt`.

use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::{HookError, SmallInt};

/// Largest executable `MInt` bitwidth (kore-in-lean `KoreLean.Builtin.MInt.maxWidth`).
///
/// A wider sort has no executable width, so no [`MIntValue`] of it is ever built.
pub const MAX_MINT_WIDTH: u32 = 65_536;

/// Fixed-width unsigned-normalized machine integer (`0 <= unsigned < 2^width`, `width >= 1`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MIntValue {
    width: u32,
    unsigned: BigInt,
}

impl MIntValue {
    /// Constructs a machine integer of `width` bits from `value` modulo `2^width`.
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] if `width == 0`.
    pub fn from_int(width: u32, value: &SmallInt) -> Result<Self, HookError> {
        Self::from_bigint(width, value.to_bigint())
    }

    /// Constructs a machine integer of `width` bits from a `BigInt` modulo `2^width`.
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] if `width == 0`, or [`HookError::ResultTooLarge`] if
    /// `width > MAX_MINT_WIDTH`.
    pub fn from_bigint(width: u32, value: BigInt) -> Result<Self, HookError> {
        if width == 0 {
            return Err(HookError::DomainError(
                "MInt bitwidth must be at least 1".to_owned(),
            ));
        }
        if width > MAX_MINT_WIDTH {
            return Err(HookError::ResultTooLarge {
                detail: format!("MInt bitwidth {width} exceeds maximum {MAX_MINT_WIDTH}"),
            });
        }
        if !value.is_negative() && value.bits() <= u64::from(width) {
            return Ok(Self {
                width,
                unsigned: value,
            });
        }
        let modulus = BigInt::one() << width;
        let mut rem = value % &modulus;
        if rem.is_negative() {
            rem += &modulus;
        }
        Ok(Self {
            width,
            unsigned: rem,
        })
    }

    /// Parses a K `MInt` domain value literal (`<int>p<width>` or `<int>P<width>`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on malformed syntax or zero width, or
    /// [`HookError::ResultTooLarge`] if the width exceeds [`MAX_MINT_WIDTH`].
    pub fn parse_literal(token: &str) -> Result<Self, HookError> {
        let (val_str, width_str) = token.rsplit_once(['p', 'P']).ok_or_else(|| {
            HookError::DomainError(format!("invalid MInt literal `{token}`"))
        })?;
        let width = width_str.parse::<u32>().map_err(|_| {
            HookError::DomainError(format!("invalid MInt width in `{token}`"))
        })?;
        if width > MAX_MINT_WIDTH {
            return Err(HookError::ResultTooLarge {
                detail: format!("MInt bitwidth {width} exceeds maximum {MAX_MINT_WIDTH}"),
            });
        }
        if !val_str.is_empty()
            && val_str.bytes().all(|b| b.is_ascii_digit())
            && let Ok(raw) = val_str.parse::<u128>()
        {
            return Self::from_bigint(width, BigInt::from(raw));
        }
        let parsed = SmallInt::parse_radix(val_str, 10)?;
        Self::from_int(width, &parsed)
    }

    /// Formats this machine integer in canonical K spelling (`<unsigned>p<width>`).
    #[must_use]
    pub fn format_canonical(&self) -> String {
        format!("{}p{}", self.unsigned, self.width)
    }

    /// Returns the bitwidth of this machine integer.
    #[must_use]
    pub const fn width(&self) -> u32 {
        self.width
    }

    /// Returns the unsigned interpretation (`0 <= u < 2^width`).
    #[must_use]
    pub fn uvalue(&self) -> SmallInt {
        SmallInt::from_bigint(self.unsigned.clone())
    }

    /// Returns the two's-complement signed interpretation (`-2^(width-1) <= s < 2^(width-1)`).
    #[must_use]
    pub fn svalue(&self) -> SmallInt {
        let half = BigInt::one() << (self.width - 1);
        if self.unsigned >= half {
            let modulus = BigInt::one() << self.width;
            SmallInt::from_bigint(&self.unsigned - modulus)
        } else {
            SmallInt::from_bigint(self.unsigned.clone())
        }
    }

    /// Returns `true` when the sign bit is set.
    #[must_use]
    pub fn is_signed_negative(&self) -> bool {
        let half = BigInt::one() << (self.width - 1);
        self.unsigned >= half
    }

    fn require_same_width(&self, other: &Self) -> Result<(), HookError> {
        if self.width != other.width {
            return Err(HookError::DomainError(format!(
                "MInt width mismatch: {} vs {}",
                self.width, other.width
            )));
        }
        Ok(())
    }

    /// Wrapping addition (`MINT.add`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn add(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        Self::from_bigint(self.width, &self.unsigned + &other.unsigned)
    }

    /// Wrapping subtraction (`MINT.sub`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn sub(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        Self::from_bigint(self.width, &self.unsigned - &other.unsigned)
    }

    /// Wrapping multiplication (`MINT.mul`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn mul(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        Self::from_bigint(self.width, &self.unsigned * &other.unsigned)
    }

    /// Two's-complement negation (`MINT.neg`).
    #[must_use]
    pub fn neg(&self) -> Self {
        if self.unsigned.is_zero() {
            return self.clone();
        }
        let modulus = BigInt::one() << self.width;
        Self {
            width: self.width,
            unsigned: modulus - &self.unsigned,
        }
    }

    /// Bitwise NOT (`MINT.not`).
    #[must_use]
    pub fn bit_not(&self) -> Self {
        let mask = (BigInt::one() << self.width) - BigInt::one();
        Self {
            width: self.width,
            unsigned: mask - &self.unsigned,
        }
    }

    /// Bitwise AND (`MINT.and`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn bit_and(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        Ok(Self {
            width: self.width,
            unsigned: &self.unsigned & &other.unsigned,
        })
    }

    /// Bitwise OR (`MINT.or`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn bit_or(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        Ok(Self {
            width: self.width,
            unsigned: &self.unsigned | &other.unsigned,
        })
    }

    /// Bitwise XOR (`MINT.xor`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn bit_xor(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        Ok(Self {
            width: self.width,
            unsigned: &self.unsigned ^ &other.unsigned,
        })
    }

    /// Logical left shift (`MINT.shl`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn shl(&self, shift: &Self) -> Result<Self, HookError> {
        self.require_same_width(shift)?;
        let Some(amount) = shift.unsigned.to_u32() else {
            return Ok(Self {
                width: self.width,
                unsigned: BigInt::zero(),
            });
        };
        if amount >= self.width {
            return Ok(Self {
                width: self.width,
                unsigned: BigInt::zero(),
            });
        }
        Self::from_bigint(self.width, &self.unsigned << amount)
    }

    /// Logical right shift (`MINT.lshr`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn lshr(&self, shift: &Self) -> Result<Self, HookError> {
        self.require_same_width(shift)?;
        let Some(amount) = shift.unsigned.to_u32() else {
            return Ok(Self {
                width: self.width,
                unsigned: BigInt::zero(),
            });
        };
        if amount >= self.width {
            return Ok(Self {
                width: self.width,
                unsigned: BigInt::zero(),
            });
        }
        Ok(Self {
            width: self.width,
            unsigned: &self.unsigned >> amount,
        })
    }

    /// Arithmetic right shift (`MINT.ashr`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn ashr(&self, shift: &Self) -> Result<Self, HookError> {
        self.require_same_width(shift)?;
        let s = self.svalue().to_bigint();
        let Some(amount) = shift.unsigned.to_u32() else {
            return Self::from_bigint(
                self.width,
                if s.is_negative() {
                    BigInt::from(-1)
                } else {
                    BigInt::zero()
                },
            );
        };
        if amount >= self.width {
            return Self::from_bigint(
                self.width,
                if s.is_negative() {
                    BigInt::from(-1)
                } else {
                    BigInt::zero()
                },
            );
        }
        Self::from_bigint(self.width, s >> amount)
    }

    /// Unsigned division (`MINT.udiv`).
    ///
    /// # Errors
    /// Returns [`HookError::DivisionByZero`] if `other == 0`, or [`HookError::DomainError`] on
    /// width mismatch.
    pub fn udiv(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        if other.unsigned.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        Ok(Self {
            width: self.width,
            unsigned: &self.unsigned / &other.unsigned,
        })
    }

    /// Unsigned remainder (`MINT.urem`).
    ///
    /// # Errors
    /// Returns [`HookError::DivisionByZero`] if `other == 0`, or [`HookError::DomainError`] on
    /// width mismatch.
    pub fn urem(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        if other.unsigned.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        Ok(Self {
            width: self.width,
            unsigned: &self.unsigned % &other.unsigned,
        })
    }

    /// Signed truncating division (`MINT.sdiv`).
    ///
    /// # Errors
    /// Returns [`HookError::DivisionByZero`] if `other == 0`, or [`HookError::DomainError`] on
    /// width mismatch.
    pub fn sdiv(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        if other.unsigned.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        let lhs = self.svalue().to_bigint();
        let rhs = other.svalue().to_bigint();
        Self::from_bigint(self.width, lhs / rhs)
    }

    /// Signed truncating remainder (`MINT.srem`).
    ///
    /// # Errors
    /// Returns [`HookError::DivisionByZero`] if `other == 0`, or [`HookError::DomainError`] on
    /// width mismatch.
    pub fn srem(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        if other.unsigned.is_zero() {
            return Err(HookError::DivisionByZero);
        }
        let lhs = self.svalue().to_bigint();
        let rhs = other.svalue().to_bigint();
        Self::from_bigint(self.width, lhs % rhs)
    }

    /// Modular exponentiation (`MINT.pow`): `self ^ other mod 2^width`.
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] on width mismatch.
    pub fn pow(&self, other: &Self) -> Result<Self, HookError> {
        self.require_same_width(other)?;
        let modulus = BigInt::one() << self.width;
        let result = self.unsigned.modpow(&other.unsigned, &modulus);
        Self::from_bigint(self.width, result)
    }

    /// Truncates or zero-extends to `target_width` (`MINT.round`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] if `target_width == 0`.
    pub fn round(&self, target_width: u32) -> Result<Self, HookError> {
        Self::from_bigint(target_width, self.unsigned.clone())
    }

    /// Sign-extends (or truncates) to `target_width` (`MINT.sext`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] if `target_width == 0`.
    pub fn sext(&self, target_width: u32) -> Result<Self, HookError> {
        Self::from_bigint(target_width, self.svalue().to_bigint())
    }

    /// Converts to big-endian byte slice of `ceil(width / 8)` bytes (`MINT.MInt2bytes`).
    #[must_use]
    pub fn to_bytes_be(&self) -> Vec<u8> {
        let byte_len = usize::try_from(self.width.div_ceil(8)).unwrap_or(0);
        if byte_len == 0 {
            return Vec::new();
        }
        let (_, raw) = self.unsigned.to_bytes_be();
        if raw.len() >= byte_len {
            raw[raw.len() - byte_len..].to_vec()
        } else {
            let mut out = vec![0_u8; byte_len - raw.len()];
            out.extend_from_slice(&raw);
            out
        }
    }

    /// Converts big-endian bytes to an `MInt` of `width` bits (`MINT.bytes2MInt`).
    ///
    /// # Errors
    /// Returns [`HookError::DomainError`] if `width == 0`.
    pub fn from_bytes_be(width: u32, bytes: &[u8]) -> Result<Self, HookError> {
        let big = BigInt::from_bytes_be(Sign::Plus, bytes);
        Self::from_bigint(width, big)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mint_arithmetic_bitwise_shifts_and_conversions() {
        let a = MIntValue::parse_literal("250p8").expect("parse 250p8");
        let b = MIntValue::from_int(8, &SmallInt::from(10)).expect("from_int 10p8");
        assert_eq!(a.format_canonical(), "250p8");
        assert_eq!(a.uvalue(), SmallInt::from(250));
        assert_eq!(a.svalue(), SmallInt::from(-6));
        assert_eq!(a.add(&b).expect("add").format_canonical(), "4p8");
        assert_eq!(b.sub(&a).expect("sub").format_canonical(), "16p8");
        assert_eq!(a.mul(&b).expect("mul").format_canonical(), "196p8");
        assert_eq!(a.neg().format_canonical(), "6p8");
        assert_eq!(a.bit_not().format_canonical(), "5p8");
        assert_eq!(a.bit_and(&b).expect("and").format_canonical(), "10p8");
        assert_eq!(a.bit_or(&b).expect("or").format_canonical(), "250p8");
        assert_eq!(a.bit_xor(&b).expect("xor").format_canonical(), "240p8");

        let one = MIntValue::from_int(8, &SmallInt::ONE).expect("1p8");
        let two = MIntValue::from_int(8, &SmallInt::from(2)).expect("2p8");
        assert_eq!(
            b.shl(&two).expect("shl").format_canonical(),
            "40p8"
        );
        assert_eq!(
            a.lshr(&one).expect("lshr").format_canonical(),
            "125p8"
        );
        assert_eq!(
            a.ashr(&one).expect("ashr").format_canonical(),
            "253p8"
        );
        assert_eq!(
            a.udiv(&b).expect("udiv").format_canonical(),
            "25p8"
        );
        assert_eq!(
            a.urem(&b).expect("urem").format_canonical(),
            "0p8"
        );
        let neg_ten = MIntValue::from_int(8, &SmallInt::from(-10)).expect("-10p8");
        let three = MIntValue::from_int(8, &SmallInt::from(3)).expect("3p8");
        assert_eq!(neg_ten.sdiv(&three).expect("sdiv").svalue(), SmallInt::from(-3));
        assert_eq!(neg_ten.srem(&three).expect("srem").svalue(), SmallInt::from(-1));
        assert_eq!(
            three.pow(&three).expect("pow").format_canonical(),
            "27p8"
        );
        assert_eq!(a.round(4).expect("round").format_canonical(), "10p4");
        assert_eq!(a.sext(16).expect("sext").svalue(), SmallInt::from(-6));
        assert_eq!(a.to_bytes_be(), vec![250]);
        assert_eq!(
            MIntValue::from_bytes_be(16, &[0x01, 0x02])
                .expect("from_bytes_be")
                .uvalue(),
            SmallInt::from(258)
        );
    }

    #[test]
    fn mint_rejects_zero_width_and_div_by_zero() {
        assert!(MIntValue::from_int(0, &SmallInt::ZERO).is_err());
        let one = MIntValue::from_int(8, &SmallInt::ONE).expect("1p8");
        let zero = MIntValue::from_int(8, &SmallInt::ZERO).expect("0p8");
        assert!(matches!(one.udiv(&zero), Err(HookError::DivisionByZero)));
        assert!(matches!(one.sdiv(&zero), Err(HookError::DivisionByZero)));
        assert!(matches!(one.urem(&zero), Err(HookError::DivisionByZero)));
        assert!(matches!(one.srem(&zero), Err(HookError::DivisionByZero)));
    }

    #[test]
    fn mint_width_above_cap_is_refused_without_allocating() {
        assert!(matches!(
            MIntValue::parse_literal("1p4294967295"),
            Err(HookError::ResultTooLarge { .. })
        ));
        let over = format!("1p{}", MAX_MINT_WIDTH + 1);
        assert!(matches!(
            MIntValue::parse_literal(&over),
            Err(HookError::ResultTooLarge { .. })
        ));
        assert!(matches!(
            MIntValue::from_int(u32::MAX, &SmallInt::ONE),
            Err(HookError::ResultTooLarge { .. })
        ));
        let one = MIntValue::from_int(8, &SmallInt::ONE).expect("1p8");
        assert!(matches!(
            one.round(MAX_MINT_WIDTH + 1),
            Err(HookError::ResultTooLarge { .. })
        ));
        assert!(matches!(
            one.sext(u32::MAX),
            Err(HookError::ResultTooLarge { .. })
        ));
        assert!(matches!(
            MIntValue::from_bytes_be(u32::MAX, &[1]),
            Err(HookError::ResultTooLarge { .. })
        ));

        let max = MIntValue::parse_literal(&format!("1p{MAX_MINT_WIDTH}")).expect("max width");
        assert_eq!(max.width(), MAX_MINT_WIDTH);
        assert_eq!(max.neg().bit_not().uvalue(), SmallInt::ZERO);
    }
}
