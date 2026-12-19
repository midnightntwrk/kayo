//! Deterministic software IEEE-754 binary32 (`KayoF32`) and binary64 (`KayoF64`) arithmetic.
//!
//! Zero host `libm`, zero `f32`/`f64` hardware/compiler drift, `#![no_std]` clean, zero `unsafe`.
//!
//! - Rounding mode: IEEE-754 `roundNearestTiesToEven` (`RNE`).
//! - Canonical quiet NaN: `0x7fc0_0000` (`KayoF32`), `0x7ff8_0000_0000_0000` (`KayoF64`).
//! - Structural `Eq`/`Ord` (`Map`/`Set`/patterns): bitwise equality and IEEE-754 `totalOrder` on
//!   canonicalized bit patterns (`-Inf < -finite < -0.0 < +0.0 < +finite < +Inf < NaN`).
//! - IEEE comparisons: explicit `ieee_eq`/`ieee_lt`/`ieee_le`/`ieee_gt`/`ieee_ge` (`NaN` is
//!   unordered and returns `false`; `-0.0 == +0.0`).

use core::cmp::Ordering;
use core::fmt;
use core::ops::{Add, Div, Mul, Neg, Rem, Sub};

/// Deterministic IEEE-754 binary32 value stored as canonicalized 32-bit pattern.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct KayoF32(u32);

/// Deterministic IEEE-754 binary64 value stored as canonicalized 64-bit pattern.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct KayoF64(u64);

const F32_SIGN: u32 = 1 << 31;
const F32_EXP_MASK: u32 = 0x7F80_0000;
const F32_FRAC_MASK: u32 = 0x007F_FFFF;
const F32_PREC: u32 = 24;
const F32_EMAX: i32 = 127;

const F64_SIGN: u64 = 1 << 63;
const F64_EXP_MASK: u64 = 0x7FF0_0000_0000_0000;
const F64_FRAC_MASK: u64 = 0x000F_FFFF_FFFF_FFFF;
const F64_PREC: u32 = 53;
const F64_EMAX: i32 = 1023;

impl KayoF32 {
    /// Canonical quiet NaN bit pattern (`0x7fc0_0000`).
    pub const CANONICAL_NAN_BITS: u32 = 0x7FC0_0000;

    /// Canonical quiet `NaN`.
    pub const NAN: Self = Self(Self::CANONICAL_NAN_BITS);

    /// Positive zero (`+0.0`).
    pub const ZERO: Self = Self(0);

    /// Constructs a `KayoF32` from raw IEEE-754 bits, canonicalizing any NaN payload.
    #[must_use]
    pub const fn from_bits(bits: u32) -> Self {
        if (bits & F32_EXP_MASK) == F32_EXP_MASK && (bits & F32_FRAC_MASK) != 0 {
            Self(Self::CANONICAL_NAN_BITS)
        } else {
            Self(bits)
        }
    }

    /// Returns the canonicalized 32-bit IEEE-754 bit pattern.
    #[must_use]
    pub const fn to_bits(self) -> u32 {
        self.0
    }

    /// Returns `true` when `self` is `NaN`.
    #[must_use]
    pub const fn is_nan(self) -> bool {
        self.0 == Self::CANONICAL_NAN_BITS
    }

    /// Returns `true` when `self` is `+Infinity` or `-Infinity`.
    #[must_use]
    pub const fn is_infinite(self) -> bool {
        (self.0 & !F32_SIGN) == F32_EXP_MASK
    }

    /// Unsigned key inducing IEEE-754 `totalOrder` over canonicalized binary32 bit patterns.
    #[must_use]
    pub const fn total_order_key(self) -> u32 {
        if (self.0 & F32_SIGN) != 0 {
            !self.0
        } else {
            self.0 ^ F32_SIGN
        }
    }

    /// Negation (flips sign bit; canonical `NaN` remains canonical `NaN`).
    #[must_use]
    pub const fn ieee_neg(self) -> Self {
        if self.is_nan() {
            Self::NAN
        } else {
            Self(self.0 ^ F32_SIGN)
        }
    }

    /// Absolute value (clears sign bit; canonical `NaN` remains canonical `NaN`).
    #[must_use]
    pub const fn abs(self) -> Self {
        if self.is_nan() {
            Self::NAN
        } else {
            Self(self.0 & !F32_SIGN)
        }
    }

    /// IEEE-754 equality (`NaN != NaN`, `-0.0 == +0.0`).
    #[must_use]
    pub const fn ieee_eq(self, other: Self) -> bool {
        if self.is_nan() || other.is_nan() {
            return false;
        }
        if ((self.0 | other.0) & !F32_SIGN) == 0 {
            return true;
        }
        self.0 == other.0
    }

    /// IEEE-754 strict less-than (`NaN` returns `false`, `-0.0 < +0.0` is `false`).
    #[must_use]
    pub const fn ieee_lt(self, other: Self) -> bool {
        if self.is_nan() || other.is_nan() {
            return false;
        }
        if ((self.0 | other.0) & !F32_SIGN) == 0 {
            return false;
        }
        self.total_order_key() < other.total_order_key()
    }

    /// IEEE-754 less-than-or-equal.
    #[must_use]
    pub const fn ieee_le(self, other: Self) -> bool {
        self.ieee_lt(other) || self.ieee_eq(other)
    }

    /// IEEE-754 strict greater-than.
    #[must_use]
    pub const fn ieee_gt(self, other: Self) -> bool {
        other.ieee_lt(self)
    }

    /// IEEE-754 greater-than-or-equal.
    #[must_use]
    pub const fn ieee_ge(self, other: Self) -> bool {
        other.ieee_le(self)
    }

    /// Deterministic IEEE-754 `RNE` addition.
    #[must_use]
    pub fn ieee_add(self, other: Self) -> Self {
        let a = unpack(u64::from(self.0), F32_PREC, F32_EMAX);
        let b = unpack(u64::from(other.0), F32_PREC, F32_EMAX);
        Self(f32_bits_from_u64(ieee_add(a, b, F32_PREC, F32_EMAX)))
    }

    /// Deterministic IEEE-754 `RNE` subtraction.
    #[must_use]
    pub fn ieee_sub(self, other: Self) -> Self {
        self.ieee_add(other.ieee_neg())
    }

    /// Deterministic IEEE-754 `RNE` multiplication.
    #[must_use]
    pub fn ieee_mul(self, other: Self) -> Self {
        let a = unpack(u64::from(self.0), F32_PREC, F32_EMAX);
        let b = unpack(u64::from(other.0), F32_PREC, F32_EMAX);
        Self(f32_bits_from_u64(ieee_mul(a, b, F32_PREC, F32_EMAX)))
    }

    /// Deterministic IEEE-754 `RNE` division.
    #[must_use]
    pub fn ieee_div(self, other: Self) -> Self {
        let a = unpack(u64::from(self.0), F32_PREC, F32_EMAX);
        let b = unpack(u64::from(other.0), F32_PREC, F32_EMAX);
        Self(f32_bits_from_u64(ieee_div(a, b, F32_PREC, F32_EMAX)))
    }

    /// Deterministic IEEE-754 remainder (`x - n * y` with `n = roundNearestTiesToEven(x / y)`).
    #[must_use]
    pub fn ieee_rem(self, other: Self) -> Self {
        let a = unpack(u64::from(self.0), F32_PREC, F32_EMAX);
        let b = unpack(u64::from(other.0), F32_PREC, F32_EMAX);
        Self(f32_bits_from_u64(ieee_rem(a, b, F32_PREC, F32_EMAX)))
    }

    /// Deterministic IEEE-754 `RNE` square root.
    #[must_use]
    pub fn sqrt(self) -> Self {
        let a = unpack(u64::from(self.0), F32_PREC, F32_EMAX);
        Self(f32_bits_from_u64(ieee_sqrt(a, F32_PREC, F32_EMAX)))
    }

    /// Exact widening cast `F32 -> F64`.
    #[must_use]
    pub fn to_f64(self) -> KayoF64 {
        match unpack(u64::from(self.0), F32_PREC, F32_EMAX) {
            Unpacked::NaN => KayoF64::NAN,
            Unpacked::Inf(neg) => KayoF64::from_bits(pack_inf(neg, F64_PREC, F64_EMAX)),
            Unpacked::Zero(neg) => KayoF64::from_bits(pack_zero(neg, F64_PREC, F64_EMAX)),
            Unpacked::Finite { neg, sig, exp } => {
                KayoF64::from_bits(pack_ieee(neg, u128::from(sig), exp, false, F64_PREC, F64_EMAX))
            }
        }
    }
}

impl Add for KayoF32 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        self.ieee_add(rhs)
    }
}
impl Sub for KayoF32 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.ieee_sub(rhs)
    }
}
impl Mul for KayoF32 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.ieee_mul(rhs)
    }
}
impl Div for KayoF32 {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        self.ieee_div(rhs)
    }
}
impl Rem for KayoF32 {
    type Output = Self;
    fn rem(self, rhs: Self) -> Self {
        self.ieee_rem(rhs)
    }
}
impl Neg for KayoF32 {
    type Output = Self;
    fn neg(self) -> Self {
        self.ieee_neg()
    }
}

impl Ord for KayoF32 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.total_order_key().cmp(&other.total_order_key())
    }
}

impl PartialOrd for KayoF32 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for KayoF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "f32(0x{:08x})", self.0)
    }
}

impl fmt::Display for KayoF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "f32(0x{:08x})", self.0)
    }
}

impl KayoF64 {
    /// Canonical quiet NaN bit pattern (`0x7ff8_0000_0000_0000`).
    pub const CANONICAL_NAN_BITS: u64 = 0x7FF8_0000_0000_0000;

    /// Canonical quiet `NaN`.
    pub const NAN: Self = Self(Self::CANONICAL_NAN_BITS);

    /// Positive zero (`+0.0`).
    pub const ZERO: Self = Self(0);

    /// Constructs a `KayoF64` from raw IEEE-754 bits, canonicalizing any NaN payload.
    #[must_use]
    pub const fn from_bits(bits: u64) -> Self {
        if (bits & F64_EXP_MASK) == F64_EXP_MASK && (bits & F64_FRAC_MASK) != 0 {
            Self(Self::CANONICAL_NAN_BITS)
        } else {
            Self(bits)
        }
    }

    /// Returns the canonicalized 64-bit IEEE-754 bit pattern.
    #[must_use]
    pub const fn to_bits(self) -> u64 {
        self.0
    }

    /// Returns `true` when `self` is `NaN`.
    #[must_use]
    pub const fn is_nan(self) -> bool {
        self.0 == Self::CANONICAL_NAN_BITS
    }

    /// Returns `true` when `self` is `+Infinity` or `-Infinity`.
    #[must_use]
    pub const fn is_infinite(self) -> bool {
        (self.0 & !F64_SIGN) == F64_EXP_MASK
    }

    /// Unsigned key inducing IEEE-754 `totalOrder` over canonicalized binary64 bit patterns.
    #[must_use]
    pub const fn total_order_key(self) -> u64 {
        if (self.0 & F64_SIGN) != 0 {
            !self.0
        } else {
            self.0 ^ F64_SIGN
        }
    }

    /// Negation (flips sign bit; canonical `NaN` remains canonical `NaN`).
    #[must_use]
    pub const fn ieee_neg(self) -> Self {
        if self.is_nan() {
            Self::NAN
        } else {
            Self(self.0 ^ F64_SIGN)
        }
    }

    /// Absolute value (clears sign bit; canonical `NaN` remains canonical `NaN`).
    #[must_use]
    pub const fn abs(self) -> Self {
        if self.is_nan() {
            Self::NAN
        } else {
            Self(self.0 & !F64_SIGN)
        }
    }

    /// IEEE-754 equality (`NaN != NaN`, `-0.0 == +0.0`).
    #[must_use]
    pub const fn ieee_eq(self, other: Self) -> bool {
        if self.is_nan() || other.is_nan() {
            return false;
        }
        if ((self.0 | other.0) & !F64_SIGN) == 0 {
            return true;
        }
        self.0 == other.0
    }

    /// IEEE-754 strict less-than (`NaN` returns `false`, `-0.0 < +0.0` is `false`).
    #[must_use]
    pub const fn ieee_lt(self, other: Self) -> bool {
        if self.is_nan() || other.is_nan() {
            return false;
        }
        if ((self.0 | other.0) & !F64_SIGN) == 0 {
            return false;
        }
        self.total_order_key() < other.total_order_key()
    }

    /// IEEE-754 less-than-or-equal.
    #[must_use]
    pub const fn ieee_le(self, other: Self) -> bool {
        self.ieee_lt(other) || self.ieee_eq(other)
    }

    /// IEEE-754 strict greater-than.
    #[must_use]
    pub const fn ieee_gt(self, other: Self) -> bool {
        other.ieee_lt(self)
    }

    /// IEEE-754 greater-than-or-equal.
    #[must_use]
    pub const fn ieee_ge(self, other: Self) -> bool {
        other.ieee_le(self)
    }

    /// Deterministic IEEE-754 `RNE` addition.
    #[must_use]
    pub fn ieee_add(self, other: Self) -> Self {
        let a = unpack(self.0, F64_PREC, F64_EMAX);
        let b = unpack(other.0, F64_PREC, F64_EMAX);
        Self(ieee_add(a, b, F64_PREC, F64_EMAX))
    }

    /// Deterministic IEEE-754 `RNE` subtraction.
    #[must_use]
    pub fn ieee_sub(self, other: Self) -> Self {
        self.ieee_add(other.ieee_neg())
    }

    /// Deterministic IEEE-754 `RNE` multiplication.
    #[must_use]
    pub fn ieee_mul(self, other: Self) -> Self {
        let a = unpack(self.0, F64_PREC, F64_EMAX);
        let b = unpack(other.0, F64_PREC, F64_EMAX);
        Self(ieee_mul(a, b, F64_PREC, F64_EMAX))
    }

    /// Deterministic IEEE-754 `RNE` division.
    #[must_use]
    pub fn ieee_div(self, other: Self) -> Self {
        let a = unpack(self.0, F64_PREC, F64_EMAX);
        let b = unpack(other.0, F64_PREC, F64_EMAX);
        Self(ieee_div(a, b, F64_PREC, F64_EMAX))
    }

    /// Deterministic IEEE-754 remainder (`x - n * y` with `n = roundNearestTiesToEven(x / y)`).
    #[must_use]
    pub fn ieee_rem(self, other: Self) -> Self {
        let a = unpack(self.0, F64_PREC, F64_EMAX);
        let b = unpack(other.0, F64_PREC, F64_EMAX);
        Self(ieee_rem(a, b, F64_PREC, F64_EMAX))
    }

    /// Deterministic IEEE-754 `RNE` square root.
    #[must_use]
    pub fn sqrt(self) -> Self {
        let a = unpack(self.0, F64_PREC, F64_EMAX);
        Self(ieee_sqrt(a, F64_PREC, F64_EMAX))
    }

    /// Deterministic IEEE-754 `RNE` narrowing cast `F64 -> F32`.
    #[must_use]
    pub fn to_f32(self) -> KayoF32 {
        match unpack(self.0, F64_PREC, F64_EMAX) {
            Unpacked::NaN => KayoF32::NAN,
            Unpacked::Inf(neg) => KayoF32::from_bits(f32_bits_from_u64(pack_inf(
                neg, F32_PREC, F32_EMAX,
            ))),
            Unpacked::Zero(neg) => KayoF32::from_bits(f32_bits_from_u64(pack_zero(
                neg, F32_PREC, F32_EMAX,
            ))),
            Unpacked::Finite { neg, sig, exp } => KayoF32::from_bits(f32_bits_from_u64(
                pack_ieee(neg, u128::from(sig), exp, false, F32_PREC, F32_EMAX),
            )),
        }
    }
}

impl Add for KayoF64 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        self.ieee_add(rhs)
    }
}
impl Sub for KayoF64 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.ieee_sub(rhs)
    }
}
impl Mul for KayoF64 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.ieee_mul(rhs)
    }
}
impl Div for KayoF64 {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        self.ieee_div(rhs)
    }
}
impl Rem for KayoF64 {
    type Output = Self;
    fn rem(self, rhs: Self) -> Self {
        self.ieee_rem(rhs)
    }
}
impl Neg for KayoF64 {
    type Output = Self;
    fn neg(self) -> Self {
        self.ieee_neg()
    }
}

impl Ord for KayoF64 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.total_order_key().cmp(&other.total_order_key())
    }
}

impl PartialOrd for KayoF64 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for KayoF64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "f64(0x{:016x})", self.0)
    }
}

impl fmt::Display for KayoF64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "f64(0x{:016x})", self.0)
    }
}

#[derive(Clone, Copy)]
enum Unpacked {
    NaN,
    Inf(bool),
    Zero(bool),
    /// Value = `(-1)^neg * sig * 2^exp` with `sig > 0`.
    Finite { neg: bool, sig: u64, exp: i32 },
}

#[inline]
const fn f32_bits_from_u64(bits: u64) -> u32 {
    #[expect(clippy::cast_possible_truncation, reason = "IEEE binary32 payload fits in lower 32 bits")]
    {
        bits as u32
    }
}

#[inline]
const fn exp_bits_for(prec: u32) -> u32 {
    if prec == F32_PREC { 8 } else { 11 }
}

#[inline]
const fn pack_nan(prec: u32) -> u64 {
    if prec == F32_PREC {
        F32_EXP_MASK as u64 | (1_u64 << 22)
    } else {
        KayoF64::CANONICAL_NAN_BITS
    }
}

#[inline]
const fn pack_zero(neg: bool, prec: u32, _emax: i32) -> u64 {
    let sign_shift = prec - 1 + exp_bits_for(prec);
    (neg as u64) << sign_shift
}

#[inline]
const fn pack_inf(neg: bool, prec: u32, _emax: i32) -> u64 {
    let frac_bits = prec - 1;
    let ebits = exp_bits_for(prec);
    let max_raw_exp = (1_u64 << ebits) - 1;
    ((neg as u64) << (frac_bits + ebits)) | (max_raw_exp << frac_bits)
}

fn unpack(bits: u64, prec: u32, emax: i32) -> Unpacked {
    let frac_bits = prec - 1;
    let ebits = exp_bits_for(prec);
    let max_raw_exp = (1_u64 << ebits) - 1;
    let frac_mask = (1_u64 << frac_bits) - 1;
    let neg = ((bits >> (frac_bits + ebits)) & 1) != 0;
    let raw_exp = (bits >> frac_bits) & max_raw_exp;
    let frac = bits & frac_mask;
    if raw_exp == max_raw_exp {
        if frac != 0 {
            Unpacked::NaN
        } else {
            Unpacked::Inf(neg)
        }
    } else if raw_exp == 0 {
        if frac == 0 {
            Unpacked::Zero(neg)
        } else {
            let emin = 1 - emax;
            Unpacked::Finite {
                neg,
                sig: frac,
                exp: emin - frac_bits.cast_signed(),
            }
        }
    } else {
        let raw_i32 = i32::try_from(raw_exp).unwrap_or(0);
        Unpacked::Finite {
            neg,
            sig: frac | (1_u64 << frac_bits),
            exp: raw_i32 - emax - frac_bits.cast_signed(),
        }
    }
}

/// Packs `(-1)^neg * (sig + eps) * 2^exp` (`0 < eps < 1` if `sticky`, else `0`) with exact
/// single IEEE-754 `roundNearestTiesToEven` rounding into `(prec, emax)`.
fn pack_ieee(neg: bool, sig: u128, exp: i32, sticky: bool, prec: u32, emax: i32) -> u64 {
    if sig == 0 {
        return pack_zero(neg, prec, emax);
    }
    let emin = 1 - emax;
    let frac_bits = prec - 1;
    let min_sub_exp = emin - frac_bits.cast_signed();
    let sig_bits = 128 - sig.leading_zeros();
    let floor_log2 = exp + sig_bits.cast_signed() - 1;

    if floor_log2 > emax {
        return pack_inf(neg, prec, emax);
    }
    if floor_log2 < min_sub_exp - 1 {
        return pack_zero(neg, prec, emax);
    }

    let target_exp = (floor_log2 - prec.cast_signed() + 1).max(min_sub_exp);
    let shift = target_exp - exp;
    let mut q: u128 = match shift.cmp(&0) {
        Ordering::Greater => {
            let k = shift.cast_unsigned();
            if k >= 128 {
                let round_bit = k == 128 && (sig >> 127) != 0;
                let sticky_rest = sticky
                    || if k == 128 {
                        (sig & ((1_u128 << 127) - 1)) != 0
                    } else {
                        sig != 0
                    };
                u128::from(round_bit && sticky_rest)
            } else {
                let mut quot = sig >> k;
                let round_bit = ((sig >> (k - 1)) & 1) != 0;
                let lower_mask = (1_u128 << (k - 1)) - 1;
                let sticky_rest = sticky || (sig & lower_mask) != 0;
                if round_bit && (sticky_rest || (quot & 1) != 0) {
                    quot += 1;
                }
                quot
            }
        }
        Ordering::Less => sig << (-shift).cast_unsigned(),
        Ordering::Equal => sig,
    };

    if q == 0 {
        return pack_zero(neg, prec, emax);
    }
    let mut u = target_exp;
    let q_bits = 128 - q.leading_zeros();
    if q_bits > prec {
        q >>= 1;
        u += 1;
    }
    let final_bits = 128 - q.leading_zeros();
    let final_top = u + final_bits.cast_signed() - 1;
    if final_top > emax {
        return pack_inf(neg, prec, emax);
    }

    let ebits = exp_bits_for(prec);
    let sign_bit = u64::from(neg) << (frac_bits + ebits);
    let frac_mask = (1_u64 << frac_bits) - 1;
    #[expect(clippy::cast_possible_truncation, reason = "rounded significand has <= prec <= 53 bits")]
    let q_u64 = q as u64;
    if final_top < emin {
        let sub_shift = (u - min_sub_exp).cast_unsigned();
        let frac = (q_u64 << sub_shift) & frac_mask;
        sign_bit | frac
    } else {
        let raw_exp = (final_top + emax).cast_unsigned();
        let norm_shift = frac_bits - (final_bits - 1);
        let frac = (q_u64 << norm_shift) & frac_mask;
        sign_bit | (u64::from(raw_exp) << frac_bits) | frac
    }
}

fn ieee_add(a: Unpacked, b: Unpacked, prec: u32, emax: i32) -> u64 {
    match (a, b) {
        (Unpacked::NaN, _) | (_, Unpacked::NaN) => pack_nan(prec),
        (Unpacked::Inf(sa), Unpacked::Inf(sb)) => {
            if sa == sb {
                pack_inf(sa, prec, emax)
            } else {
                pack_nan(prec)
            }
        }
        (Unpacked::Inf(s), _) | (_, Unpacked::Inf(s)) => pack_inf(s, prec, emax),
        (Unpacked::Zero(sa), Unpacked::Zero(sb)) => pack_zero(sa && sb, prec, emax),
        (Unpacked::Zero(_), Unpacked::Finite { neg, sig, exp })
        | (Unpacked::Finite { neg, sig, exp }, Unpacked::Zero(_)) => {
            pack_ieee(neg, u128::from(sig), exp, false, prec, emax)
        }
        (
            Unpacked::Finite {
                neg: sa,
                sig: ma,
                exp: ea,
            },
            Unpacked::Finite {
                neg: sb,
                sig: mb,
                exp: eb,
            },
        ) => {
            // Order so `(s1, m1, e1)` has `e1 >= e2` (or larger top exponent).
            let (s1, m1, e1, s2, m2, e2) = if ea >= eb {
                (sa, u128::from(ma), ea, sb, u128::from(mb), eb)
            } else {
                (sb, u128::from(mb), eb, sa, u128::from(ma), ea)
            };
            let diff = e1 - e2;
            // Keep at least `prec + 4` alignment bits (up to 60 bits); collapse any tail into 1 sticky bit!
            let max_shift = i32::try_from(prec + 4).unwrap_or(60);
            if diff <= max_shift {
                let a_scaled = m1 << diff.cast_unsigned();
                if s1 == s2 {
                    pack_ieee(s1, a_scaled + m2, e2, false, prec, emax)
                } else {
                    match a_scaled.cmp(&m2) {
                        Ordering::Equal => pack_zero(false, prec, emax),
                        Ordering::Greater => pack_ieee(s1, a_scaled - m2, e2, false, prec, emax),
                        Ordering::Less => pack_ieee(s2, m2 - a_scaled, e2, false, prec, emax),
                    }
                }
            } else {
                // `m2 * 2^e2` is strictly smaller than `2^(e1 - max_shift)`!
                // Scale `m1` left by `max_shift` (so LSB is at `e1 - max_shift`).
                let base_exp = e1 - max_shift;
                let a_scaled = m1 << max_shift.cast_unsigned();
                if s1 == s2 {
                    // Exact value = (a_scaled + eps) * 2^base_exp with 0 < eps < 1.
                    // Shift left by 1 and set bit 0 so `pack_ieee` sees an exact sticky bit below
                    // the half-ulp boundary!
                    pack_ieee(s1, (a_scaled << 1) | 1, base_exp - 1, false, prec, emax)
                } else {
                    // Exact value = (a_scaled - eps) * 2^base_exp = (2*a_scaled - 1) * 2^(base_exp - 1) + (1 - 2*eps)...
                    // Wait: a_scaled - eps = (a_scaled - 1) + (1 - eps), so in half-steps:
                    // `(2 * a_scaled - 1)` lies strictly between `2*a_scaled - 2` and `2*a_scaled`!
                    pack_ieee(s1, (a_scaled << 1) - 1, base_exp - 1, false, prec, emax)
                }
            }
        }
    }
}

fn ieee_mul(a: Unpacked, b: Unpacked, prec: u32, emax: i32) -> u64 {
    match (a, b) {
        (Unpacked::NaN, _)
        | (_, Unpacked::NaN)
        | (Unpacked::Inf(_), Unpacked::Zero(_))
        | (Unpacked::Zero(_), Unpacked::Inf(_)) => pack_nan(prec),
        (Unpacked::Inf(sa), Unpacked::Inf(sb) | Unpacked::Finite { neg: sb, .. })
        | (Unpacked::Finite { neg: sa, .. }, Unpacked::Inf(sb)) => pack_inf(sa ^ sb, prec, emax),
        (Unpacked::Zero(sa), Unpacked::Zero(sb) | Unpacked::Finite { neg: sb, .. })
        | (Unpacked::Finite { neg: sa, .. }, Unpacked::Zero(sb)) => pack_zero(sa ^ sb, prec, emax),
        (
            Unpacked::Finite {
                neg: sa,
                sig: ma,
                exp: ea,
            },
            Unpacked::Finite {
                neg: sb,
                sig: mb,
                exp: eb,
            },
        ) => {
            let prod = u128::from(ma) * u128::from(mb);
            pack_ieee(sa ^ sb, prod, ea + eb, false, prec, emax)
        }
    }
}

fn ieee_div(a: Unpacked, b: Unpacked, prec: u32, emax: i32) -> u64 {
    match (a, b) {
        (Unpacked::NaN, _)
        | (_, Unpacked::NaN)
        | (Unpacked::Inf(_), Unpacked::Inf(_))
        | (Unpacked::Zero(_), Unpacked::Zero(_)) => pack_nan(prec),
        (Unpacked::Inf(sa), Unpacked::Zero(sb) | Unpacked::Finite { neg: sb, .. })
        | (Unpacked::Finite { neg: sa, .. }, Unpacked::Zero(sb)) => pack_inf(sa ^ sb, prec, emax),
        (Unpacked::Zero(sa) | Unpacked::Finite { neg: sa, .. }, Unpacked::Inf(sb))
        | (Unpacked::Zero(sa), Unpacked::Finite { neg: sb, .. }) => pack_zero(sa ^ sb, prec, emax),
        (
            Unpacked::Finite {
                neg: sa,
                sig: ma,
                exp: ea,
            },
            Unpacked::Finite {
                neg: sb,
                sig: mb,
                exp: eb,
            },
        ) => {
            let shift_a = prec - (64 - ma.leading_zeros());
            let shift_b = prec - (64 - mb.leading_zeros());
            let norm_lhs = u128::from(ma) << shift_a;
            let norm_rhs = u128::from(mb) << shift_b;
            let exp_lhs = ea - shift_a.cast_signed();
            let exp_rhs = eb - shift_b.cast_signed();
            let extra = prec + 2;
            let num = norm_lhs << extra;
            let q = num / norm_rhs;
            let rem = num % norm_rhs;
            let q_with_sticky = (q << 1) | u128::from(rem != 0);
            let res_exp = exp_lhs - exp_rhs - extra.cast_signed() - 1;
            pack_ieee(sa ^ sb, q_with_sticky, res_exp, false, prec, emax)
        }
    }
}

fn pow2_mod_u128(mut exp: u32, modulus: u128) -> u128 {
    let mut res = 1_u128 % modulus;
    let mut base = 2_u128 % modulus;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = (res * base) % modulus;
        }
        base = (base * base) % modulus;
        exp >>= 1;
    }
    res
}

fn ieee_rem(a: Unpacked, b: Unpacked, prec: u32, emax: i32) -> u64 {
    match (a, b) {
        (Unpacked::NaN | Unpacked::Inf(_), _) | (_, Unpacked::NaN | Unpacked::Zero(_)) => {
            pack_nan(prec)
        }
        (Unpacked::Zero(sa), _) => pack_zero(sa, prec, emax),
        (Unpacked::Finite { neg, sig, exp }, Unpacked::Inf(_)) => {
            pack_ieee(neg, u128::from(sig), exp, false, prec, emax)
        }
        (
            Unpacked::Finite {
                neg: sa,
                sig: ma,
                exp: ea,
            },
            Unpacked::Finite {
                sig: mb,
                exp: eb,
                ..
            },
        ) => {
            let lhs_sig = u128::from(ma);
            let rhs_sig = u128::from(mb);
            if ea >= eb {
                let diff = (ea - eb).cast_unsigned();
                let mod2 = rhs_sig << 1;
                let p2 = pow2_mod_u128(diff, mod2);
                let rem2 = ((lhs_sig % mod2) * p2) % mod2;
                let q_odd = rem2 >= rhs_sig;
                let r = if q_odd { rem2 - rhs_sig } else { rem2 };
                let twice_r = r << 1;
                if twice_r > rhs_sig || (twice_r == rhs_sig && q_odd) {
                    pack_ieee(!sa, rhs_sig - r, eb, false, prec, emax)
                } else if r == 0 {
                    pack_zero(sa, prec, emax)
                } else {
                    pack_ieee(sa, r, eb, false, prec, emax)
                }
            } else {
                let gap = (eb - ea).cast_unsigned();
                if gap > 64 {
                    return pack_ieee(sa, lhs_sig, ea, false, prec, emax);
                }
                let scaled_rhs = rhs_sig << gap;
                let twice_lhs = lhs_sig << 1;
                if twice_lhs > scaled_rhs {
                    pack_ieee(!sa, scaled_rhs - lhs_sig, ea, false, prec, emax)
                } else {
                    pack_ieee(sa, lhs_sig, ea, false, prec, emax)
                }
            }
        }
    }
}

fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros()).div_ceil(2);
    let mut x = 1_u128 << shift;
    loop {
        let next = u128::midpoint(x, n / x);
        if next >= x {
            return x;
        }
        x = next;
    }
}

fn ieee_sqrt(a: Unpacked, prec: u32, emax: i32) -> u64 {
    match a {
        Unpacked::Zero(neg) => pack_zero(neg, prec, emax),
        Unpacked::Inf(false) => pack_inf(false, prec, emax),
        Unpacked::NaN | Unpacked::Inf(true) | Unpacked::Finite { neg: true, .. } => pack_nan(prec),
        Unpacked::Finite {
            neg: false,
            sig: ma,
            exp: ea,
        } => {
            // Normalize `ma` to `prec` bits, then ensure total exponent is even.
            let norm = prec - (64 - ma.leading_zeros());
            let mut m = u128::from(ma) << norm;
            let mut e = ea - norm.cast_signed();
            if (e & 1) != 0 {
                m <<= 1;
                e -= 1;
            }
            // Shift left by `2 * extra` so `root = isqrt(m << (2*extra))` has >= `prec + 2` bits!
            // For F64 (`prec = 53`), `m` has 53 or 54 bits, `2 * 30 = 60` -> total <= 114 bits <= 128!
            let extra = (prec / 2) + 4;
            let scaled = m << (2 * extra);
            let root = isqrt_u128(scaled);
            let sticky = root * root < scaled;
            let root_with_sticky = (root << 1) | u128::from(sticky);
            let res_exp = (e / 2) - extra.cast_signed() - 1;
            pack_ieee(false, root_with_sticky, res_exp, false, prec, emax)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{KayoF32, KayoF64};

    #[test]
    fn canonical_nan_and_total_order() {
        let n1 = KayoF32::from_bits(0x7FC0_0001);
        let n2 = KayoF32::from_bits(0xFFFF_FFFF);
        assert_eq!(n1, KayoF32::NAN);
        assert_eq!(n1, n2);
        assert!(!n1.ieee_eq(n2));

        let neg_inf = KayoF64::from_bits(0xFFF0_0000_0000_0000);
        let neg_one = KayoF64::from_bits(0xBFF0_0000_0000_0000);
        let neg_zero = KayoF64::from_bits(0x8000_0000_0000_0000);
        let pos_zero = KayoF64::from_bits(0x0000_0000_0000_0000);
        let pos_one = KayoF64::from_bits(0x3FF0_0000_0000_0000);
        let pos_inf = KayoF64::from_bits(0x7FF0_0000_0000_0000);
        let nan = KayoF64::NAN;

        let ordered = [neg_inf, neg_one, neg_zero, pos_zero, pos_one, pos_inf, nan];
        for i in 0..ordered.len() {
            for j in (i + 1)..ordered.len() {
                assert!(ordered[i] < ordered[j], "{:?} < {:?}", ordered[i], ordered[j]);
            }
        }
        assert_ne!(neg_zero, pos_zero);
        assert!(neg_zero.ieee_eq(pos_zero));
        assert!(!neg_zero.ieee_lt(pos_zero));
    }

    #[test]
    fn software_ieee_matches_exact_f32_and_f64_arithmetic() {
        let cases_f64: &[f64] = &[
            0.0,
            -0.0,
            1.0,
            -1.0,
            0.5,
            1.5,
            2.0,
            3.0,
            0.1,
            0.2,
            0.3,
            f64::MIN_POSITIVE,
            f64::from_bits(1),
            f64::from_bits(0x000F_FFFF_FFFF_FFFF),
            f64::MAX,
            -f64::MAX,
            1e20,
            1e-20,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        for &x in cases_f64 {
            let kx = KayoF64::from_bits(x.to_bits());
            assert_eq!(kx.sqrt().to_bits(), KayoF64::from_bits(x.sqrt().to_bits()).to_bits(), "sqrt({x})");
            #[expect(clippy::cast_possible_truncation, reason = "testing IEEE binary64->binary32 narrowing")]
            let x32 = x as f32;
            assert_eq!(kx.to_f32().to_bits(), KayoF32::from_bits(x32.to_bits()).to_bits(), "to_f32({x})");
            for &y in cases_f64 {
                let ky = KayoF64::from_bits(y.to_bits());
                assert_eq!((kx + ky).to_bits(), KayoF64::from_bits((x + y).to_bits()).to_bits(), "{x} + {y}");
                assert_eq!((kx - ky).to_bits(), KayoF64::from_bits((x - y).to_bits()).to_bits(), "{x} - {y}");
                assert_eq!((kx * ky).to_bits(), KayoF64::from_bits((x * y).to_bits()).to_bits(), "{x} * {y}");
                assert_eq!((kx / ky).to_bits(), KayoF64::from_bits((x / y).to_bits()).to_bits(), "{x} / {y}");
                #[expect(clippy::float_cmp, reason = "verifying exact IEEE-754 equality semantics")]
                let eq_ref = x == y;
                assert_eq!(kx.ieee_eq(ky), eq_ref, "{x} == {y}");
                assert_eq!(kx.ieee_lt(ky), x < y, "{x} < {y}");
                assert_eq!(kx.ieee_le(ky), x <= y, "{x} <= {y}");
            }
        }
        let rem1 = KayoF64::from_bits(1e20_f64.to_bits()) % KayoF64::from_bits(3.0_f64.to_bits());
        assert_eq!(rem1.to_bits(), 1.0_f64.to_bits());
        let rem_tie = KayoF64::from_bits(1.5_f64.to_bits()) % KayoF64::from_bits(1.0_f64.to_bits());
        assert_eq!(rem_tie.to_bits(), (-0.5_f64).to_bits());
        let rem_tie2 = KayoF64::from_bits(2.5_f64.to_bits()) % KayoF64::from_bits(1.0_f64.to_bits());
        assert_eq!(rem_tie2.to_bits(), 0.5_f64.to_bits());

        let cases_f32: &[f32] = &[
            0.0,
            -0.0,
            1.0,
            -1.0,
            0.1,
            3.0,
            f32::MIN_POSITIVE,
            f32::from_bits(1),
            f32::MAX,
            f32::INFINITY,
            f32::NEG_INFINITY,
            f32::NAN,
        ];
        for &x in cases_f32 {
            let kx = KayoF32::from_bits(x.to_bits());
            assert_eq!(kx.sqrt().to_bits(), KayoF32::from_bits(x.sqrt().to_bits()).to_bits(), "f32 sqrt({x})");
            assert_eq!(kx.to_f64().to_bits(), KayoF64::from_bits(f64::from(x).to_bits()).to_bits(), "to_f64({x})");
            for &y in cases_f32 {
                let ky = KayoF32::from_bits(y.to_bits());
                assert_eq!((kx + ky).to_bits(), KayoF32::from_bits((x + y).to_bits()).to_bits(), "f32 {x} + {y}");
                assert_eq!((kx * ky).to_bits(), KayoF32::from_bits((x * y).to_bits()).to_bits(), "f32 {x} * {y}");
                assert_eq!((kx / ky).to_bits(), KayoF32::from_bits((x / y).to_bits()).to_bits(), "f32 {x} / {y}");
            }
        }
    }
}
