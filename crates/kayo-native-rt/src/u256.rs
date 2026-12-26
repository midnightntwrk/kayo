//! Exact 256-bit unsigned integer (`KayoU256`) shared by `kayo-lang-core` and emitted native programs.

use alloc::{format, string::String, vec::Vec};
use core::{
    cmp::Ordering,
    fmt,
    ops::{BitAnd, BitOr, BitXor},
};

use crate::{KayoInt, KayoMeasure};

/// Exact unsigned 256-bit integer stored as four little-endian `u64` limbs (`limbs[0]` = LSB).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct KayoU256(pub [u64; 4]);

impl KayoU256 {
    /// Narrow to a signed host integer, retaining the low 128 bits.
    #[must_use]
    pub const fn low_i128(self) -> i128 {
        ((self.0[0] as u128) | ((self.0[1] as u128) << 64)).cast_signed()
    }

    /// `0`
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    /// `1`
    pub const ONE: Self = Self([1, 0, 0, 0]);
    /// `2^256 - 1`
    pub const MAX: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX]);

    /// Construct from a `u64`.
    #[must_use]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    /// Construct from a `u128`.
    #[must_use]
    #[expect(clippy::cast_possible_truncation)]
    pub const fn from_u128(v: u128) -> Self {
        Self([v as u64, (v >> 64) as u64, 0, 0])
    }

    /// Construct from a non-negative `i128` (`None` if negative).
    #[must_use]
    pub const fn from_i128(v: i128) -> Option<Self> {
        if v < 0 {
            None
        } else {
            Some(Self::from_u128(v.cast_unsigned()))
        }
    }

    /// Construct from a signed `i128` modulo `2^256` (two's complement wrap for negative values).
    #[must_use]
    pub const fn from_i128_mod(v: i128) -> Self {
        if v >= 0 {
            Self::from_u128(v.cast_unsigned())
        } else {
            let mag = Self::from_u128(v.unsigned_abs());
            Self::ZERO.wrapping_sub(mag)
        }
    }

    /// Low 8 bits.
    #[must_use]
    #[expect(clippy::cast_possible_truncation)]
    pub const fn to_u8(self) -> u8 {
        self.0[0] as u8
    }

    /// Low 16 bits.
    #[must_use]
    #[expect(clippy::cast_possible_truncation)]
    pub const fn to_u16(self) -> u16 {
        self.0[0] as u16
    }

    /// Low 32 bits.
    #[must_use]
    #[expect(clippy::cast_possible_truncation)]
    pub const fn to_u32(self) -> u32 {
        self.0[0] as u32
    }

    /// Low 64 bits.
    #[must_use]
    pub const fn to_u64(self) -> u64 {
        self.0[0]
    }

    /// Extract `width` bits starting at bit offset `shift`.
    #[must_use]
    pub const fn extract_bits(self, shift: u32, width: u32) -> Self {
        let v = self.shr(shift);
        if width >= 256 {
            return v;
        }
        let m = Self::ONE.shl(width).wrapping_sub(Self::ONE);
        v.bitand(m)
    }

    /// Convert to `u128` if value fits in 128 bits.
    #[must_use]
    pub const fn to_u128(self) -> Option<u128> {
        if self.0[2] == 0 && self.0[3] == 0 {
            Some((self.0[0] as u128) | ((self.0[1] as u128) << 64))
        } else {
            None
        }
    }

    /// Convert to non-negative `i128` if value fits in `0..=i128::MAX`.
    #[must_use]
    pub const fn to_i128(self) -> Option<i128> {
        match self.to_u128() {
            Some(u) if u <= i128::MAX.cast_unsigned() => Some(u.cast_signed()),
            _ => None,
        }
    }

    /// Whether this integer is zero.
    #[must_use]
    pub const fn is_zero(self) -> bool {
        self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0
    }

    /// Parse unsigned integer in base `radix` (`10` or `16`, underscores already stripped).
    #[must_use]
    pub fn from_str_radix(raw: &str, radix: u32) -> Option<Self> {
        if raw.is_empty() || !(radix == 10 || radix == 16) {
            return None;
        }
        let base = Self::from_u64(u64::from(radix));
        let mut acc = Self::ZERO;
        for ch in raw.chars() {
            let d = ch.to_digit(radix)?;
            acc = acc.checked_mul(base)?;
            acc = acc.checked_add(Self::from_u64(u64::from(d)))?;
        }
        Some(acc)
    }

    /// Parse unsigned base-10 decimal digits without prefix or underscores.
    #[must_use]
    pub fn from_dec_str(s: &str) -> Option<Self> {
        Self::from_str_radix(s, 10)
    }

    /// Parse unsigned hexadecimal string with optional `0x`/`0X` prefix and `_` separators.
    #[must_use]
    pub fn from_hex_str(s: &str) -> Option<Self> {
        let body = s
            .strip_prefix("0x")
            .or_else(|| s.strip_prefix("0X"))
            .unwrap_or(s);
        let mut acc = Self::ZERO;
        let sixteen = Self::from_u64(16);
        let mut saw_digit = false;
        for b in body.bytes() {
            if b == b'_' {
                continue;
            }
            let d = match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => 10 + (b - b'a'),
                b'A'..=b'F' => 10 + (b - b'A'),
                _ => return None,
            };
            saw_digit = true;
            acc = acc
                .checked_mul(sixteen)?
                .checked_add(Self::from_u64(u64::from(d)))?;
        }
        saw_digit.then_some(acc)
    }

    /// Format as base-10 decimal string.
    #[must_use]
    pub fn to_dec_string(self) -> String {
        if self.is_zero() {
            return String::from("0");
        }
        let ten = Self::from_u64(10);
        let mut cur = self;
        let mut digits = Vec::new();
        while !cur.is_zero() {
            let (q, r) = cur.div_rem(ten);
            digits.push(b'0' + r.to_u8());
            cur = q;
        }
        digits.reverse();
        String::from_utf8(digits).unwrap_or_else(|_| String::from("0"))
    }

    /// Format as lowercase 64-hex-digit string without `0x` prefix.
    #[must_use]
    pub fn to_hex_string(self) -> String {
        format!(
            "{:016x}{:016x}{:016x}{:016x}",
            self.0[3], self.0[2], self.0[1], self.0[0]
        )
    }

    /// Encode as 32-byte big-endian array.
    #[must_use]
    pub fn to_be_bytes(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&self.0[3].to_be_bytes());
        out[8..16].copy_from_slice(&self.0[2].to_be_bytes());
        out[16..24].copy_from_slice(&self.0[1].to_be_bytes());
        out[24..32].copy_from_slice(&self.0[0].to_be_bytes());
        out
    }

    /// Decode big-endian byte slice into `KayoU256` (takes low 32 bytes if longer than 32).
    #[must_use]
    pub fn from_be_bytes(bytes: &[u8]) -> Self {
        let mut buf = [0u8; 32];
        if bytes.len() >= 32 {
            buf.copy_from_slice(&bytes[bytes.len() - 32..]);
        } else {
            buf[32 - bytes.len()..].copy_from_slice(bytes);
        }
        let w3 = u64::from_be_bytes([
            buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7],
        ]);
        let w2 = u64::from_be_bytes([
            buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15],
        ]);
        let w1 = u64::from_be_bytes([
            buf[16], buf[17], buf[18], buf[19], buf[20], buf[21], buf[22], buf[23],
        ]);
        let w0 = u64::from_be_bytes([
            buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31],
        ]);
        Self([w0, w1, w2, w3])
    }

    /// Overflowing addition returning `(sum, carry)`.
    #[must_use]
    #[expect(clippy::cast_possible_truncation)]
    pub const fn overflowing_add(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        let mut i = 0;
        while i < 4 {
            let s = (self.0[i] as u128) + (rhs.0[i] as u128) + carry;
            out[i] = s as u64;
            carry = s >> 64;
            i += 1;
        }
        (Self(out), carry != 0)
    }

    /// Checked addition (`None` on overflow >= 2^256).
    #[must_use]
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let (v, c) = self.overflowing_add(rhs);
        if c { None } else { Some(v) }
    }

    /// Wrapping addition modulo 2^256.
    #[must_use]
    pub const fn wrapping_add(self, rhs: Self) -> Self {
        self.overflowing_add(rhs).0
    }

    /// Saturating addition clamped to `MAX`.
    #[must_use]
    pub const fn saturating_add(self, rhs: Self) -> Self {
        let (v, c) = self.overflowing_add(rhs);
        if c { Self::MAX } else { v }
    }

    /// Overflowing subtraction returning `(diff, borrow)`.
    #[must_use]
    #[expect(clippy::cast_possible_truncation)]
    pub const fn overflowing_sub(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 4];
        let mut borrow = 0u128;
        let mut i = 0;
        while i < 4 {
            let a = self.0[i] as u128;
            let b = (rhs.0[i] as u128) + borrow;
            if a >= b {
                out[i] = (a - b) as u64;
                borrow = 0;
            } else {
                out[i] = ((1u128 << 64) + a - b) as u64;
                borrow = 1;
            }
            i += 1;
        }
        (Self(out), borrow != 0)
    }

    /// Checked subtraction (`None` on underflow < 0).
    #[must_use]
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let (v, b) = self.overflowing_sub(rhs);
        if b { None } else { Some(v) }
    }

    /// Wrapping subtraction modulo 2^256.
    #[must_use]
    pub const fn wrapping_sub(self, rhs: Self) -> Self {
        self.overflowing_sub(rhs).0
    }

    /// Saturating subtraction clamped to `0`.
    #[must_use]
    pub const fn saturating_sub(self, rhs: Self) -> Self {
        let (v, b) = self.overflowing_sub(rhs);
        if b { Self::ZERO } else { v }
    }

    /// Overflowing multiplication returning `(low256, overflowed)`.
    #[must_use]
    #[expect(clippy::cast_possible_truncation)]
    pub const fn overflowing_mul(self, rhs: Self) -> (Self, bool) {
        let mut full = [0u64; 8];
        let mut i = 0;
        while i < 4 {
            let mut carry = 0u128;
            let mut j = 0;
            while j < 4 {
                let prod = (self.0[i] as u128) * (rhs.0[j] as u128)
                    + (full[i + j] as u128)
                    + carry;
                full[i + j] = prod as u64;
                carry = prod >> 64;
                j += 1;
            }
            full[i + 4] = carry as u64;
            i += 1;
        }
        let overflow = full[4] != 0 || full[5] != 0 || full[6] != 0 || full[7] != 0;
        (Self([full[0], full[1], full[2], full[3]]), overflow)
    }

    /// Checked multiplication (`None` on overflow >= 2^256).
    #[must_use]
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        let (v, ov) = self.overflowing_mul(rhs);
        if ov { None } else { Some(v) }
    }

    /// Wrapping multiplication modulo 2^256.
    #[must_use]
    pub const fn wrapping_mul(self, rhs: Self) -> Self {
        self.overflowing_mul(rhs).0
    }

    /// Saturating multiplication clamped to `MAX`.
    #[must_use]
    pub const fn saturating_mul(self, rhs: Self) -> Self {
        let (v, ov) = self.overflowing_mul(rhs);
        if ov { Self::MAX } else { v }
    }

    /// Extract bit `idx` (`0..=255`).
    #[must_use]
    pub const fn bit(self, idx: u32) -> bool {
        if idx >= 256 {
            return false;
        }
        let limb = (idx / 64) as usize;
        let off = idx % 64;
        ((self.0[limb] >> off) & 1) != 0
    }

    /// Set bit `idx` (`0..=255`).
    #[must_use]
    pub const fn with_bit(mut self, idx: u32) -> Self {
        if idx < 256 {
            let limb = (idx / 64) as usize;
            let off = idx % 64;
            self.0[limb] |= 1u64 << off;
        }
        self
    }

    /// Bitwise AND.
    #[must_use]
    pub const fn bitand(self, rhs: Self) -> Self {
        Self([
            self.0[0] & rhs.0[0],
            self.0[1] & rhs.0[1],
            self.0[2] & rhs.0[2],
            self.0[3] & rhs.0[3],
        ])
    }

    /// Bitwise OR.
    #[must_use]
    pub const fn bitor(self, rhs: Self) -> Self {
        Self([
            self.0[0] | rhs.0[0],
            self.0[1] | rhs.0[1],
            self.0[2] | rhs.0[2],
            self.0[3] | rhs.0[3],
        ])
    }

    /// Bitwise XOR.
    #[must_use]
    pub const fn bitxor(self, rhs: Self) -> Self {
        Self([
            self.0[0] ^ rhs.0[0],
            self.0[1] ^ rhs.0[1],
            self.0[2] ^ rhs.0[2],
            self.0[3] ^ rhs.0[3],
        ])
    }

    /// Logical left shift (`shift >= 256` yields `0`).
    #[must_use]
    pub const fn shl(self, shift: u32) -> Self {
        if shift >= 256 {
            return Self::ZERO;
        }
        let word_shift = (shift / 64) as usize;
        let bit_shift = shift % 64;
        let mut out = [0u64; 4];
        let mut i = word_shift;
        while i < 4 {
            let src = i - word_shift;
            let mut val = self.0[src] << bit_shift;
            if bit_shift > 0 && src > 0 {
                val |= self.0[src - 1] >> (64 - bit_shift);
            }
            out[i] = val;
            i += 1;
        }
        Self(out)
    }

    /// Logical left shift alias used by emitted native code.
    #[must_use]
    pub const fn shl_bits(self, shift: u32) -> Self {
        self.shl(shift)
    }

    /// Logical right shift (`shift >= 256` yields `0`).
    #[must_use]
    pub const fn shr(self, shift: u32) -> Self {
        if shift >= 256 {
            return Self::ZERO;
        }
        let word_shift = (shift / 64) as usize;
        let bit_shift = shift % 64;
        let mut out = [0u64; 4];
        let mut i = 0;
        while i + word_shift < 4 {
            let src = i + word_shift;
            let mut val = self.0[src] >> bit_shift;
            if bit_shift > 0 && src + 1 < 4 {
                val |= self.0[src + 1] << (64 - bit_shift);
            }
            out[i] = val;
            i += 1;
        }
        Self(out)
    }

    /// Logical right shift alias used by emitted native code.
    #[must_use]
    pub const fn shr_bits(self, shift: u32) -> Self {
        self.shr(shift)
    }

    /// Checked unsigned division (`None` when `rhs == 0`).
    #[must_use]
    pub fn checked_div(self, rhs: Self) -> Option<Self> {
        if rhs.is_zero() {
            None
        } else {
            Some(self.div_rem(rhs).0)
        }
    }

    /// Checked unsigned remainder (`None` when `rhs == 0`).
    #[must_use]
    pub fn checked_rem(self, rhs: Self) -> Option<Self> {
        if rhs.is_zero() {
            None
        } else {
            Some(self.div_rem(rhs).1)
        }
    }

    /// Number of leading zero bits (`256` for zero).
    #[must_use]
    pub const fn leading_zeros(self) -> u32 {
        let mut i = 4;
        let mut acc = 0;
        while i > 0 {
            i -= 1;
            if self.0[i] != 0 {
                return acc + self.0[i].leading_zeros();
            }
            acc += 64;
        }
        acc
    }

    /// Number of trailing zero bits (`256` for zero).
    #[must_use]
    pub const fn trailing_zeros(self) -> u32 {
        let mut i = 0;
        let mut acc = 0;
        while i < 4 {
            if self.0[i] != 0 {
                return acc + self.0[i].trailing_zeros();
            }
            acc += 64;
            i += 1;
        }
        acc
    }

    /// Number of one bits.
    #[must_use]
    pub const fn count_ones(self) -> u32 {
        self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()
    }

    /// Rotate left by `k mod 256`.
    #[must_use]
    pub const fn rotl(self, k: u32) -> Self {
        let k = k % 256;
        if k == 0 {
            return self;
        }
        self.shl(k).bitor(self.shr(256 - k))
    }

    /// Rotate right by `k mod 256`.
    #[must_use]
    pub const fn rotr(self, k: u32) -> Self {
        let k = k % 256;
        if k == 0 {
            return self;
        }
        self.shr(k).bitor(self.shl(256 - k))
    }

    /// Whether the two's-complement sign bit (bit 255) is set.
    #[must_use]
    pub const fn is_negative(self) -> bool {
        self.bit(255)
    }

    /// Two's-complement negation modulo `2^256`.
    #[must_use]
    pub const fn wrapping_neg(self) -> Self {
        Self::ZERO.wrapping_sub(self)
    }

    /// Arithmetic (sign-propagating) right shift; `shift >= 256` yields all ones or zero.
    #[must_use]
    pub const fn sar(self, shift: u32) -> Self {
        if !self.is_negative() {
            return self.shr(shift);
        }
        if shift >= 256 {
            return Self::MAX;
        }
        if shift == 0 {
            return self;
        }
        self.shr(shift).bitor(Self::MAX.shl(256 - shift))
    }

    /// Two's-complement signed less-than.
    #[must_use]
    pub fn slt(self, rhs: Self) -> bool {
        match (self.is_negative(), rhs.is_negative()) {
            (true, false) => true,
            (false, true) => false,
            _ => self < rhs,
        }
    }

    const fn signed_abs(self) -> Self {
        if self.is_negative() {
            self.wrapping_neg()
        } else {
            self
        }
    }

    /// Truncating two's-complement signed division.
    ///
    /// # Errors
    ///
    /// Returns `div-by-zero` for a zero divisor and `signed-div-overflow` for `MIN / -1`.
    pub fn sdiv_checked(self, rhs: Self) -> Result<Self, &'static str> {
        if rhs.is_zero() {
            return Err("div-by-zero");
        }
        if self == Self::ONE.shl(255) && rhs == Self::MAX {
            return Err("signed-div-overflow");
        }
        let q = self.signed_abs().div_rem(rhs.signed_abs()).0;
        Ok(if self.is_negative() == rhs.is_negative() {
            q
        } else {
            q.wrapping_neg()
        })
    }

    /// Truncating two's-complement signed remainder (`MIN % -1 = 0`).
    ///
    /// # Errors
    ///
    /// Returns `div-by-zero` for a zero divisor.
    pub fn srem_checked(self, rhs: Self) -> Result<Self, &'static str> {
        if rhs.is_zero() {
            return Err("div-by-zero");
        }
        let r = self.signed_abs().div_rem(rhs.signed_abs()).1;
        Ok(if self.is_negative() { r.wrapping_neg() } else { r })
    }

    /// Sign-extend from the low `n` bits (`n >= 256` returns `self`).
    ///
    /// # Errors
    ///
    /// Returns `sext-zero-width` when `n == 0`.
    pub const fn sext_from_bit(self, n: u32) -> Result<Self, &'static str> {
        if n == 0 {
            return Err("sext-zero-width");
        }
        if n >= 256 {
            return Ok(self);
        }
        let shift = 256 - n;
        Ok(self.shl(shift).sar(shift))
    }

    /// Unsigned division and remainder (`rhs == 0` yields `(0, self)`).
    #[must_use]
    pub fn div_rem(self, rhs: Self) -> (Self, Self) {
        if rhs.is_zero() {
            return (Self::ZERO, self);
        }
        if self < rhs {
            return (Self::ZERO, self);
        }
        if self == rhs {
            return (Self::ONE, Self::ZERO);
        }
        let mut q = Self::ZERO;
        let mut r = Self::ZERO;
        for bit_idx in (0..256u32).rev() {
            r = r.shl(1);
            if self.bit(bit_idx) {
                r.0[0] |= 1;
            }
            if r >= rhs {
                r = r.wrapping_sub(rhs);
                q = q.with_bit(bit_idx);
            }
        }
        (q, r)
    }
}

impl Ord for KayoU256 {
    fn cmp(&self, other: &Self) -> Ordering {
        for i in (0..4).rev() {
            match self.0[i].cmp(&other.0[i]) {
                Ordering::Equal => {}
                ord => return ord,
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for KayoU256 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl BitAnd for KayoU256 {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self {
        Self::bitand(self, rhs)
    }
}

impl BitOr for KayoU256 {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        Self::bitor(self, rhs)
    }
}

impl BitXor for KayoU256 {
    type Output = Self;

    fn bitxor(self, rhs: Self) -> Self {
        Self::bitxor(self, rhs)
    }
}

impl KayoMeasure for KayoU256 {
    fn kayo_measure(&self) -> KayoInt {
        KayoInt::from_words(self.0)
    }
}

impl fmt::Debug for KayoU256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "KayoU256({})", self.to_dec_string())
    }
}

impl fmt::Display for KayoU256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_dec_string())
    }
}

#[cfg(test)]
mod tests {
    use super::KayoU256;

    #[test]
    fn u256_roundtrip_hex_dec_and_arithmetic() {
        let keccak_empty = KayoU256::from_str_radix(
            "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
            16,
        )
        .expect("parse 256-bit keccak digest");
        assert_eq!(
            keccak_empty.to_hex_string(),
            "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
        );
        let dec = keccak_empty.to_dec_string();
        assert_eq!(KayoU256::from_str_radix(&dec, 10), Some(keccak_empty));
        assert_eq!(KayoU256::from_dec_str(&dec), Some(keccak_empty));
        assert_eq!(
            KayoU256::from_hex_str("0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
            Some(keccak_empty)
        );
        assert_eq!(KayoU256::from_be_bytes(&keccak_empty.to_be_bytes()), keccak_empty);

        assert_eq!(KayoU256::MAX.checked_add(KayoU256::ONE), None);
        assert_eq!(KayoU256::MAX.wrapping_add(KayoU256::ONE), KayoU256::ZERO);
        assert_eq!(KayoU256::ZERO.checked_sub(KayoU256::ONE), None);
        assert_eq!(KayoU256::ZERO.wrapping_sub(KayoU256::ONE), KayoU256::MAX);

        let sign_bit = KayoU256::ONE.shl(255);
        assert_eq!(
            sign_bit.to_hex_string(),
            "8000000000000000000000000000000000000000000000000000000000000000"
        );
        let (q, r) = KayoU256::MAX.div_rem(KayoU256::from_u64(10));
        assert_eq!(q.wrapping_mul(KayoU256::from_u64(10)).wrapping_add(r), KayoU256::MAX);
    }
}
