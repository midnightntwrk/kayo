//! Exact arbitrary-precision IEEE 754 binary floating-point arithmetic for extended formats
//! (`precision > 53` or `exponent_bits > 11`), built purely over [`SmallInt`] and [`FloatFormat`]
//! with zero `unsafe` code and full `wasm32` compatibility.

use std::cmp::Ordering;

use kayo_hooks::{FloatFormat, FloatLiteral, FloatValueKind, SmallInt};

/// Maximum binary exponent magnitude expanded directly to exact non-scientific decimal digits.
const MAX_EXACT_DECIMAL_EXP: u64 = 24_000;

/// Exact IEEE 754 binary datum in an arbitrary [`FloatFormat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BigFloat {
    pub format: FloatFormat,
    pub kind: BigFloatKind,
}

/// Value classification of a [`BigFloat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum BigFloatKind {
    /// Quiet/canonical NaN.
    NaN,
    /// Positive or negative infinity.
    Infinity { negative: bool },
    /// Positive or negative zero.
    Zero { negative: bool },
    /// Normalized finite datum representing `(-1)^negative * significand * 2^exponent`
    /// where `significand > 0`, `significand.bit_len() <= format.precision()`, and
    /// `exponent >= format.min_exponent() - format.precision() + 1`.
    Finite {
        negative: bool,
        significand: SmallInt,
        exponent: i64,
    },
}

impl BigFloat {
    /// Returns `true` when `format` exceeds IEEE binary64 range or precision and therefore
    /// requires arbitrary-precision arithmetic.
    #[must_use]
    pub(crate) const fn needs_extended(format: FloatFormat) -> bool {
        format.precision() > 53 || format.exponent_bits() > 11
    }

    #[must_use]
    pub(crate) const fn nan(format: FloatFormat) -> Self {
        Self {
            format,
            kind: BigFloatKind::NaN,
        }
    }

    #[must_use]
    pub(crate) const fn infinity(format: FloatFormat, negative: bool) -> Self {
        Self {
            format,
            kind: BigFloatKind::Infinity { negative },
        }
    }

    #[must_use]
    pub(crate) const fn zero(format: FloatFormat, negative: bool) -> Self {
        Self {
            format,
            kind: BigFloatKind::Zero { negative },
        }
    }

    #[must_use]
    pub(crate) const fn is_nan(&self) -> bool {
        matches!(self.kind, BigFloatKind::NaN)
    }

    #[must_use]
    pub(crate) const fn is_sign_negative(&self) -> bool {
        match self.kind {
            BigFloatKind::NaN => false,
            BigFloatKind::Infinity { negative }
            | BigFloatKind::Zero { negative }
            | BigFloatKind::Finite { negative, .. } => negative,
        }
    }

    /// Parses any valid K float literal into its exact rounded [`BigFloat`] datum.
    pub(crate) fn parse(token: &str) -> Option<Self> {
        let lit = FloatLiteral::parse(token).ok()?;
        let format = lit.format;
        match lit.kind {
            FloatValueKind::NaN => Some(Self::nan(format)),
            FloatValueKind::Infinity { negative } => Some(Self::infinity(format, negative)),
            FloatValueKind::Zero { negative } => Some(Self::zero(format, negative)),
            FloatValueKind::Finite(body) => Self::parse_decimal_body(&body, format),
        }
    }

    fn parse_decimal_body(body: &str, format: FloatFormat) -> Option<Self> {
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
            return Some(Self::zero(format, negative));
        }
        let frac_len = i64::try_from(frac_trimmed.len()).ok()?;
        let dec_exp = dec_exp_part.checked_sub(frac_len)?;

        // Fast magnitude bounds before computing 10^|dec_exp|.
        let digit_count = i64::try_from(digits.len()).ok()?;
        let min_sub_exp = format
            .min_exponent()
            .saturating_sub(i64::from(format.precision()))
            .saturating_add(1);
        let top_dec = digit_count.saturating_add(dec_exp);
        // 10^k >= 2^(3*k) for k >= 0; 10^k <= 2^(4*k) for k >= 0 (and inverted for k < 0).
        let approx_log2_lo = if top_dec > 0 {
            (top_dec - 1).saturating_mul(3)
        } else {
            (top_dec - 1).saturating_mul(4)
        };
        let approx_log2_hi = if top_dec >= 0 {
            top_dec.saturating_mul(4)
        } else {
            top_dec.saturating_mul(3)
        };
        if approx_log2_lo > format.max_exponent().saturating_add(2) {
            return Some(Self::infinity(format, negative));
        }
        if approx_log2_hi < min_sub_exp.saturating_sub(4) {
            return Some(Self::zero(format, negative));
        }

        let num_digits = SmallInt::parse_radix(digits, 10).ok()?;
        if dec_exp >= 0 {
            let scale = SmallInt::from(10_i64)
                .pow(&SmallInt::from(dec_exp))
                .ok()?;
            Self::from_rational(negative, num_digits.mul(&scale), SmallInt::ONE, 0, format)
        } else {
            let scale = SmallInt::from(10_i64)
                .pow(&SmallInt::from(dec_exp.unsigned_abs()))
                .ok()?;
            Self::from_rational(negative, num_digits, scale, 0, format)
        }
    }

    /// Converts an arbitrary-precision integer to `format` using IEEE round-nearest-ties-to-even.
    pub(crate) fn from_int(val: &SmallInt, format: FloatFormat) -> Option<Self> {
        if val.is_zero() {
            return Some(Self::zero(format, false));
        }
        let negative = val.is_negative();
        Self::from_rational(negative, val.abs(), SmallInt::ONE, 0, format)
    }

    /// Converts an exact rational `(-1)^negative * (num / den) * 2^pow2` (`num > 0`, `den > 0`)
    /// into `format` with exact IEEE round-nearest-ties-to-even.
    pub(crate) fn from_rational(
        negative: bool,
        num: SmallInt,
        den: SmallInt,
        pow2: i64,
        format: FloatFormat,
    ) -> Option<Self> {
        if num.is_zero() {
            return Some(Self::zero(format, negative));
        }
        if den.is_zero() {
            return Some(Self::infinity(format, negative));
        }
        let prec = i64::from(format.precision());
        let emin = format.min_exponent();
        let emax = format.max_exponent();
        let min_sub_exp = emin.checked_sub(prec)?.checked_add(1)?;

        let num_bits = i64::try_from(num.bit_len()).ok()?;
        let den_bits = i64::try_from(den.bit_len()).ok()?;
        let diff = num_bits.checked_sub(den_bits)?;
        let log2_q = if diff >= 0 {
            let shifted_den = den.shl(&SmallInt::from(diff)).ok()?;
            if num < shifted_den { diff - 1 } else { diff }
        } else {
            let shifted_num = num.shl(&SmallInt::from(-diff)).ok()?;
            if shifted_num < den { diff - 1 } else { diff }
        };
        let floor_log2 = log2_q.checked_add(pow2)?;

        if floor_log2 > emax {
            return Some(Self::infinity(format, negative));
        }
        if floor_log2 < min_sub_exp.saturating_sub(1) {
            return Some(Self::zero(format, negative));
        }

        let mut u = floor_log2.checked_sub(prec)?.checked_add(1)?.max(min_sub_exp);
        let shift = pow2.checked_sub(u)?;
        let (n2, d2) = if shift >= 0 {
            (num.shl(&SmallInt::from(shift)).ok()?, den)
        } else {
            (num, den.shl(&SmallInt::from(-shift)).ok()?)
        };

        let mut q = n2.tdiv(&d2).ok()?;
        let rem = n2.tmod(&d2).ok()?;
        let twice_rem = rem.shl(&SmallInt::ONE).ok()?;
        let q_is_odd = q.bit_and(&SmallInt::ONE) == SmallInt::ONE;
        if twice_rem > d2 || (twice_rem == d2 && q_is_odd) {
            q = q.add(&SmallInt::ONE);
        }

        if q.is_zero() {
            return Some(Self::zero(format, negative));
        }
        let prec_u64 = u64::from(format.precision());
        while q.bit_len() > prec_u64 {
            q = q.shr(&SmallInt::ONE).ok()?;
            u = u.checked_add(1)?;
        }
        let q_bits = i64::try_from(q.bit_len()).ok()?;
        let top_exp = u.checked_add(q_bits)?.checked_sub(1)?;
        if top_exp > emax {
            return Some(Self::infinity(format, negative));
        }
        Some(Self {
            format,
            kind: BigFloatKind::Finite {
                negative,
                significand: q,
                exponent: u,
            },
        })
    }

    /// Rounds this float into `target` format.
    pub(crate) fn round_to(&self, target: FloatFormat) -> Option<Self> {
        match &self.kind {
            BigFloatKind::NaN => Some(Self::nan(target)),
            BigFloatKind::Infinity { negative } => Some(Self::infinity(target, *negative)),
            BigFloatKind::Zero { negative } => Some(Self::zero(target, *negative)),
            BigFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => Self::from_rational(
                *negative,
                significand.clone(),
                SmallInt::ONE,
                *exponent,
                target,
            ),
        }
    }

    /// Returns the IEEE `FLOAT.exponent` value (returning `None` for `NaN`).
    pub(crate) fn exponent(&self) -> Option<SmallInt> {
        let emin = self.format.min_exponent();
        let emax = self.format.max_exponent();
        match &self.kind {
            BigFloatKind::NaN => None,
            BigFloatKind::Infinity { .. } => Some(SmallInt::from(emax + 1)),
            BigFloatKind::Zero { .. } => Some(SmallInt::from(emin - 1)),
            BigFloatKind::Finite {
                significand,
                exponent,
                ..
            } => {
                let bits = i64::try_from(significand.bit_len()).ok()?;
                let top = exponent.checked_add(bits)?.checked_sub(1)?;
                if top < emin {
                    Some(SmallInt::from(emin - 1))
                } else {
                    Some(SmallInt::from(top))
                }
            }
        }
    }

    /// Truncating conversion to integer (`FLOAT.float2int`).
    pub(crate) fn float2int(&self) -> Option<SmallInt> {
        match &self.kind {
            BigFloatKind::NaN | BigFloatKind::Infinity { .. } => None,
            BigFloatKind::Zero { .. } => Some(SmallInt::ZERO),
            BigFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let mag = if *exponent >= 0 {
                    significand.shl(&SmallInt::from(*exponent)).ok()?
                } else {
                    let shift = (-*exponent).cast_unsigned();
                    if shift >= significand.bit_len() {
                        SmallInt::ZERO
                    } else {
                        significand.shr(&SmallInt::from(shift)).ok()?
                    }
                };
                Some(if *negative && !mag.is_zero() {
                    mag.negate()
                } else {
                    mag
                })
            }
        }
    }

    #[must_use]
    pub(crate) fn neg(&self) -> Self {
        match &self.kind {
            BigFloatKind::NaN => self.clone(),
            BigFloatKind::Infinity { negative } => Self::infinity(self.format, !negative),
            BigFloatKind::Zero { negative } => Self::zero(self.format, !negative),
            BigFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => Self {
                format: self.format,
                kind: BigFloatKind::Finite {
                    negative: !negative,
                    significand: significand.clone(),
                    exponent: *exponent,
                },
            },
        }
    }

    #[must_use]
    pub(crate) fn abs(&self) -> Self {
        match &self.kind {
            BigFloatKind::NaN => self.clone(),
            BigFloatKind::Infinity { .. } => Self::infinity(self.format, false),
            BigFloatKind::Zero { .. } => Self::zero(self.format, false),
            BigFloatKind::Finite {
                significand,
                exponent,
                ..
            } => Self {
                format: self.format,
                kind: BigFloatKind::Finite {
                    negative: false,
                    significand: significand.clone(),
                    exponent: *exponent,
                },
            },
        }
    }

    /// Largest finite value of `format`: `(2^p - 1) * 2^(emax - p + 1)`.
    pub(crate) fn max_value(format: FloatFormat) -> Option<Self> {
        let p = i64::from(format.precision());
        let sig = SmallInt::ONE
            .shl(&SmallInt::from(p))
            .ok()?
            .sub(&SmallInt::ONE);
        let exp = format.max_exponent().checked_sub(p)?.checked_add(1)?;
        Some(Self {
            format,
            kind: BigFloatKind::Finite {
                negative: false,
                significand: sig,
                exponent: exp,
            },
        })
    }

    /// Smallest positive subnormal value of `format`: `1 * 2^(emin - p + 1)`.
    pub(crate) fn min_value(format: FloatFormat) -> Option<Self> {
        let p = i64::from(format.precision());
        let exp = format.min_exponent().checked_sub(p)?.checked_add(1)?;
        Some(Self {
            format,
            kind: BigFloatKind::Finite {
                negative: false,
                significand: SmallInt::ONE,
                exponent: exp,
            },
        })
    }

    /// IEEE mathematical comparison (returns `None` if either operand is `NaN`; treats `+0.0 == -0.0`).
    pub(crate) fn partial_cmp_ieee(&self, other: &Self) -> Option<Ordering> {
        match (&self.kind, &other.kind) {
            (BigFloatKind::NaN, _) | (_, BigFloatKind::NaN) => None,
            (BigFloatKind::Infinity { negative: a }, BigFloatKind::Infinity { negative: b }) => {
                Some(b.cmp(a))
            }
            (BigFloatKind::Infinity { negative: true }, _) => Some(Ordering::Less),
            (BigFloatKind::Infinity { negative: false }, _)
            | (_, BigFloatKind::Infinity { negative: true }) => Some(Ordering::Greater),
            (_, BigFloatKind::Infinity { negative: false }) => Some(Ordering::Less),
            (BigFloatKind::Zero { .. }, BigFloatKind::Zero { .. }) => Some(Ordering::Equal),
            (BigFloatKind::Zero { .. }, BigFloatKind::Finite { negative, .. }) => {
                Some(if *negative {
                    Ordering::Greater
                } else {
                    Ordering::Less
                })
            }
            (BigFloatKind::Finite { negative, .. }, BigFloatKind::Zero { .. }) => {
                Some(if *negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                })
            }
            (
                BigFloatKind::Finite {
                    negative: na,
                    significand: sa,
                    exponent: ea,
                },
                BigFloatKind::Finite {
                    negative: nb,
                    significand: sb,
                    exponent: eb,
                },
            ) => {
                if na != nb {
                    return Some(if *na { Ordering::Less } else { Ordering::Greater });
                }
                let mag_ord = cmp_positive_dyadic(sa, *ea, sb, *eb)?;
                Some(if *na { mag_ord.reverse() } else { mag_ord })
            }
        }
    }

    pub(crate) fn mul(&self, other: &Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let fmt = self.format;
        match (&self.kind, &other.kind) {
            (BigFloatKind::NaN, _)
            | (_, BigFloatKind::NaN)
            | (BigFloatKind::Infinity { .. }, BigFloatKind::Zero { .. })
            | (BigFloatKind::Zero { .. }, BigFloatKind::Infinity { .. }) => Some(Self::nan(fmt)),
            (BigFloatKind::Infinity { negative: a }, _)
            | (_, BigFloatKind::Infinity { negative: a }) => {
                let b = if matches!(self.kind, BigFloatKind::Infinity { .. }) {
                    other.is_sign_negative()
                } else {
                    self.is_sign_negative()
                };
                Some(Self::infinity(fmt, a ^ b))
            }
            (BigFloatKind::Zero { negative: a }, _) | (_, BigFloatKind::Zero { negative: a }) => {
                let b = if matches!(self.kind, BigFloatKind::Zero { .. }) {
                    other.is_sign_negative()
                } else {
                    self.is_sign_negative()
                };
                Some(Self::zero(fmt, a ^ b))
            }
            (
                BigFloatKind::Finite {
                    negative: na,
                    significand: sa,
                    exponent: ea,
                },
                BigFloatKind::Finite {
                    negative: nb,
                    significand: sb,
                    exponent: eb,
                },
            ) => Self::from_rational(
                na ^ nb,
                sa.mul(sb),
                SmallInt::ONE,
                ea.checked_add(*eb)?,
                fmt,
            ),
        }
    }

    pub(crate) fn div(&self, other: &Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let fmt = self.format;
        match (&self.kind, &other.kind) {
            (BigFloatKind::NaN, _)
            | (_, BigFloatKind::NaN)
            | (BigFloatKind::Infinity { .. }, BigFloatKind::Infinity { .. })
            | (BigFloatKind::Zero { .. }, BigFloatKind::Zero { .. }) => Some(Self::nan(fmt)),
            (BigFloatKind::Infinity { negative: a }, _) => {
                Some(Self::infinity(fmt, a ^ other.is_sign_negative()))
            }
            (_, BigFloatKind::Infinity { negative: b }) => {
                Some(Self::zero(fmt, self.is_sign_negative() ^ b))
            }
            (_, BigFloatKind::Zero { negative: b }) => {
                Some(Self::infinity(fmt, self.is_sign_negative() ^ b))
            }
            (BigFloatKind::Zero { negative: a }, _) => {
                Some(Self::zero(fmt, a ^ other.is_sign_negative()))
            }
            (
                BigFloatKind::Finite {
                    negative: na,
                    significand: sa,
                    exponent: ea,
                },
                BigFloatKind::Finite {
                    negative: nb,
                    significand: sb,
                    exponent: eb,
                },
            ) => Self::from_rational(
                na ^ nb,
                sa.clone(),
                sb.clone(),
                ea.checked_sub(*eb)?,
                fmt,
            ),
        }
    }

    pub(crate) fn add(&self, other: &Self) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let fmt = self.format;
        match (&self.kind, &other.kind) {
            (BigFloatKind::NaN, _) | (_, BigFloatKind::NaN) => Some(Self::nan(fmt)),
            (BigFloatKind::Infinity { negative: a }, BigFloatKind::Infinity { negative: b }) => {
                if a == b {
                    Some(Self::infinity(fmt, *a))
                } else {
                    Some(Self::nan(fmt))
                }
            }
            (BigFloatKind::Infinity { negative }, _) | (_, BigFloatKind::Infinity { negative }) => {
                Some(Self::infinity(fmt, *negative))
            }
            (BigFloatKind::Zero { negative: a }, BigFloatKind::Zero { negative: b }) => {
                Some(Self::zero(fmt, *a && *b))
            }
            (BigFloatKind::Zero { .. }, _) => Some(other.clone()),
            (_, BigFloatKind::Zero { .. }) => Some(self.clone()),
            (
                BigFloatKind::Finite {
                    negative: na,
                    significand: sa,
                    exponent: ea,
                },
                BigFloatKind::Finite {
                    negative: nb,
                    significand: sb,
                    exponent: eb,
                },
            ) => {
                let top_a = ea.checked_add(i64::try_from(sa.bit_len()).ok()?)?;
                let top_b = eb.checked_add(i64::try_from(sb.bit_len()).ok()?)?;
                let prec_gap = i64::from(fmt.precision()).saturating_add(4);
                if top_a.saturating_sub(top_b) > prec_gap {
                    return Some(self.clone());
                }
                if top_b.saturating_sub(top_a) > prec_gap {
                    return Some(other.clone());
                }
                let base_exp = (*ea).min(*eb);
                let mut va = sa.shl(&SmallInt::from(ea.checked_sub(base_exp)?)).ok()?;
                let mut vb = sb.shl(&SmallInt::from(eb.checked_sub(base_exp)?)).ok()?;
                if *na {
                    va = va.negate();
                }
                if *nb {
                    vb = vb.negate();
                }
                let sum = va.add(&vb);
                if sum.is_zero() {
                    return Some(Self::zero(fmt, false));
                }
                Self::from_rational(sum.is_negative(), sum.abs(), SmallInt::ONE, base_exp, fmt)
            }
        }
    }

    pub(crate) fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg())
    }

    /// Formats this [`BigFloat`] in KORE float literal syntax that round-trips cleanly back to
    /// the identical IEEE datum in `self.format`.
    #[must_use]
    pub(crate) fn to_kore_string(&self) -> String {
        let suffix = self.format.format_suffix();
        match &self.kind {
            BigFloatKind::NaN => format!("NaN{suffix}"),
            BigFloatKind::Infinity { negative: true } => format!("-Infinity{suffix}"),
            BigFloatKind::Infinity { negative: false } => format!("Infinity{suffix}"),
            BigFloatKind::Zero { negative: true } => format!("-0.0{suffix}"),
            BigFloatKind::Zero { negative: false } => format!("0.0{suffix}"),
            BigFloatKind::Finite {
                negative,
                significand,
                exponent,
            } => {
                let sign = if *negative { "-" } else { "" };
                let (m, e) = strip_trailing_binary_zeros(significand, *exponent);
                if e >= 0 {
                    let pos_e = e.cast_unsigned();
                    if pos_e <= MAX_EXACT_DECIMAL_EXP
                        && let Ok(int_val) = m.shl(&SmallInt::from(pos_e))
                    {
                        return format!("{sign}{int_val}.0{suffix}");
                    }
                    format_scientific_dyadic(sign, &m, e, self.format.precision(), &suffix)
                } else {
                    let neg_e = (-e).cast_unsigned();
                    if neg_e <= MAX_EXACT_DECIMAL_EXP
                        && let Ok(five_pow) = SmallInt::from(5_i64).pow(&SmallInt::from(neg_e))
                    {
                        let scaled = m.mul(&five_pow);
                        let digits = scaled.to_string();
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
                    format_scientific_dyadic(sign, &m, e, self.format.precision(), &suffix)
                }
            }
        }
    }
}

fn cmp_positive_dyadic(sa: &SmallInt, ea: i64, sb: &SmallInt, eb: i64) -> Option<Ordering> {
    let top_a = ea.checked_add(i64::try_from(sa.bit_len()).ok()?)?;
    let top_b = eb.checked_add(i64::try_from(sb.bit_len()).ok()?)?;
    if top_a != top_b {
        return Some(top_a.cmp(&top_b));
    }
    if ea >= eb {
        let shifted_a = sa.shl(&SmallInt::from(ea.checked_sub(eb)?)).ok()?;
        Some(shifted_a.cmp(sb))
    } else {
        let shifted_b = sb.shl(&SmallInt::from(eb.checked_sub(ea)?)).ok()?;
        Some(sa.cmp(&shifted_b))
    }
}

fn strip_trailing_binary_zeros(sig: &SmallInt, exp: i64) -> (SmallInt, i64) {
    if sig.is_zero() {
        return (SmallInt::ZERO, 0);
    }
    let mut cur = sig.clone();
    let mut cur_exp = exp;
    // Strip in decreasing power-of-two chunk sizes for O(log(bits)) performance on 16384-bit values.
    for shift in [4096_u64, 1024, 256, 64, 16, 4, 1] {
        let mask = match SmallInt::ONE.shl(&SmallInt::from(shift)) {
            Ok(v) => v.sub(&SmallInt::ONE),
            Err(_) => continue,
        };
        while cur.bit_len() > shift && cur.bit_and(&mask).is_zero() {
            let Ok(next) = cur.shr(&SmallInt::from(shift)) else {
                break;
            };
            cur = next;
            cur_exp = cur_exp.saturating_add(shift.cast_signed());
        }
    }
    (cur, cur_exp)
}

fn format_scientific_dyadic(
    sign: &str,
    m: &SmallInt,
    e: i64,
    precision: u32,
    suffix: &str,
) -> String {
    // Choose enough decimal digits to uniquely identify every datum of `precision` bits.
    let sig_digits = ((u64::from(precision) * 30_103) / 100_000) + 6;
    let sig_digits_i64 = sig_digits.cast_signed();
    let top_bin = e.saturating_add(m.bit_len().cast_signed()).saturating_sub(1);
    // Approximate floor(log10(m * 2^e)).
    let approx_dec_exp = (i128::from(top_bin) * 30_103)
        .div_euclid(100_000);
    let dec_exp = i64::try_from(approx_dec_exp).unwrap_or(0);
    let target_scale = sig_digits_i64.saturating_sub(1).saturating_sub(dec_exp);

    // Compute rounded integer D = round((m * 2^e) * 10^target_scale).
    let (num, den) = if target_scale >= 0 {
        let Ok(p10) = SmallInt::from(10_i64).pow(&SmallInt::from(target_scale)) else {
            return format!("{sign}0.0{suffix}");
        };
        if e >= 0 {
            let Ok(shifted) = m.shl(&SmallInt::from(e)) else {
                return format!("{sign}0.0{suffix}");
            };
            (shifted.mul(&p10), SmallInt::ONE)
        } else {
            let Ok(den) = SmallInt::ONE.shl(&SmallInt::from(-e)) else {
                return format!("{sign}0.0{suffix}");
            };
            (m.mul(&p10), den)
        }
    } else {
        let Ok(p10) = SmallInt::from(10_i64).pow(&SmallInt::from((-target_scale).cast_unsigned()))
        else {
            return format!("{sign}0.0{suffix}");
        };
        if e >= 0 {
            let Ok(shifted) = m.shl(&SmallInt::from(e)) else {
                return format!("{sign}0.0{suffix}");
            };
            (shifted, p10)
        } else {
            let Ok(den) = p10.shl(&SmallInt::from(-e)) else {
                return format!("{sign}0.0{suffix}");
            };
            (m.clone(), den)
        }
    };

    let Ok(mut q) = num.tdiv(&den) else {
        return format!("{sign}0.0{suffix}");
    };
    if let Ok(rem) = num.tmod(&den)
        && let Ok(twice) = rem.shl(&SmallInt::ONE)
        && (twice > den || (twice == den && q.bit_and(&SmallInt::ONE) == SmallInt::ONE))
    {
        q = q.add(&SmallInt::ONE);
    }
    let digits = q.to_string();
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

#[cfg(test)]
mod tests {
    use kayo_hooks::{FloatFormat, SmallInt};

    use super::BigFloat;

    #[test]
    fn p53x12_past_ten_400_and_minus_401_exponents_are_exact() {
        let hi = BigFloat::parse("1.0e400p53x12").expect("parse 1.0e400p53x12");
        assert_eq!(hi.exponent(), Some(SmallInt::from(1328_i64)));

        let lo = BigFloat::parse("1.0e-401p53x12").expect("parse 1.0e-401p53x12");
        assert_eq!(lo.exponent(), Some(SmallInt::from(-1333_i64)));

        let hi_rt = BigFloat::parse(&hi.to_kore_string()).expect("roundtrip hi");
        let lo_rt = BigFloat::parse(&lo.to_kore_string()).expect("roundtrip lo");
        assert_eq!(hi, hi_rt);
        assert_eq!(lo, lo_rt);
    }

    #[test]
    fn p16384x11_box_edge_build_scale_narrow_is_exact() {
        let wide = FloatFormat::new(16_384, 16).expect("p16384x16");
        let target = FloatFormat::new(16_384, 11).expect("p16384x11");
        let s = SmallInt::from(3_i64)
            .shl(&SmallInt::from(16_382_i64))
            .expect("3 * 2^16382");
        let denom = SmallInt::ONE
            .shl(&SmallInt::from(16_383_i64))
            .expect("2^16383");

        let f_s = BigFloat::from_int(&s, wide).expect("int2float s");
        let f_d = BigFloat::from_int(&denom, wide).expect("int2float denom");
        let scaled = f_s.div(&f_d).expect("scale div");
        let narrowed = scaled.round_to(target).expect("narrow to p16384x11");
        assert_eq!(narrowed.to_kore_string(), "1.5p16384x11");
    }
}
