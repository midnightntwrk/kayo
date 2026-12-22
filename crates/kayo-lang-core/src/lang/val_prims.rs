//! Single guarded primitives table.
//!
//! Every partial integer primitive is defined once here as a total function into
//! [`KayoOut`], with its guard checked before any raw host arithmetic.
//! `CoreEval` routes operators and width builtins through this table;
//! `const_eval`, the Native prelude, the Z3 encodings, `eval.kayo`, and
//! `KayoPrelude/Arithmetic.lean` must agree with it, which `kayo selftest prims` checks.
//!
//! Guards, per width class:
//! - `add`/`sub`/`mul`/`trunc_div`/`trunc_rem`/`div`/`mod` on fixed widths compute the exact
//!   mathematical result and fail `int-underflow` below the minimum and `int-overflow` above the
//!   maximum; on unbounded `Int` they never overflow.
//! - `div`/`mod` (Euclidean) and `trunc_div`/`trunc_rem` fail `div-by-zero` on a zero divisor.
//!   `mod` by zero shares that code ([`codes::MOD_ZERO`]); `I64::MIN / -1` is `int-overflow`
//!   ([`codes::I64_MIN_DIV_NEG1`]), while `I64::MIN % -1` is `ok 0`.
//! - `shl`/`shr` are total: a negative count is `0`, a count of at least the bit width shifts every
//!   bit out (`0`, or the sign fill for signed `I64 >>`).
//! - `wrapping_*` are total modulo `2^width`.

use super::{KayoOut, Val};
use crate::lang::core_ir::{BinOp, BuiltinOp, IntWidth};
use crate::lang::u256::KayoU256;
use kayo_native_rt::KayoInt;

/// Well-known failure codes and UB labels shared by every leg.
pub mod codes {
    /// Unlabelled `fail`.
    pub const FAIL: u16 = 0;
    /// `signed-div-overflow` (`div_s` of the signed minimum by `-1`).
    pub const SIGNED_DIV_OVERFLOW: u16 = 1;
    /// `div-by-zero`.
    pub const DIV_ZERO: u16 = 2;
    /// `int-underflow`.
    pub const UNDERFLOW: u16 = 3;
    /// `int-overflow`.
    pub const OVERFLOW: u16 = 4;
    /// `type-mismatch-binop`.
    pub const TYPE_MISMATCH: u16 = 5;
    /// Remainder by zero refuses with the division code.
    pub const MOD_ZERO: u16 = DIV_ZERO;
    /// `I64::MIN / -1` overflows the checked `I64` range.
    pub const I64_MIN_DIV_NEG1: u16 = OVERFLOW;
    /// First code assigned to a dynamically interned name.
    pub const FIRST_DYNAMIC: u16 = 64;

    /// Fixed failure codes and their canonical refusal reasons.
    pub const WELL_KNOWN: [(u16, &str); 6] = [
        (FAIL, "fail"),
        (SIGNED_DIV_OVERFLOW, "signed-div-overflow"),
        (DIV_ZERO, "div-by-zero"),
        (UNDERFLOW, "int-underflow"),
        (OVERFLOW, "int-overflow"),
        (TYPE_MISMATCH, "type-mismatch-binop"),
    ];

    /// Unlabelled `undef`.
    pub const UNDEF: u16 = 0;

    /// Fixed UB labels.
    pub const UNDEF_WELL_KNOWN: [(u16, &str); 1] = [(UNDEF, "undef")];

    /// Canonical refusal reason of well-known failure `code`.
    #[must_use]
    pub fn name(code: u16) -> Option<&'static str> {
        WELL_KNOWN.iter().find(|(c, _)| *c == code).map(|(_, n)| *n)
    }

    /// Well-known failure code of refusal reason `name`.
    #[must_use]
    pub fn of_name(name: &str) -> Option<u16> {
        WELL_KNOWN.iter().find(|(_, n)| *n == name).map(|(c, _)| *c)
    }
}

/// A guarded binary integer primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PrimOp {
    /// `+` (checked).
    Add,
    /// `-` (checked).
    Sub,
    /// `*` (checked).
    Mul,
    /// `/` (Euclidean, checked).
    Div,
    /// `%` (Euclidean, checked).
    Rem,
    /// `<<` (total).
    Shl,
    /// `>>` (total; arithmetic on `I64`).
    Shr,
    /// `W::wrapping_add`.
    WrappingAdd,
    /// `W::wrapping_sub`.
    WrappingSub,
    /// `W::wrapping_mul`.
    WrappingMul,
    /// `W::trunc_div` (rounds toward zero, checked).
    TruncDiv,
    /// `W::trunc_rem` (sign of the dividend, checked).
    TruncRem,
}

impl PrimOp {
    /// Every primitive in table order.
    pub const ALL: [Self; 12] = [
        Self::Add,
        Self::Sub,
        Self::Mul,
        Self::Div,
        Self::Rem,
        Self::Shl,
        Self::Shr,
        Self::WrappingAdd,
        Self::WrappingSub,
        Self::WrappingMul,
        Self::TruncDiv,
        Self::TruncRem,
    ];

    /// Stable table name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Div => "div",
            Self::Rem => "mod",
            Self::Shl => "shl",
            Self::Shr => "shr",
            Self::WrappingAdd => "wrapping_add",
            Self::WrappingSub => "wrapping_sub",
            Self::WrappingMul => "wrapping_mul",
            Self::TruncDiv => "trunc_div",
            Self::TruncRem => "trunc_rem",
        }
    }

    /// The binary operator spelling this primitive, if it is an operator.
    #[must_use]
    pub const fn binop(self) -> Option<BinOp> {
        Some(match self {
            Self::Add => BinOp::Add,
            Self::Sub => BinOp::Sub,
            Self::Mul => BinOp::Mul,
            Self::Div => BinOp::Div,
            Self::Rem => BinOp::Rem,
            Self::Shl => BinOp::Shl,
            Self::Shr => BinOp::Shr,
            Self::WrappingAdd
            | Self::WrappingSub
            | Self::WrappingMul
            | Self::TruncDiv
            | Self::TruncRem => return None,
        })
    }

    /// Source operator symbol (`eval.kayo` spelling) for operator primitives.
    #[must_use]
    pub const fn symbol(self) -> Option<&'static str> {
        Some(match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::Shl => "<<",
            Self::Shr => ">>",
            Self::WrappingAdd
            | Self::WrappingSub
            | Self::WrappingMul
            | Self::TruncDiv
            | Self::TruncRem => return None,
        })
    }

    /// The primitive of binary operator `op`.
    #[must_use]
    pub const fn of_binop(op: BinOp) -> Option<Self> {
        Some(match op {
            BinOp::Add => Self::Add,
            BinOp::Sub => Self::Sub,
            BinOp::Mul => Self::Mul,
            BinOp::Div => Self::Div,
            BinOp::Rem => Self::Rem,
            BinOp::Shl => Self::Shl,
            BinOp::Shr => Self::Shr,
            _ => return None,
        })
    }

    /// The primitive and width of a width-qualified builtin such as `U8::wrapping_add`.
    #[must_use]
    pub const fn of_builtin(op: BuiltinOp) -> Option<(Self, IntWidth)> {
        Some(match op {
            BuiltinOp::IntWrappingAdd(w) => (Self::WrappingAdd, w),
            BuiltinOp::IntWrappingSub(w) => (Self::WrappingSub, w),
            BuiltinOp::IntWrappingMul(w) => (Self::WrappingMul, w),
            BuiltinOp::IntTruncDiv(w) => (Self::TruncDiv, w),
            BuiltinOp::IntTruncRem(w) => (Self::TruncRem, w),
            _ => return None,
        })
    }

    /// Whether this is a shift (whose result keeps the left operand's width).
    #[must_use]
    pub const fn is_shift(self) -> bool {
        matches!(self, Self::Shl | Self::Shr)
    }

    /// Whether the static checker admits this primitive at width `w`.
    ///
    /// Bitwise shifts and wrapping arithmetic require a fixed width.
    #[must_use]
    pub const fn admits(self, w: IntWidth) -> bool {
        !matches!(w, IntWidth::Int)
            || !matches!(
                self,
                Self::Shl | Self::Shr | Self::WrappingAdd | Self::WrappingSub | Self::WrappingMul
            )
    }
}

/// Inclusive bounds of `i128`-carried width `w` (`None` for unbounded `Int`).
const fn bounds(w: IntWidth) -> Option<(i128, i128)> {
    match w {
        IntWidth::U8 => Some((0, 255)),
        IntWidth::U16 => Some((0, 65_535)),
        IntWidth::U32 => Some((0, 4_294_967_295)),
        IntWidth::U64 => Some((0, 18_446_744_073_709_551_615)),
        IntWidth::I64 => Some((-9_223_372_036_854_775_808, 9_223_372_036_854_775_807)),
        IntWidth::U256 => Some((0, i128::MAX)),
        IntWidth::Int => None,
    }
}

/// Range guard on an exact result; `None` is a host-overflowed result whose direction is
/// `below_min`.
const fn checked(w: IntWidth, n: Option<i128>, below_min: bool) -> KayoOut<i128> {
    let Some(n) = n else {
        return KayoOut::Fail(if below_min {
            codes::UNDERFLOW
        } else {
            codes::OVERFLOW
        });
    };
    if let Some((min, max)) = bounds(w) {
        if n < min {
            return KayoOut::Fail(codes::UNDERFLOW);
        }
        if n > max {
            return KayoOut::Fail(codes::OVERFLOW);
        }
    }
    KayoOut::Ok(n)
}

/// Shift count of `b`: negative counts are `0`, large counts saturate at `64`.
fn shift_count(b: i128) -> u32 {
    u32::try_from(b.clamp(0, 64)).unwrap_or(64)
}

/// `op` on `i128`-carried operands of width `w` (`U8`..`U64`, `I64`, and `Int`-tagged carriers).
#[must_use]
pub fn int_i128(op: PrimOp, w: IntWidth, a: i128, b: i128) -> KayoOut<i128> {
    let mask = |n: i128| KayoOut::Ok(super::mask_width(w, n));
    match op {
        PrimOp::Add => checked(w, a.checked_add(b), b < 0),
        PrimOp::Sub => checked(w, a.checked_sub(b), b > 0),
        PrimOp::Mul => checked(w, a.checked_mul(b), (a < 0) != (b < 0)),
        PrimOp::Div | PrimOp::Rem | PrimOp::TruncDiv | PrimOp::TruncRem if b == 0 => {
            KayoOut::Fail(codes::DIV_ZERO)
        }
        PrimOp::Div => checked(w, a.checked_div_euclid(b), false),
        PrimOp::Rem => checked(w, Some(a.wrapping_rem_euclid(b)), false),
        PrimOp::TruncDiv => checked(w, a.checked_div(b), false),
        PrimOp::TruncRem => checked(w, Some(a.wrapping_rem(b)), false),
        PrimOp::Shl => mask(a.wrapping_shl(shift_count(b))),
        PrimOp::Shr => mask(a.wrapping_shr(shift_count(b))),
        PrimOp::WrappingAdd => mask(a.wrapping_add(b)),
        PrimOp::WrappingSub => mask(a.wrapping_sub(b)),
        PrimOp::WrappingMul => mask(a.wrapping_mul(b)),
    }
}

/// `op` on `U256` operands.
#[must_use]
pub fn u256(op: PrimOp, a: KayoU256, b: KayoU256) -> KayoOut<KayoU256> {
    let or = |v: Option<KayoU256>, code: u16| v.map_or(KayoOut::Fail(code), KayoOut::Ok);
    let count = || {
        b.to_u128()
            .and_then(|x| u32::try_from(x).ok())
            .unwrap_or(256)
    };
    match op {
        PrimOp::Add => or(a.checked_add(b), codes::OVERFLOW),
        PrimOp::Sub => or(a.checked_sub(b), codes::UNDERFLOW),
        PrimOp::Mul => or(a.checked_mul(b), codes::OVERFLOW),
        PrimOp::Div | PrimOp::TruncDiv => or(a.checked_div(b), codes::DIV_ZERO),
        PrimOp::Rem | PrimOp::TruncRem => or(a.checked_rem(b), codes::DIV_ZERO),
        PrimOp::Shl => KayoOut::Ok(a.shl(count())),
        PrimOp::Shr => KayoOut::Ok(a.shr(count())),
        PrimOp::WrappingAdd => KayoOut::Ok(a.wrapping_add(b)),
        PrimOp::WrappingSub => KayoOut::Ok(a.wrapping_sub(b)),
        PrimOp::WrappingMul => KayoOut::Ok(a.wrapping_mul(b)),
    }
}

/// `op` on unbounded `Int` operands; `None` for primitives the checker rejects on `Int`.
#[must_use]
pub fn int(op: PrimOp, a: &KayoInt, b: &KayoInt) -> Option<KayoOut<KayoInt>> {
    let (a, b) = (a.clone(), b.clone());
    let or = |v: Option<KayoInt>| v.map_or(KayoOut::Fail(codes::DIV_ZERO), KayoOut::Ok);
    Some(match op {
        PrimOp::Add => KayoOut::Ok(a + b),
        PrimOp::Sub => KayoOut::Ok(a - b),
        PrimOp::Mul => KayoOut::Ok(a * b),
        PrimOp::Div => or(a.checked_div_euclid(b)),
        PrimOp::Rem => or(a.checked_rem_euclid(b)),
        PrimOp::TruncDiv => or(a.trunc_div(b)),
        PrimOp::TruncRem => or(a.trunc_rem(b)),
        PrimOp::Shl
        | PrimOp::Shr
        | PrimOp::WrappingAdd
        | PrimOp::WrappingSub
        | PrimOp::WrappingMul => return None,
    })
}

/// Binary operator `op` on runtime values; `None` when `op` or the operands are outside the table.
#[must_use]
pub fn eval_binop(op: BinOp, lhs: &Val, rhs: &Val) -> Option<KayoOut<Val>> {
    let prim = PrimOp::of_binop(op)?;
    if matches!(lhs, Val::U256(_)) || matches!(rhs, Val::U256(_)) {
        return Some(u256(prim, as_u256(lhs)?, as_u256(rhs)?).map(Val::U256));
    }
    match (lhs, rhs) {
        (Val::Z(l), Val::Z(r)) => int(prim, l, r).map(|o| o.map(Val::Z)),
        (Val::Int(lw, l), Val::Int(rw, r)) => {
            let width = if prim.is_shift() { *lw } else { lw.binary(*rw) };
            Some(int_i128(prim, width, *l, *r).map(|n| Val::Int(width, n)))
        }
        _ => None,
    }
}

/// Width builtin `op` on runtime arguments; `None` when `op` or the arguments are outside the
/// table.
#[must_use]
pub fn eval_builtin(op: BuiltinOp, args: &[Val]) -> Option<KayoOut<Val>> {
    let (prim, width) = PrimOp::of_builtin(op)?;
    let [lhs, rhs] = args else { return None };
    match (width, lhs, rhs) {
        (IntWidth::U256, ..) => Some(u256(prim, as_u256(lhs)?, as_u256(rhs)?).map(Val::U256)),
        (IntWidth::Int, Val::Z(l), Val::Z(r))
            if matches!(prim, PrimOp::TruncDiv | PrimOp::TruncRem) =>
        {
            int(prim, l, r).map(|o| o.map(Val::Z))
        }
        (_, Val::Int(_, l), Val::Int(_, r)) => {
            Some(int_i128(prim, width, *l, *r).map(|n| Val::Int(width, n)))
        }
        _ => None,
    }
}

fn as_u256(v: &Val) -> Option<KayoU256> {
    crate::lang::stdlib_pure::val_as_u256(v)
}

/// Projects a primitive outcome onto the evaluator control flow.
///
/// `fail c` refuses with the canonical reason of `c`, `stuck` with `stuck`,
/// and `undef l` with `undef:<l>`.
#[must_use]
pub fn into_flow(out: KayoOut<Val>) -> super::EvalFlow {
    use super::EvalFlow;
    match out {
        KayoOut::Ok(v) => EvalFlow::Ok(v),
        KayoOut::Fail(c) => EvalFlow::Refused(codes::name(c).unwrap_or("fail").to_owned()),
        KayoOut::Stuck => EvalFlow::Refused(super::STUCK_REFUSAL.to_owned()),
        KayoOut::Undef(l) => EvalFlow::Refused(format!(
            "{}{}",
            super::UNDEF_REFUSAL_PREFIX,
            codes::UNDEF_WELL_KNOWN
                .iter()
                .find(|(c, _)| *c == l)
                .map_or("undef", |(_, n)| *n)
        )),
    }
}
