//! Guarded primitive outcomes for Z3.
//!
//! [`bv_outcome_term`] lowers one [`PrimOp`] to pure `QF_BV` as a single bit-vector
//! `tag ++ payload`: an 8-bit `Out` tag (`0 = ok`, `1 = fail`, `2 = stuck`, `3 = undef`)
//! followed by a payload of `max(width, 16)` bits holding the value or the `u16` code.
//! Every partial operation tests its guard before the raw `bvudiv`/`bvsdiv`/`bvurem`/`bvsrem`,
//! so Z3's total `bvudiv x 0` never reaches a result.
//! [`lia_outcome`] exposes the prover's own `QF_LIA` lowering of the same primitive.

use super::emit::Encoder;
use super::{E, Mode, Query, W, arith_builtin};
use kayo_lang_core::lang::core_ir::{BuiltinOp, IntWidth};
use kayo_lang_core::lang::val::prims::{PrimOp, codes};

/// Operand bit width of `w` in `QF_BV`; `None` for unbounded `Int`.
#[must_use]
pub const fn bv_bits(w: IntWidth) -> Option<u32> {
    match w {
        IntWidth::U8 => Some(8),
        IntWidth::U16 => Some(16),
        IntWidth::U32 => Some(32),
        IntWidth::U64 | IntWidth::I64 => Some(64),
        IntWidth::U256 => Some(256),
        IntWidth::Int => None,
    }
}

/// Payload bit width of an outcome at width `w`: the operand width, at least 16 for codes.
#[must_use]
pub const fn payload_bits(w: IntWidth) -> Option<u32> {
    match bv_bits(w) {
        Some(n) if n < 16 => Some(16),
        other => other,
    }
}

/// Bit width of the whole `tag ++ payload` outcome vector at width `w`.
#[must_use]
pub const fn outcome_bits(w: IntWidth) -> Option<u32> {
    match payload_bits(w) {
        Some(p) => Some(8 + p),
        None => None,
    }
}

/// `QF_BV` literal of the unsigned decimal `value` at `bits` bits.
#[must_use]
pub fn bv_lit(value: &str, bits: u32) -> String {
    format!("(_ bv{value} {bits})")
}

struct Bv {
    n: u32,
    payload: u32,
    signed: bool,
}

impl Bv {
    fn ok(&self, v: &str) -> String {
        format!(
            "(concat #x00 ((_ zero_extend {}) {v}))",
            self.payload - self.n
        )
    }

    fn fail(&self, code: u16) -> String {
        format!("(concat #x01 {})", bv_lit(&code.to_string(), self.payload))
    }

    fn ext(&self, x: &str, m: u32) -> String {
        let kind = if self.signed {
            "sign_extend"
        } else {
            "zero_extend"
        };
        format!("((_ {kind} {}) {x})", m - self.n)
    }

    fn zero(&self) -> String {
        bv_lit("0", self.n)
    }

    /// `checked_int`: `r` is an exact `m`-bit two's-complement result.
    fn checked(&self, r: &str, m: u32) -> String {
        let (min, max) = if self.signed {
            (
                self.ext(&bv_lit("9223372036854775808", 64), m),
                self.ext(&bv_lit("9223372036854775807", 64), m),
            )
        } else {
            (
                bv_lit("0", m),
                self.ext(&format!("(bvnot {})", self.zero()), m),
            )
        };
        format!(
            "(let ((kr {r})) (ite (bvslt kr {min}) {} (ite (bvsgt kr {max}) {} {})))",
            self.fail(codes::UNDERFLOW),
            self.fail(codes::OVERFLOW),
            self.ok(&format!("((_ extract {} 0) kr)", self.n - 1)),
        )
    }

    fn nonzero(&self, b: &str, body: &str) -> String {
        format!(
            "(ite (= {b} {}) {} {body})",
            self.zero(),
            self.fail(codes::DIV_ZERO)
        )
    }

    /// Signed division family in `n + 2` bits: `(A, B, q, r)` bound for `body`.
    fn signed_div(&self, a: &str, b: &str, body: &str) -> String {
        let m = self.n + 2;
        format!(
            "(let ((ka {}) (kb {})) (let ((kq (bvsdiv ka kb)) (km (bvsrem ka kb))) {body}))",
            self.ext(a, m),
            self.ext(b, m)
        )
    }
}

/// `QF_BV` outcome term of `op` at width `w` over operand terms `a`, `b` of [`bv_bits`] bits.
///
/// `None` for unbounded `Int` and for primitives the checker rejects at `w`.
#[must_use]
pub fn bv_outcome_term(op: PrimOp, w: IntWidth, lhs: &str, rhs: &str) -> Option<String> {
    if !op.admits(w) {
        return None;
    }
    let bv = Bv {
        n: bv_bits(w)?,
        payload: payload_bits(w)?,
        signed: w == IntWidth::I64,
    };
    let bits = bv.n;
    let wide = |f: &str, width: u32| format!("({f} {} {})", bv.ext(lhs, width), bv.ext(rhs, width));
    Some(match op {
        PrimOp::Add => bv.checked(&wide("bvadd", bits + 2), bits + 2),
        PrimOp::Sub => bv.checked(&wide("bvsub", bits + 2), bits + 2),
        PrimOp::Mul => bv.checked(&wide("bvmul", 2 * bits + 2), 2 * bits + 2),
        PrimOp::WrappingAdd => bv.ok(&format!("(bvadd {lhs} {rhs})")),
        PrimOp::WrappingSub => bv.ok(&format!("(bvsub {lhs} {rhs})")),
        PrimOp::WrappingMul => bv.ok(&format!("(bvmul {lhs} {rhs})")),
        PrimOp::Div | PrimOp::Rem | PrimOp::TruncDiv | PrimOp::TruncRem if !bv.signed => {
            let raw = if matches!(op, PrimOp::Div | PrimOp::TruncDiv) {
                "bvudiv"
            } else {
                "bvurem"
            };
            bv.nonzero(rhs, &bv.ok(&format!("({raw} {lhs} {rhs})")))
        }
        PrimOp::Div => {
            let width = bits + 2;
            let (zero, one) = (bv_lit("0", width), bv_lit("1", width));
            let quot = format!(
                "(ite (bvslt km {zero}) (ite (bvsgt kb {zero}) (bvsub kq {one}) (bvadd kq {one})) kq)"
            );
            bv.nonzero(rhs, &bv.signed_div(lhs, rhs, &bv.checked(&quot, width)))
        }
        PrimOp::Rem => {
            let width = bits + 2;
            let zero = bv_lit("0", width);
            let rem = format!(
                "(ite (bvslt km {zero}) (ite (bvsgt kb {zero}) (bvadd km kb) (bvsub km kb)) km)"
            );
            bv.nonzero(rhs, &bv.signed_div(lhs, rhs, &bv.checked(&rem, width)))
        }
        PrimOp::TruncDiv => bv.nonzero(rhs, &bv.signed_div(lhs, rhs, &bv.checked("kq", bits + 2))),
        PrimOp::TruncRem => bv.nonzero(rhs, &bv.signed_div(lhs, rhs, &bv.checked("km", bits + 2))),
        PrimOp::Shl | PrimOp::Shr => {
            let raw = match (op, bv.signed) {
                (PrimOp::Shl, _) => "bvshl",
                (_, false) => "bvlshr",
                (_, true) => "bvashr",
            };
            let shifted = format!("({raw} {lhs} {rhs})");
            if bv.signed {
                bv.ok(&format!(
                    "(ite (bvslt {rhs} {}) {lhs} {shifted})",
                    bv.zero()
                ))
            } else {
                bv.ok(&shifted)
            }
        }
    })
}

/// The prover's `QF_LIA` lowering of one primitive application to integer literals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiaOutcome {
    /// Conjunction of every definedness check.
    pub defined: String,
    /// Result value when `defined` holds.
    pub value: String,
    /// Refusal code of the first failing check (a [`codes`] value).
    pub refusal: String,
}

/// Lowers `op` at width `w` on signed decimal literals `a`, `b` through the prover's encoder.
///
/// `None` when the prover does not lower the primitive (shifts).
#[must_use]
pub fn lia_outcome(op: PrimOp, w: IntWidth, a: &str, b: &str) -> Option<LiaOutcome> {
    let lit = |v: &str| E::IntLit(v.to_owned(), w);
    let e = if let Some(bop) = op.binop() {
        E::binary(bop, lit(a), lit(b))?
    } else {
        let builtin = match op {
            PrimOp::WrappingAdd => BuiltinOp::IntWrappingAdd(w),
            PrimOp::WrappingSub => BuiltinOp::IntWrappingSub(w),
            PrimOp::WrappingMul => BuiltinOp::IntWrappingMul(w),
            PrimOp::TruncDiv => BuiltinOp::IntTruncDiv(w),
            PrimOp::TruncRem => BuiltinOp::IntTruncRem(w),
            _ => return None,
        };
        let (mode, sop) = arith_builtin(builtin)?;
        E::Arith(mode, sop, w, lit(a).into(), lit(b).into())
    };
    if matches!(e, E::Arith(Mode::Optional, ..)) {
        return None;
    }
    let mut enc = Encoder::new(&Query::default());
    let value = enc.expr(&e, "true");
    let checks: Vec<(W, String, String, String)> = std::mem::take(&mut enc.checks);
    let mut defined = String::from("(and true");
    let mut refusal = String::from("0");
    for (_, _, check, code) in checks.iter().rev() {
        refusal = format!("(ite {check} {refusal} {code})");
    }
    for (_, _, check, _) in &checks {
        defined.push(' ');
        defined.push_str(check);
    }
    defined.push(')');
    Some(LiaOutcome {
        defined,
        value,
        refusal,
    })
}
