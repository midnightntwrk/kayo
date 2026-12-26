//! Encode closed queries only. Checks carry their path condition so an untaken
//! branch cannot invalidate a law or hide a counterexample.
use super::{
    E, FW, Mode, Query, SmtArithOp, SmtBoolOp, SmtBvOp, SmtCmpOp, SmtFloatBinOp, SmtFloatUnaryOp,
    SmtOption, SmtSort, W,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;
const U256_MAX_DEC: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639935";
const U256_MOD_DEC: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639936";
fn fmt_smt_int(n: i128) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

fn arithmetic(op: SmtArithOp, a: &str, b: &str) -> String {
    match op {
        SmtArithOp::Add => format!("(+ {a} {b})"),
        SmtArithOp::Sub => format!("(- {a} {b})"),
        SmtArithOp::Mul => format!("(* {a} {b})"),
        SmtArithOp::Div => format!("(div {a} {b})"),
        SmtArithOp::Rem => format!("(mod {a} {b})"),
        SmtArithOp::TruncDiv | SmtArithOp::TruncRem => {
            let result = if op == SmtArithOp::TruncDiv {
                "q"
            } else {
                "(- n (* d q))"
            };
            format!(
                "(let ((n {a}) (d {b})) (let ((m (div (abs n) (abs d)))) (let ((q (ite (= (< n 0) (< d 0)) m (- m)))) {result})))"
            )
        }
    }
}

fn refusal_code(w: W, op: SmtArithOp, val: &str, rhs: &str) -> String {
    use kayo_lang_core::lang::val::prims::codes::{DIV_ZERO, OVERFLOW, UNDERFLOW};
    let min = if w == W::I64 {
        fmt_smt_int(i64::MIN.into())
    } else {
        "0".into()
    };
    let direction = format!("(ite (< {val} {min}) {UNDERFLOW} {OVERFLOW})");
    match op {
        SmtArithOp::Div | SmtArithOp::Rem | SmtArithOp::TruncDiv | SmtArithOp::TruncRem => {
            format!("(ite (= {rhs} 0) {DIV_ZERO} {direction})")
        }
        _ => direction,
    }
}

/// Refusal code of `undef(label)`: injective in the label and above every primitive code.
fn undef_code(label: &str) -> String {
    let digits = label
        .bytes()
        .fold("0".to_owned(), |n, b| format!("(+ (* {n} 256) {b})"));
    format!("(+ 65536 {digits})")
}

fn mask_smt(width: W, value: &str) -> String {
    match width {
        W::Int => value.to_owned(),
        W::I64 => format!(
            "(- (mod (+ {value} 9223372036854775808) 18446744073709551616) 9223372036854775808)"
        ),
        W::U256 => format!("(mod {value} {U256_MOD_DEC})"),
        w => format!(
            "(mod {value} {})",
            1_u128 << w.bit_width().unwrap_or_default()
        ),
    }
}

fn range(w: W, x: &str) -> String {
    let (lo, hi) = match w {
        W::Int => return "true".into(),
        W::I64 => (fmt_smt_int(i64::MIN.into()), i64::MAX.to_string()),
        W::U256 => ("0".into(), U256_MAX_DEC.into()),
        W::U8 | W::U16 | W::U32 | W::U64 => (
            "0".into(),
            ((1_u128 << w.bit_width().unwrap_or_default()) - 1).to_string(),
        ),
    };
    format!("(<= {lo} {x} {hi})")
}

const fn bv_bits(w: W) -> u32 {
    match w {
        W::U8 => 8,
        W::U16 => 16,
        W::U32 => 32,
        W::U256 => 256,
        W::U64 | W::I64 | W::Int => 64,
    }
}

fn bv_signed_min_dec(n: u32) -> String {
    if n >= 128 {
        kayo_lang_core::lang::u256::KayoU256::ONE.shl(n - 1).to_dec_string()
    } else {
        (1_u128 << (n - 1)).to_string()
    }
}

fn bv_unsigned_max_dec(n: u32) -> String {
    if n >= 128 {
        kayo_lang_core::lang::u256::KayoU256::ONE
            .shl(n)
            .wrapping_sub(kayo_lang_core::lang::u256::KayoU256::ONE)
            .to_dec_string()
    } else {
        ((1_u128 << n) - 1).to_string()
    }
}

fn bv_count_steps(n: u32) -> Vec<u32> {
    let mut steps = Vec::new();
    let mut s = n / 2;
    while s >= 1 {
        steps.push(s);
        s /= 2;
    }
    steps
}

fn bv_clz_ctz(n: u32, x: &str, tag: usize, leading: bool) -> String {
    let mut out = format!("(let ((kx{tag}_0 {x}) (kn{tag}_0 0)) ");
    let steps = bv_count_steps(n);
    for (i, s) in steps.iter().enumerate() {
        let (prev, next) = (i, i + 1);
        let (cond, shifted) = if leading {
            (
                format!("(= ((_ extract {} {}) kx{tag}_{prev}) (_ bv0 {s}))", n - 1, n - s),
                format!("(bvshl kx{tag}_{prev} (_ bv{s} {n}))"),
            )
        } else {
            (
                format!("(= ((_ extract {} 0) kx{tag}_{prev}) (_ bv0 {s}))", s - 1),
                format!("(bvlshr kx{tag}_{prev} (_ bv{s} {n}))"),
            )
        };
        let _ = write!(
            out,
            "(let ((kx{tag}_{next} (ite {cond} {shifted} kx{tag}_{prev})) (kn{tag}_{next} (+ kn{tag}_{prev} (ite {cond} {s} 0)))) "
        );
    }
    let last = steps.len();
    let _ = write!(out, "(ite (= kx{tag}_0 (_ bv0 {n})) {n} kn{tag}_{last})");
    out.push_str(&")".repeat(last + 1));
    out
}

fn bv_popcnt(n: u32, x: &str, tag: usize) -> String {
    let terms = (0..n)
        .map(|i| format!("(bv2int ((_ extract {i} {i}) kp{tag}))"))
        .collect::<Vec<_>>()
        .join(" ");
    format!("(let ((kp{tag} {x})) (+ {terms}))")
}

#[derive(Default)]
pub(super) struct Encoder {
    text: String,
    pub(super) checks: Vec<(W, String, String, String)>,
    bv_names: usize,
}

/// Default Z3 resource limit folded into deterministic SMT scripts and Z3 CAS keys.
pub const Z3_DEFAULT_RLIMIT: u64 = 5_000_000;

/// Schema version of the SMT-LIB2 encoder folded into Z3 CAS keys.
///
/// Version 12 covers path-conditioned `?` definedness (`SmtExpr::Partial`) and overlap pairs
/// that share variant-keyed state payload inputs; version 13 adds `undef(label)`
/// (`SmtExpr::Undef`) alongside them; version 14 defines unsigned inputs
/// read only as bits by bitvector constants.
pub const Z3_ENC_VERSION: u32 = 14;

/// Operation label of the definedness check emitted for an `SmtExpr::Partial` (`?`).
const TRY_CHECK_OP: &str = "try";

/// Refusal code of a failed `?`: the rule is disabled and dispatch falls through, as in
/// `core_eval`, rather than aborting with a runtime error.
const TRY_REFUSAL: &str = "0";

fn fmt_float_lit(w: FW, bits: u64) -> String {
    match w {
        FW::F32 => {
            let b = bits & 0xFFFF_FFFF;
            if ((b >> 23) & 0xFF) == 0xFF && (b & 0x7F_FFFF) != 0 {
                return "(_ NaN 8 24)".to_owned();
            }
            let sign = (b >> 31) & 1;
            let exp = (b >> 23) & 0xFF;
            let frac = b & 0x7F_FFFF;
            format!("(fp #b{sign:01b} #b{exp:08b} #b{frac:023b})")
        }
        FW::F64 => {
            if ((bits >> 52) & 0x7FF) == 0x7FF && (bits & 0x000F_FFFF_FFFF_FFFF) != 0 {
                return "(_ NaN 11 53)".to_owned();
            }
            let sign = (bits >> 63) & 1;
            let exp = (bits >> 52) & 0x7FF;
            let frac = bits & 0x000F_FFFF_FFFF_FFFF;
            format!("(fp #b{sign:01b} #b{exp:011b} #b{frac:052b})")
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn expr_uses_floats(e: &E) -> bool {
    match e {
        E::Var(_, SmtSort::Float(_))
        | E::FloatLit(..)
        | E::FloatUnary(..)
        | E::FloatBin(..)
        | E::Apply(_, SmtSort::Float(_), _) => true,
        E::Var(..) | E::IntLit(..) | E::BoolLit(_) | E::Optional(SmtOption::None(_)) => false,
        E::Outcome(xs) | E::Apply(_, _, xs) | E::Bv(_, _, _, xs) => {
            xs.iter().any(expr_uses_floats)
        }
        E::Exists(vars, body) => {
            vars.iter().any(|(_, s)| matches!(s, SmtSort::Float(_))) || expr_uses_floats(body)
        }
        E::Not(a)
        | E::Optional(SmtOption::Some(a) | SmtOption::Payload(a))
        | E::Coerce(_, _, a)
        | E::Undef(_, a) => expr_uses_floats(a),
        E::Bits(_, _, a, b)
        | E::BoolBin(_, a, b)
        | E::Cmp(_, a, b)
        | E::Arith(_, _, _, a, b)
        | E::Partial {
            value: a,
            defined: b,
        } => expr_uses_floats(a) || expr_uses_floats(b),
        E::Ite(c, a, b) => expr_uses_floats(c) || expr_uses_floats(a) || expr_uses_floats(b),
        E::Let(_, s, a, b) => {
            matches!(s, SmtSort::Float(_)) || expr_uses_floats(a) || expr_uses_floats(b)
        }
    }
}

fn query_uses_floats(q: &Query) -> bool {
    q.inputs.iter().any(|(_, s)| matches!(s, SmtSort::Float(_)))
        || q.functions.iter().any(|(_, ps, r)| {
            matches!(r, SmtSort::Float(_))
                || ps.iter().any(|p| matches!(p, SmtSort::Float(_)))
        })
        || q.guards.iter().any(expr_uses_floats)
        || q.updates.iter().any(|(t, v)| {
            t.as_ref().is_some_and(expr_uses_floats) || expr_uses_floats(v)
        })
        || q.goal.as_ref().is_some_and(expr_uses_floats)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Reading {
    Bits,
    Integer,
}

#[derive(Default)]
struct Readings(BTreeMap<usize, Reading>);

impl Readings {
    fn of(q: &Query) -> Self {
        let mut readings = Self::default();
        let updates = q
            .updates
            .iter()
            .flat_map(|(target, e)| target.iter().chain(std::iter::once(e)));
        for e in q.guards.iter().chain(updates).chain(&q.goal) {
            readings.collect(e, Reading::Integer);
        }
        readings
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn collect(&mut self, e: &E, at: Reading) {
        use Reading::{Bits, Integer};
        match e {
            E::Var(id, _) => {
                let strongest = self.0.entry(id.0).or_insert(at);
                *strongest = at.max(*strongest);
            }
            E::IntLit(..) | E::FloatLit(..) | E::BoolLit(_) | E::Optional(SmtOption::None(_)) => {}
            E::Bv(_, op, _, args) => {
                for (i, a) in args.iter().enumerate() {
                    let read = match op {
                        SmtBvOp::DivS | SmtBvOp::Sext => Integer,
                        SmtBvOp::RemS if i == 1 => Integer,
                        SmtBvOp::RemS
                        | SmtBvOp::Clz
                        | SmtBvOp::Ctz
                        | SmtBvOp::Popcnt
                        | SmtBvOp::Rotl
                        | SmtBvOp::Rotr
                        | SmtBvOp::LtS
                        | SmtBvOp::LeS
                        | SmtBvOp::GtS
                        | SmtBvOp::GeS
                        | SmtBvOp::ShrSMasked
                        | SmtBvOp::ShrSSat => Bits,
                    };
                    self.collect(a, read);
                }
            }
            E::Bits(_, _, a, b) => {
                self.collect(a, Bits);
                self.collect(b, Bits);
            }
            E::FloatUnary(SmtFloatUnaryOp::FromBits, _, a) => self.collect(a, Bits),
            E::Outcome(es) | E::Apply(_, _, es) => {
                for a in es {
                    self.collect(a, Integer);
                }
            }
            E::Not(a) | E::FloatUnary(_, _, a) | E::Coerce(_, _, a) => self.collect(a, Integer),
            E::BoolBin(_, a, b)
            | E::Cmp(_, a, b)
            | E::Arith(_, _, _, a, b)
            | E::FloatBin(_, _, a, b) => {
                self.collect(a, Integer);
                self.collect(b, Integer);
            }
            E::Exists(_, a)
            | E::Optional(SmtOption::Some(a) | SmtOption::Payload(a))
            | E::Undef(_, a) => self.collect(a, at),
            E::Ite(c, a, b) => {
                self.collect(c, Integer);
                self.collect(a, at);
                self.collect(b, at);
            }
            E::Let(id, _, value, body) => {
                self.collect(body, at);
                let bound = self.0.get(&id.0).copied().unwrap_or(Integer);
                self.collect(value, bound);
            }
            E::Partial { value, defined } => {
                self.collect(defined, Integer);
                self.collect(value, at);
            }
        }
    }

    fn bitvector_input(&self, id: usize, sort: SmtSort) -> Option<u32> {
        match sort {
            SmtSort::Int(w @ (W::U8 | W::U16 | W::U32 | W::U64 | W::U256)) => {
                (self.0.get(&id) == Some(&Reading::Bits)).then(|| bv_bits(w))
            }
            SmtSort::Int(W::I64 | W::Int) | SmtSort::Bool | SmtSort::Float(_) => None,
        }
    }
}

const SMT_FLOAT_HELPERS: &str = "\
(define-fun kayo_f32_to_bv ((x Float32)) (_ BitVec 32) (ite (fp.isNaN x) #x7fc00000 (fp.to_ieee_bv x)))
(define-fun kayo_f64_to_bv ((x Float64)) (_ BitVec 64) (ite (fp.isNaN x) #x7ff8000000000000 (fp.to_ieee_bv x)))
(define-fun kayo_f32_key ((x Float32)) (_ BitVec 32) (let ((b (kayo_f32_to_bv x))) (ite (= ((_ extract 31 31) b) #b1) (bvnot b) (bvxor b #x80000000))))
(define-fun kayo_f64_key ((x Float64)) (_ BitVec 64) (let ((b (kayo_f64_to_bv x))) (ite (= ((_ extract 63 63) b) #b1) (bvnot b) (bvxor b #x8000000000000000))))
";

fn smt_sort_name(s: SmtSort) -> &'static str {
    match s {
        SmtSort::Bool => "Bool",
        SmtSort::Int(_) => "Int",
        SmtSort::Float(FW::F32) => "Float32",
        SmtSort::Float(FW::F64) => "Float64",
    }
}

fn smt_input_sort(s: SmtSort) -> &'static str {
    match s {
        SmtSort::Bool | SmtSort::Int(_) => "Int",
        SmtSort::Float(FW::F32) => "Float32",
        SmtSort::Float(FW::F64) => "Float64",
    }
}

fn smt_input_bounds(s: SmtSort, x: &str) -> String {
    match s {
        SmtSort::Bool => format!("(<= 0 {x} 1)"),
        SmtSort::Int(w) => range(w, x),
        SmtSort::Float(_) => "true".to_owned(),
    }
}

impl Encoder {
    pub(super) fn new(q: &Query) -> Self {
        let mut enc = Self::declare(q);
        for guard in &q.guards {
            let g = enc.expr(guard, "true");
            enc.require_defined();
            let _ = writeln!(enc.text, "(assert {g})");
        }
        enc
    }

    fn declare(q: &Query) -> Self {
        let mut enc = Self {
            text: format!(
                "(set-logic ALL)\n(set-option :smt.random_seed 0)\n(set-option :rlimit {Z3_DEFAULT_RLIMIT})\n(declare-datatype Opt ((none) (some (payload Int))))\n"
            ),
            checks: vec![],
            bv_names: 0,
        };
        if query_uses_floats(q) {
            enc.text.push_str(SMT_FLOAT_HELPERS);
        }
        for (id, (_, args, ret)) in q.functions.iter().enumerate() {
            let params = args
                .iter()
                .copied()
                .map(smt_sort_name)
                .collect::<Vec<_>>()
                .join(" ");
            let _ = writeln!(
                enc.text,
                "(declare-fun uf{id} ({params}) {})",
                smt_sort_name(*ret)
            );
        }
        let strings = q
            .functions
            .iter()
            .enumerate()
            .filter(|(_, (name, ..))| name.starts_with("str:"))
            .map(|(id, _)| format!("uf{id}"))
            .collect::<Vec<_>>();
        if strings.len() > 1 {
            let _ = writeln!(enc.text, "(assert (distinct {}))", strings.join(" "));
        }
        let readings = Readings::of(q);
        for (id, sort) in &q.inputs {
            let x = format!("v{}", id.0);
            let bounds = smt_input_bounds(*sort, &x);
            let _ = writeln!(enc.text, "(declare-const {x} {})", smt_input_sort(*sort));
            if let Some(bits) = readings.bitvector_input(id.0, *sort) {
                let b = format!("b{}", id.0);
                let _ = writeln!(
                    enc.text,
                    "(declare-const {b} (_ BitVec {bits}))\n(assert (= {x} (bv2int {b})))"
                );
            } else if bounds != "true" {
                let _ = writeln!(enc.text, "(assert {bounds})");
            }
        }
        enc
    }

    fn require_defined(&mut self) {
        for (_, _, check, _) in self.checks.drain(..) {
            let _ = writeln!(self.text, "(assert {check})");
        }
    }

    fn property_term(&mut self, e: &E, path: &str) -> String {
        match e {
            E::Outcome(stages) => {
                // 0 permits fallback, 1 commits, 2..4 abort dispatch with the first runtime error.
                let mut next = "1".to_owned();
                for stage in stages.iter().rev() {
                    let start = self.checks.len();
                    let test = self.expr(stage, "true");
                    next = format!("(ite {test} {next} 0)");
                    for (_, _, check, refusal) in self.checks.drain(start..).rev() {
                        next = format!("(ite {check} {next} {refusal})");
                    }
                }
                next
            }
            E::Exists(vars, e) => {
                let mut names = String::new();
                let mut guards = String::new();
                for (id, sort) in vars {
                    let x = format!("v{}", id.0);
                    let bounds = smt_input_bounds(*sort, &x);
                    let _ = write!(names, "({x} {})", smt_input_sort(*sort));
                    let _ = write!(guards, "{bounds} ");
                }
                format!("(exists ({names}) (and {guards}{}))", self.expr(e, path))
            }
            E::Bits(op, width, lhs, rhs) => {
                let name = match op {
                    super::BinOp::BitAnd => "bvand",
                    super::BinOp::BitOr => "bvor",
                    super::BinOp::BitXor => "bvxor",
                    _ => unreachable!(),
                };
                let w = if *width == W::U256 {
                    256
                } else {
                    width.bit_width().expect("sized")
                };
                let (a, b) = (self.expr(lhs, path), self.expr(rhs, path));
                format!("(bv2int ({name} ((_ int2bv {w}) {a}) ((_ int2bv {w}) {b})))")
            }
            _ => unreachable!(),
        }
    }

    fn bv(&mut self, mode: Mode, op: SmtBvOp, width: W, args: &[E], path: &str) -> String {
        let bits = bv_bits(width);
        let vals = args.iter().map(|arg| self.expr(arg, path)).collect::<Vec<_>>();
        let lhs = vals.first().cloned().unwrap_or_else(|| "0".to_owned());
        let rhs = vals.get(1).cloned().unwrap_or_else(|| "0".to_owned());
        let bv_lhs = format!("((_ int2bv {bits}) {lhs})");
        let bv_rhs = format!("((_ int2bv {bits}) {rhs})");
        let tag = self.bv_names;
        self.bv_names += 1;
        let width_lit = format!("(_ bv{bits} {bits})");
        let (val, defined, refusal) = match op {
            SmtBvOp::Clz => (bv_clz_ctz(bits, &bv_lhs, tag, true), None, None),
            SmtBvOp::Ctz => (bv_clz_ctz(bits, &bv_lhs, tag, false), None, None),
            SmtBvOp::Popcnt => (bv_popcnt(bits, &bv_lhs, tag), None, None),
            SmtBvOp::Rotl | SmtBvOp::Rotr => {
                let (first, second) = if op == SmtBvOp::Rotl {
                    ("bvshl", "bvlshr")
                } else {
                    ("bvlshr", "bvshl")
                };
                (
                    format!(
                        "(let ((kx{tag} {bv_lhs}) (kr{tag} (bvurem {bv_rhs} {width_lit}))) (bv2int (bvor ({first} kx{tag} kr{tag}) ({second} kx{tag} (bvsub {width_lit} kr{tag})))))"
                    ),
                    None,
                    None,
                )
            }
            SmtBvOp::LtS => (format!("(bvslt {bv_lhs} {bv_rhs})"), None, None),
            SmtBvOp::LeS => (format!("(bvsle {bv_lhs} {bv_rhs})"), None, None),
            SmtBvOp::GtS => (format!("(bvsgt {bv_lhs} {bv_rhs})"), None, None),
            SmtBvOp::GeS => (format!("(bvsge {bv_lhs} {bv_rhs})"), None, None),
            SmtBvOp::DivS => (
                format!("(bv2int (bvsdiv {bv_lhs} {bv_rhs}))"),
                Some(format!(
                    "(and (distinct {rhs} 0) (not (and (= {lhs} {}) (= {rhs} {}))))",
                    bv_signed_min_dec(bits),
                    bv_unsigned_max_dec(bits)
                )),
                Some(format!("(ite (= {rhs} 0) 2 4)")),
            ),
            SmtBvOp::RemS => (
                format!("(bv2int (bvsrem {bv_lhs} {bv_rhs}))"),
                Some(format!("(distinct {rhs} 0)")),
                Some("2".to_owned()),
            ),
            SmtBvOp::ShrSMasked => (
                format!("(bv2int (bvashr {bv_lhs} (bvurem {bv_rhs} {width_lit})))"),
                None,
                None,
            ),
            SmtBvOp::ShrSSat => (
                format!(
                    "(let ((ky{tag} {bv_rhs})) (bv2int (bvashr {bv_lhs} (ite (bvuge ky{tag} {width_lit}) (_ bv{} {bits}) ky{tag}))))",
                    bits - 1
                ),
                None,
                None,
            ),
            SmtBvOp::Sext => {
                let shift = format!("((_ int2bv {bits}) (- {bits} {rhs}))");
                (
                    format!(
                        "(ite (>= {rhs} {bits}) {lhs} (bv2int (bvashr (bvshl {bv_lhs} {shift}) {shift})))"
                    ),
                    Some(format!("(distinct {rhs} 0)")),
                    Some("4".to_owned()),
                )
            }
        };
        let Some(defined) = defined else {
            return val;
        };
        match mode {
            Mode::Optional => format!("(ite {defined} (some {val}) none)"),
            Mode::Wrapping => val,
            Mode::Checked => {
                self.checks.push((
                    width,
                    format!("{width:?}::{op:?}"),
                    format!("(=> {path} {defined})"),
                    refusal.unwrap_or_else(|| "4".to_owned()),
                ));
                val
            }
        }
    }

    #[expect(clippy::too_many_lines, reason = "exhaustive SMT-LIB2 expression emitter")]
    pub(super) fn expr(&mut self, e: &E, path: &str) -> String {
        match e {
            E::Apply(id, _, args) => {
                if args.is_empty() {
                    return format!("uf{id}");
                }
                let values = args
                    .iter()
                    .map(|a| self.expr(a, path))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!("(uf{id} {values})")
            }
            E::Outcome(_) | E::Exists(..) | E::Bits(..) => self.property_term(e, path),
            E::Var(id, _) => format!("v{}", id.0),
            E::IntLit(n, _) => n
                .strip_prefix('-')
                .map_or_else(|| n.clone(), |m| format!("(- {m})")),
            E::FloatLit(fw, bits) => fmt_float_lit(*fw, *bits),
            E::BoolLit(b) => b.to_string(),
            E::FloatUnary(op, fw, a) => {
                let x = self.expr(a, path);
                match op {
                    SmtFloatUnaryOp::FromBits => match fw {
                        FW::F32 => format!("((_ to_fp 8 24) ((_ int2bv 32) {x}))"),
                        FW::F64 => format!("((_ to_fp 11 53) ((_ int2bv 64) {x}))"),
                    },
                    SmtFloatUnaryOp::ToBits => match fw {
                        FW::F32 => format!("(bv2int (kayo_f32_to_bv {x}))"),
                        FW::F64 => format!("(bv2int (kayo_f64_to_bv {x}))"),
                    },
                    SmtFloatUnaryOp::IsNaN => format!("(fp.isNaN {x})"),
                    SmtFloatUnaryOp::IsInfinite => format!("(fp.isInfinite {x})"),
                    SmtFloatUnaryOp::Neg => format!("(fp.neg {x})"),
                    SmtFloatUnaryOp::Abs => format!("(fp.abs {x})"),
                    SmtFloatUnaryOp::Sqrt => format!("(fp.sqrt RNE {x})"),
                    SmtFloatUnaryOp::ToF64 => format!("((_ to_fp 11 53) RNE {x})"),
                    SmtFloatUnaryOp::ToF32 => format!("((_ to_fp 8 24) RNE {x})"),
                }
            }
            E::FloatBin(op, _, a, b) => {
                let lhs = self.expr(a, path);
                let rhs = self.expr(b, path);
                match op {
                    SmtFloatBinOp::Add => format!("(fp.add RNE {lhs} {rhs})"),
                    SmtFloatBinOp::Sub => format!("(fp.sub RNE {lhs} {rhs})"),
                    SmtFloatBinOp::Mul => format!("(fp.mul RNE {lhs} {rhs})"),
                    SmtFloatBinOp::Div => format!("(fp.div RNE {lhs} {rhs})"),
                    SmtFloatBinOp::Rem => format!("(fp.rem {lhs} {rhs})"),
                    SmtFloatBinOp::IeeeEq => format!("(fp.eq {lhs} {rhs})"),
                    SmtFloatBinOp::IeeeLt => format!("(fp.lt {lhs} {rhs})"),
                    SmtFloatBinOp::IeeeLe => format!("(fp.leq {lhs} {rhs})"),
                    SmtFloatBinOp::IeeeGt => format!("(fp.gt {lhs} {rhs})"),
                    SmtFloatBinOp::IeeeGe => format!("(fp.geq {lhs} {rhs})"),
                }
            }
            E::Not(a) => format!("(not {})", self.expr(a, path)),
            E::BoolBin(op, a, b) => {
                let lhs = self.expr(a, path);
                let (op, condition) = match op {
                    SmtBoolOp::And => ("and", lhs.clone()),
                    SmtBoolOp::Implies => ("=>", lhs.clone()),
                    SmtBoolOp::Or => ("or", format!("(not {lhs})")),
                };
                let rhs = self.expr(b, &format!("(and {path} {condition})"));
                format!("({op} {lhs} {rhs})")
            }
            E::Cmp(op, a, b) => {
                if let Some(fw) = a.sort().float_width() {
                    let lhs = self.expr(a, path);
                    let rhs = self.expr(b, path);
                    let key = match fw {
                        FW::F32 => "kayo_f32_key",
                        FW::F64 => "kayo_f64_key",
                    };
                    return match op {
                        SmtCmpOp::Eq => format!("(= {lhs} {rhs})"),
                        SmtCmpOp::Ne => format!("(distinct {lhs} {rhs})"),
                        SmtCmpOp::Lt => format!("(bvult ({key} {lhs}) ({key} {rhs}))"),
                        SmtCmpOp::Le => format!("(bvule ({key} {lhs}) ({key} {rhs}))"),
                        SmtCmpOp::Gt => format!("(bvugt ({key} {lhs}) ({key} {rhs}))"),
                        SmtCmpOp::Ge => format!("(bvuge ({key} {lhs}) ({key} {rhs}))"),
                    };
                }
                let op = match op {
                    SmtCmpOp::Eq => "=",
                    SmtCmpOp::Ne => "distinct",
                    SmtCmpOp::Lt => "<",
                    SmtCmpOp::Le => "<=",
                    SmtCmpOp::Gt => ">",
                    SmtCmpOp::Ge => ">=",
                };
                format!("({op} {} {})", self.expr(a, path), self.expr(b, path))
            }
            E::Optional(SmtOption::None(_)) => "none".into(),
            E::Optional(SmtOption::Some(x)) => format!("(some {})", self.expr(x, path)),
            E::Optional(SmtOption::Payload(x)) => format!("(payload {})", self.expr(x, path)),
            E::Arith(mode, op, w, a, b) => {
                let (lhs, rhs) = (self.expr(a, path), self.expr(b, path));
                let val = arithmetic(*op, &lhs, &rhs);
                let bounds = range(*w, &val);
                let defined = match op {
                    SmtArithOp::Div
                    | SmtArithOp::Rem
                    | SmtArithOp::TruncDiv
                    | SmtArithOp::TruncRem => {
                        if *w == W::Int {
                            format!("(distinct {rhs} 0)")
                        } else {
                            format!("(and (distinct {rhs} 0) {bounds})")
                        }
                    }
                    SmtArithOp::Add | SmtArithOp::Sub | SmtArithOp::Mul => bounds,
                };
                match mode {
                    Mode::Wrapping => mask_smt(*w, &val),
                    Mode::Optional => format!("(ite {defined} (some {val}) none)"),
                    Mode::Checked => {
                        if defined == "true" {
                            return val;
                        }
                        let refusal = refusal_code(*w, *op, &val, &rhs);
                        self.checks.push((
                            *w,
                            format!("{w:?}::{op:?}"),
                            format!("(=> {path} {defined})"),
                            refusal,
                        ));
                        val
                    }
                }
            }
            E::Coerce(src, dst, a) => {
                // UF applications have unbounded SMT Int sort. Interpret the
                // value at the declared source width before converting it.
                let x = mask_smt(*src, &self.expr(a, path));
                mask_smt(*dst, &x)
            }
            E::Ite(c, a, b) => {
                let c = self.expr(c, path);
                let lhs = self.expr(a, &format!("(and {path} {c})"));
                let rhs = self.expr(b, &format!("(and {path} (not {c}))"));
                format!("(ite {c} {lhs} {rhs})")
            }
            E::Undef(label, value) => {
                let value = self.expr(value, path);
                self.checks.push((
                    W::Int,
                    format!("{}{label}", kayo_lang_core::lang::val::UNDEF_REFUSAL_PREFIX),
                    format!("(not {path})"),
                    undef_code(label),
                ));
                value
            }
            E::Bv(mode, op, w, args) => self.bv(*mode, *op, *w, args, path),
            E::Let(id, _, a, b) => {
                let lhs = self.expr(a, path);
                let bind = |body: &str| format!("(let ((v{} {lhs})) {body})", id.0);
                let first = self.checks.len();
                let rhs = self.expr(b, path);
                for (_, _, check, refusal) in &mut self.checks[first..] {
                    *refusal = bind(refusal);
                    *check = bind(check);
                }
                bind(&rhs)
            }
            E::Partial { value, defined } => {
                let defined = self.expr(defined, path);
                self.checks.push((
                    W::Int,
                    TRY_CHECK_OP.to_owned(),
                    format!("(=> {path} {defined})"),
                    TRY_REFUSAL.to_owned(),
                ));
                self.expr(value, &format!("(and {path} {defined})"))
            }
        }
    }
}

impl Query {
    #[doc(hidden)]
    #[must_use]
    pub fn script(&self) -> String {
        let mut enc = Encoder::new(self);
        let mut post = Vec::new();
        for (target, expr) in &self.updates {
            let val = enc.expr(expr, "true");
            if let Some(var) = target {
                let lhs = enc.expr(var, "true");
                post.push(format!("(= {lhs} {val})"));
            }
            enc.require_defined();
        }
        for eq in post {
            let _ = writeln!(enc.text, "(assert {eq})");
        }
        if let Some(goal) = &self.goal {
            let val = enc.expr(goal, "true");
            let _ = write!(enc.text, "(assert (not (and {val}");
            for (_, _, check, _) in enc.checks {
                let _ = write!(enc.text, " {check}");
            }
            enc.text.push_str(")))\n");
        }
        enc.text
    }

    /// Ordered SMT variable names (`v{id}`) matching the query's declared inputs.
    #[doc(hidden)]
    #[must_use]
    pub fn input_names(&self) -> Vec<String> {
        self.inputs.iter().map(|(id, _)| format!("v{}", id.0)).collect()
    }

    /// Emits a premises-only SMT script for vacuity detection.
    ///
    /// Returns `Some(script)` when the query has explicit preconditions (`guards`, or a top-level
    /// `lhs ==> rhs` implication chain — including through `let` bindings and nested `A ==> (B ==> C)`)
    /// whose joint satisfiability should be verified before accepting an `unsat` proof as non-vacuous.
    #[doc(hidden)]
    #[must_use]
    pub fn premises_only_script(&self) -> Option<String> {
        let antecedent = self
            .goal
            .as_ref()
            .and_then(extract_implication_premises);
        if self.guards.is_empty() && self.updates.is_empty() && antecedent.is_none() {
            return None;
        }
        let mut enc = Encoder::new(self);
        let mut post = vec![];
        for (target, expr) in &self.updates {
            let val = enc.expr(expr, "true");
            if let Some(var) = target {
                let lhs = enc.expr(var, "true");
                post.push(format!("(= {lhs} {val})"));
            }
            enc.require_defined();
        }
        for eq in post {
            let _ = writeln!(enc.text, "(assert {eq})");
        }
        if let Some(ant) = &antecedent {
            let val = enc.expr(ant, "true");
            enc.require_defined();
            let _ = writeln!(enc.text, "(assert {val})");
        }
        Some(enc.text)
    }

    /// Emits a rule-guards-only SMT script (without the law's implication antecedent), so
    /// multi-case `Steps` proofs can distinguish genuinely dead rules from rules that are merely
    /// disjoint from a state-specific law antecedent.
    #[doc(hidden)]
    #[must_use]
    pub fn rule_guards_only_script(&self) -> Option<String> {
        if self.guards.is_empty() && self.updates.is_empty() {
            return None;
        }
        let mut enc = Encoder::new(self);
        let mut post = vec![];
        for (target, expr) in &self.updates {
            let val = enc.expr(expr, "true");
            if let Some(var) = target {
                let lhs = enc.expr(var, "true");
                post.push(format!("(= {lhs} {val})"));
            }
            enc.require_defined();
        }
        for eq in post {
            let _ = writeln!(enc.text, "(assert {eq})");
        }
        Some(enc.text)
    }

    #[doc(hidden)]
    #[must_use]
    pub fn bounds(&self) -> Vec<(String, String)> {
        let mut enc = Encoder::declare(self);
        let mut out = vec![];
        for (e, guard) in self
            .guards
            .iter()
            .map(|g| (g, true))
            .chain(self.updates.iter().map(|(_, e)| (e, false)))
        {
            let value = enc.expr(e, "true");
            for (_width, op, check, _) in enc.checks.drain(..) {
                // A failing `?` disables the rule; it is not an arithmetic bound to prove.
                if op == TRY_CHECK_OP {
                    continue;
                }
                if !op.starts_with(kayo_lang_core::lang::val::UNDEF_REFUSAL_PREFIX) {
                    out.push((op, format!("{}(assert (not {check}))\n", enc.text)));
                }
                let _ = writeln!(enc.text, "(assert {check})");
            }
            if guard {
                let _ = writeln!(enc.text, "(assert {value})");
            }
        }
        out
    }

    // Top-level checked writes constrain the successful transition relation.
    // Do not prove laws by assuming that a narrower intermediate (for example,
    // U8 addition widened into an Int tape) silently succeeded.
    #[doc(hidden)]
    #[must_use]
    pub fn intermediate_safety(&self) -> Option<String> {
        let mut enc = Encoder::new(self);
        for (target, e) in &self.updates {
            enc.expr(e, "true");
            let outer_pushes_check = matches!(
                e,
                E::Arith(Mode::Checked, op, w, _, _)
                    if *w != W::Int
                        || matches!(
                            op,
                            SmtArithOp::Div
                                | SmtArithOp::Rem
                                | SmtArithOp::TruncDiv
                                | SmtArithOp::TruncRem
                        )
            ) || matches!(
                e,
                E::Bv(Mode::Checked, SmtBvOp::DivS | SmtBvOp::RemS | SmtBvOp::Sext, ..)
            );
            if target.is_some() && outer_pushes_check {
                enc.checks.pop();
            }
        }
        if enc.checks.is_empty() {
            return None;
        }
        enc.text.push_str("(assert (not (and");
        for (_, _, check, _) in enc.checks {
            let _ = write!(enc.text, " {check}");
        }
        enc.text.push_str(")))\n");
        Some(enc.text)
    }
}

/// Recursively peels chained implications (`A ==> (B ==> C)`), enclosing `let` bindings,
/// conditional branches (`if c { P1 ==> Q1 } else { P2 ==> Q2 }`), and conjunctions of
/// implications into a joint premise expression whose satisfiability verifies non-vacuity.
///
/// An expression returning `None` is an *unconditional* obligation (effective premise `true`),
/// so `And(P ==> Q, Unconditional)` returns `None` (never vacuous) and
/// `Ite(c, P ==> Q, Unconditional)` returns `Some(Ite(c, P, true))` (vacuous only if BOTH
/// `c && P` and `!c` are unsatisfiable).
fn extract_implication_premises(e: &E) -> Option<E> {
    match e {
        E::Let(id, sort, val, body) => {
            let inner = extract_implication_premises(body)?;
            Some(E::Let(*id, *sort, val.clone(), Box::new(inner)))
        }
        E::BoolBin(SmtBoolOp::Implies, lhs, rhs) => {
            if let Some(more) = extract_implication_premises(rhs) {
                Some(E::BoolBin(SmtBoolOp::And, lhs.clone(), Box::new(more)))
            } else {
                Some((**lhs).clone())
            }
        }
        E::BoolBin(SmtBoolOp::And, a, b) => match (
            extract_implication_premises(a),
            extract_implication_premises(b),
        ) {
            (Some(pa), Some(pb)) => Some(E::BoolBin(SmtBoolOp::Or, Box::new(pa), Box::new(pb))),
            _ => None,
        },
        E::Ite(cond, then_e, else_e) => match (
            extract_implication_premises(then_e),
            extract_implication_premises(else_e),
        ) {
            (None, None) => None,
            (pt, pe) => Some(E::Ite(
                cond.clone(),
                Box::new(pt.unwrap_or(E::BoolLit(true))),
                Box::new(pe.unwrap_or(E::BoolLit(true))),
            )),
        },
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::{Plan, Query};

    fn law_query(law: &str) -> Query {
        let core = kayo_lang_core::lang::elaborate_spec(law).expect("spec");
        let (plan, _) = Plan::lower(&core);
        plan.laws[0].cases.as_ref().expect("lowered")[0].1.clone()
    }

    #[test]
    fn only_inputs_read_as_bits_are_bitvector_constants() {
        for (law, expected) in [
            ("U32::lt_s(a, b) || U32::clz(b) > 3", [true, true]),
            ("U32::lt_s(a, b) || a > 3", [false, true]),
            ("U32::lt_s(U32::wrapping_add(a, 1), b)", [false, true]),
            ("let x = a; let y = x; U32::lt_s(y, b)", [true, true]),
            ("let x = a; let y = x; U32::lt_s(y, b) || x > 3", [false, true]),
            ("U32::lt_s(if a > 3 { b } else { 1 }, 3)", [false, true]),
            ("U32::rem_s(a, b) == 0", [true, false]),
            ("U32::div_s(a, b) == 0", [false, false]),
            ("U32::sext(a, 3) == 0 || U32::ge_s(b, 1)", [false, true]),
            ("a > b", [false, false]),
        ] {
            let query = law_query(&format!("law l: forall a: U32, b: U32. {law};"));
            let script = query.script();
            for ((id, _), bits) in query.inputs.iter().zip(expected) {
                let id = id.0;
                let declared = if bits {
                    format!("(declare-const b{id} (_ BitVec 32))\n(assert (= v{id} (bv2int b{id})))\n")
                } else {
                    format!("(assert (<= 0 v{id} 4294967295))\n")
                };
                let declared = format!("(declare-const v{id} Int)\n{declared}");
                assert!(script.contains(&declared), "{law}: {script}");
            }
        }
    }
}
