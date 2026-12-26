//! Two's-complement fixed-width bit builtins (`clz`, `ctz`, `popcnt`, `rotl`, `rotr`, `lt_s`,
//! `le_s`, `gt_s`, `ge_s`, `div_s`, `rem_s`, `checked_div_s`, `checked_rem_s`, `shr_s_masked`,
//! `shr_s_sat`, `sext`) on `U8`/`U16`/`U32`/`U64`/`U256`.
//!
//! * `CoreEval` is checked exhaustively on `U8` against a Rust `u8`/`i8` reference model.
//! * Native is checked exhaustively on `U8` through a checksum program compared against `CoreEval`.
//! * The self-hosted evaluator (`semantics/kayo-lang/spec`) is checked exhaustively on unary `U8`
//!   ops and on a boundary grid for binary ops and every wider width.
//! * Symbolic KORE is checked on boundary vectors for every width.
//! * Z3 proves/refutes exact `QF_BV`-style laws.
//! * `Int`/`I64` receivers are refused statically with `builtin-width-unsupported`.

use std::collections::BTreeMap;
use std::path::PathBuf;

use kayo_dsl::lang::builtin::{BuiltinOp, FIXED_WIDTH_BIT_OPS};
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, canonicalize_val, compare_cases, evaluate_core_leg_with_limits,
};
use kayo_dsl::lang::core_eval::{EvalOutcome, NormativeLimits, Val, eval_fn_with_coverage, eval_program};
use kayo_dsl::lang::core_ir::{CoreProgram, IntWidth};
use kayo_dsl::lang::elaborate_spec;
use kayo_dsl::lang::project::load_project_with_overrides;
use kayo_dsl::lang::prove::{LawProofStatus, prove_core_laws_with_z3, z3_available};
use kayo_dsl::lang::stdlib_pure::eval_fixed_width_op;
use kayo_dsl::lang::u256::KayoU256;
use kayo_dsl::lang::val::EvalFlow;

const UNARY: [&str; 3] = ["clz", "ctz", "popcnt"];
const BINARY: [&str; 13] = [
    "rotl",
    "rotr",
    "lt_s",
    "le_s",
    "gt_s",
    "ge_s",
    "div_s",
    "rem_s",
    "checked_div_s",
    "checked_rem_s",
    "shr_s_masked",
    "shr_s_sat",
    "sext",
];

/// `U32` sign-extension source widths probed on every carrier (0 refuses, >= width is identity).
const SEXT_COUNTS: [&str; 14] = [
    "0", "1", "4", "7", "8", "9", "15", "16", "31", "32", "63", "64", "255", "256",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn op_of(w: IntWidth, name: &str) -> Option<BuiltinOp> {
    Some(match name {
        "clz" => BuiltinOp::IntClz(w),
        "ctz" => BuiltinOp::IntCtz(w),
        "popcnt" => BuiltinOp::IntPopcnt(w),
        "rotl" => BuiltinOp::IntRotl(w),
        "rotr" => BuiltinOp::IntRotr(w),
        "lt_s" => BuiltinOp::IntLtS(w),
        "le_s" => BuiltinOp::IntLeS(w),
        "gt_s" => BuiltinOp::IntGtS(w),
        "ge_s" => BuiltinOp::IntGeS(w),
        "div_s" => BuiltinOp::IntDivS(w),
        "rem_s" => BuiltinOp::IntRemS(w),
        "checked_div_s" => BuiltinOp::IntCheckedDivS(w),
        "checked_rem_s" => BuiltinOp::IntCheckedRemS(w),
        "shr_s_masked" => BuiltinOp::IntShrSMasked(w),
        "shr_s_sat" => BuiltinOp::IntShrSSat(w),
        "sext" => BuiltinOp::IntSext(w),
        _ => return None,
    })
}

fn observe(flow: EvalFlow) -> Result<Val, String> {
    match flow {
        EvalFlow::Ok(v) => Ok(v),
        EvalFlow::Refused(code) => Err(code),
        EvalFlow::PropNone => Err("prop-none".to_owned()),
        EvalFlow::PropErr(v) => Err(format!("prop-err:{v:?}")),
        EvalFlow::Incomplete(r) => Err(format!("incomplete:{r}")),
        EvalFlow::SoundnessFault(r) => panic!("soundness fault: {r}"),
    }
}

fn u8v(x: u8) -> Val {
    Val::Int(IntWidth::U8, i128::from(x))
}

fn i8v(x: i8) -> Val {
    u8v(u8::from_ne_bytes(x.to_ne_bytes()))
}

fn small(x: u32) -> Val {
    u8v(u8::try_from(x).expect("bit count fits in U8"))
}

/// Rust reference model for the `U8` instance (D1: `rem_s(INT_MIN, -1) = 0`).
fn reference_u8(op: &str, a: u8, b: u8) -> Result<Val, String> {
    let sa = i8::from_ne_bytes([a]);
    let sb = i8::from_ne_bytes([b]);
    let refuse = |code: &str| Err(code.to_owned());
    match op {
        "clz" => Ok(small(a.leading_zeros())),
        "ctz" => Ok(small(a.trailing_zeros())),
        "popcnt" => Ok(small(a.count_ones())),
        "rotl" => Ok(u8v(a.rotate_left(u32::from(b % 8)))),
        "rotr" => Ok(u8v(a.rotate_right(u32::from(b % 8)))),
        "lt_s" => Ok(Val::Bool(sa < sb)),
        "le_s" => Ok(Val::Bool(sa <= sb)),
        "gt_s" => Ok(Val::Bool(sa > sb)),
        "ge_s" => Ok(Val::Bool(sa >= sb)),
        "div_s" => match (sb, sa.checked_div(sb)) {
            (0, _) => refuse("div-by-zero"),
            (_, None) => refuse("signed-div-overflow"),
            (_, Some(q)) => Ok(i8v(q)),
        },
        "rem_s" if sb == 0 => refuse("div-by-zero"),
        "rem_s" => Ok(i8v(sa.wrapping_rem(sb))),
        "checked_div_s" => Ok(sa
            .checked_div(sb)
            .map_or(Val::None, |q| Val::Some(Box::new(i8v(q))))),
        "checked_rem_s" if sb == 0 => Ok(Val::None),
        "checked_rem_s" => Ok(Val::Some(Box::new(i8v(sa.wrapping_rem(sb))))),
        "shr_s_masked" => Ok(i8v(sa >> (b % 8))),
        "shr_s_sat" => Ok(i8v(sa >> b.min(7))),
        "sext" if b == 0 => refuse("sext-zero-width"),
        "sext" if b >= 8 => Ok(u8v(a)),
        "sext" => {
            let sh = 8 - b;
            Ok(i8v(i8::from_ne_bytes([a << sh]) >> sh))
        }
        other => panic!("unknown op {other}"),
    }
}

fn core_eval_u8(op: &str, a: u8, b: u8) -> Result<Val, String> {
    let builtin = op_of(IntWidth::U8, op).expect("fixed-width op");
    let args = if UNARY.contains(&op) {
        vec![u8v(a)]
    } else if op == "sext" {
        vec![u8v(a), Val::Int(IntWidth::U32, i128::from(b))]
    } else {
        vec![u8v(a), u8v(b)]
    };
    observe(eval_fixed_width_op(builtin, IntWidth::U8, &args))
}

#[test]
fn fixed_width_op_table_is_complete() {
    let mut all: Vec<&str> = UNARY.iter().chain(BINARY.iter()).copied().collect();
    all.sort_unstable();
    let mut table: Vec<&str> = FIXED_WIDTH_BIT_OPS.to_vec();
    table.sort_unstable();
    assert_eq!(all, table);
    for w in [IntWidth::U8, IntWidth::U16, IntWidth::U32, IntWidth::U64, IntWidth::U256] {
        assert!(w.supports_fixed_width_bits());
        for name in FIXED_WIDTH_BIT_OPS {
            let op = op_of(w, name).expect("op");
            assert_eq!(op.fixed_width_bit_op(), Some(w));
            assert_eq!(op.fixed_width_op_name(), Some(*name));
        }
    }
    assert!(!IntWidth::Int.supports_fixed_width_bits());
    assert!(!IntWidth::I64.supports_fixed_width_bits());
}

#[test]
fn fixed_width_u8_core_eval_matches_twos_complement_reference_exhaustively() {
    let mut checked = 0usize;
    for a in 0..=u8::MAX {
        for op in UNARY {
            assert_eq!(core_eval_u8(op, a, 0), reference_u8(op, a, 0), "U8::{op}({a})");
            checked += 1;
        }
        for b in 0..=u8::MAX {
            for op in BINARY {
                assert_eq!(
                    core_eval_u8(op, a, b),
                    reference_u8(op, a, b),
                    "U8::{op}({a}, {b})"
                );
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 256 * 3 + 256 * 256 * 13);
}

#[test]
fn fixed_width_d1_and_boundary_vectors_on_wide_carriers() {
    let ev = |w: IntWidth, op: &str, args: Vec<Val>| {
        observe(eval_fixed_width_op(op_of(w, op).expect("op"), w, &args))
    };
    let int = |w: IntWidth, x: i128| Val::Int(w, x);
    // D1: rem_s(INT_MIN, -1) = 0; div_s(INT_MIN, -1) refuses; checked variants return None.
    for (w, min, neg1) in [
        (IntWidth::U16, 0x8000, 0xFFFF),
        (IntWidth::U32, 0x8000_0000, 0xFFFF_FFFF),
        (IntWidth::U64, 0x8000_0000_0000_0000, 0xFFFF_FFFF_FFFF_FFFF),
    ] {
        let args = || vec![int(w, min), int(w, neg1)];
        assert_eq!(ev(w, "rem_s", args()), Ok(int(w, 0)), "{w:?}");
        assert_eq!(ev(w, "checked_rem_s", args()), Ok(Val::Some(Box::new(int(w, 0)))));
        assert_eq!(ev(w, "div_s", args()), Err("signed-div-overflow".to_owned()));
        assert_eq!(ev(w, "checked_div_s", args()), Ok(Val::None));
        assert_eq!(ev(w, "div_s", vec![int(w, 1), int(w, 0)]), Err("div-by-zero".to_owned()));
        assert_eq!(ev(w, "clz", vec![int(w, 0)]), Ok(int(w, i128::from(w.bit_width().expect("bits")))));
        assert_eq!(ev(w, "lt_s", args()), Ok(Val::Bool(true)));
        assert_eq!(ev(w, "shr_s_sat", vec![int(w, min), int(w, neg1)]), Ok(int(w, neg1)));
        assert_eq!(ev(w, "rotl", vec![int(w, min), int(w, 1)]), Ok(int(w, 1)));
        assert_eq!(
            ev(w, "sext", vec![int(w, 0x80), Val::Int(IntWidth::U32, 8)]),
            Ok(int(w, neg1 - 0x7F))
        );
    }
    let u = |s: &str| Val::U256(KayoU256::from_str_radix(s, 10).expect("u256"));
    let min256 = "57896044618658097711785492504343953926634992332820282019728792003956564819968";
    let neg1 = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
    let w = IntWidth::U256;
    assert_eq!(ev(w, "rem_s", vec![u(min256), u(neg1)]), Ok(u("0")));
    assert_eq!(ev(w, "div_s", vec![u(min256), u(neg1)]), Err("signed-div-overflow".to_owned()));
    assert_eq!(ev(w, "checked_div_s", vec![u(min256), u(neg1)]), Ok(Val::None));
    assert_eq!(ev(w, "clz", vec![u("1")]), Ok(u("255")));
    assert_eq!(ev(w, "ctz", vec![u("0")]), Ok(u("256")));
    assert_eq!(ev(w, "popcnt", vec![u(neg1)]), Ok(u("256")));
    assert_eq!(ev(w, "rotr", vec![u("1"), u("1")]), Ok(u(min256)));
    assert_eq!(ev(w, "lt_s", vec![u(neg1), u("0")]), Ok(Val::Bool(true)));
    assert_eq!(ev(w, "shr_s_masked", vec![u(min256), u("255")]), Ok(u(neg1)));
    assert_eq!(ev(w, "sext", vec![u("255"), Val::Int(IntWidth::U32, 8)]), Ok(u(neg1)));
    assert_eq!(
        ev(w, "sext", vec![u("255"), Val::Int(IntWidth::U32, 0)]),
        Err("sext-zero-width".to_owned())
    );
}

#[test]
fn fixed_width_int_and_i64_receivers_are_refused_statically() {
    for src in [
        "fn f(x: Int) -> Int { Int::clz(x) }",
        "fn f(x: I64) -> I64 { I64::rotl(x, 1) }",
        "fn f(x: I64, y: I64) -> Bool { I64::lt_s(x, y) }",
        "fn f(x: Int) -> Int { Int::sext(x, 8) }",
    ] {
        let err = elaborate_spec(src).expect_err(src);
        assert_eq!(err.refusal_code(), Some("builtin-width-unsupported"), "{src}: {err}");
    }
    let ok = elaborate_spec(
        "fn f(x: U32, y: U32) -> Option<U32> { U32::checked_div_s(x, y) } \
         fn g(x: U8) -> U8 { U8::sext(x, 4) }",
    );
    assert!(ok.is_ok(), "{:?}", ok.err());
}

#[test]
fn fixed_width_refusing_ops_are_bounds_checked_and_may_refuse() {
    let core = elaborate_spec(
        "fn bad(a: U8, b: U8) -> U8 { U8::div_s(a, b) } \
         fn bad_rem(a: U8, b: U8) -> U8 { U8::rem_s(a, b) } \
         fn bad_sext(a: U8, n: U32) -> U8 { U8::sext(a, n) }",
    )
    .expect("elaborate");
    let (smt_plan, _) = kayo_dsl::lang::smt_ir::Plan::lower(&core);
    for (name, codes) in [
        ("bad", &["div-by-zero", "signed-div-overflow"][..]),
        ("bad_rem", &["div-by-zero"][..]),
        ("bad_sext", &["sext-zero-width"][..]),
    ] {
        let location = format!("fn {name}");
        assert!(
            smt_plan.bounds.iter().any(|(loc, _)| *loc == location),
            "{location} has no SMT bounds check (unsupported: {:?})",
            smt_plan.unsupported_bounds
        );
        let ef = &core.fn_effects[name];
        assert!(ef.may_refuse, "{name}: {ef:?}");
        for code in codes {
            assert!(ef.refusal_codes.contains(*code), "{name} lacks `{code}`: {ef:?}");
        }
    }
}

/// Calls that evaluate all 65,536 operand pairs, which exceed the default limit.
const U8_EXHAUSTIVE_CALL_FUEL: u64 = 10_000_000;

const U8_EXHAUSTIVE_SPEC: &str = r"
fn bit(b: Bool) -> U64 { if b { 1 } else { 0 } }
fn opt(o: Option<U8>) -> U64 {
    match o {
        Option::Some(v) => U8::to_u64(v) + 1,
        Option::None => 0,
    }
}
fn mix(acc: U64, v: U64) -> U64 { U64::wrapping_add(U64::wrapping_mul(acc, 1000003), v) }
fn unary(acc: U64, a: U8) -> U64 {
    mix(mix(mix(acc, U8::to_u64(U8::clz(a))), U8::to_u64(U8::ctz(a))), U8::to_u64(U8::popcnt(a)))
}
fn pair(a: U8, b: U8) -> U64 {
    let s0 = mix(0, U8::to_u64(U8::rotl(a, b)));
    let s1 = mix(s0, U8::to_u64(U8::rotr(a, b)));
    let s2 = mix(s1, bit(U8::lt_s(a, b)));
    let s3 = mix(s2, bit(U8::le_s(a, b)));
    let s4 = mix(s3, bit(U8::gt_s(a, b)));
    let s5 = mix(s4, bit(U8::ge_s(a, b)));
    let s6 = mix(s5, opt(U8::checked_div_s(a, b)));
    let s7 = mix(s6, opt(U8::checked_rem_s(a, b)));
    let s8 = mix(s7, U8::to_u64(U8::shr_s_masked(a, b)));
    let s9 = mix(s8, U8::to_u64(U8::shr_s_sat(a, b)));
    let s10 = match U8::checked_div_s(a, b) {
        Option::Some(_) => mix(s9, U8::to_u64(U8::div_s(a, b))),
        Option::None => s9,
    };
    let s11 = if b == 0 { s10 } else { mix(s10, U8::to_u64(U8::rem_s(a, b))) };
    if b == 0 { s11 } else { mix(s11, U8::to_u64(U8::sext(a, U8::to_u32(b)))) }
}
partial fn b_lo(a: U8, hi: U32, lo: U32, acc: U64) -> U64 {
    if lo > 15 { acc } else { b_lo(a, hi, lo + 1, mix(acc, pair(a, U32::to_u8(hi * 16 + lo)))) }
}
partial fn b_hi(a: U8, hi: U32, acc: U64) -> U64 {
    if hi > 15 { acc } else { b_hi(a, hi + 1, b_lo(a, hi, 0, acc)) }
}
partial fn a_lo(hi: U32, lo: U32, acc: U64) -> U64 {
    if lo > 15 {
        acc
    } else {
        let x = U32::to_u8(hi * 16 + lo);
        a_lo(hi, lo + 1, b_hi(x, 0, unary(acc, x)))
    }
}
partial fn a_hi(hi: U32, acc: U64) -> U64 {
    if hi > 15 { acc } else { a_hi(hi + 1, a_lo(hi, 0, acc)) }
}
test t_u8_exhaustive { a_hi(0, 0) }
";

#[test]
fn fixed_width_u8_native_matches_core_eval_exhaustively() {
    let core = elaborate_spec(U8_EXHAUSTIVE_SPEC).expect("spec");
    let run = |leg, call_fuel| {
        let limits = NormativeLimits {
            call_fuel,
            ..NormativeLimits::DEFAULT
        };
        evaluate_core_leg_with_limits(leg, &core, &BTreeMap::new(), limits)
    };
    for leg in [CompareLeg::CoreEval, CompareLeg::Native] {
        let short = run(leg, NormativeLimits::DEFAULT_CALL_FUEL);
        assert!(matches!(short, CanonicalOutcome::Incomplete { .. }), "{leg:?}: {short:?}");
    }
    let reference = run(CompareLeg::CoreEval, U8_EXHAUSTIVE_CALL_FUEL);
    assert!(matches!(reference, CanonicalOutcome::Finished { .. }), "{reference:?}");
    assert_eq!(run(CompareLeg::Native, U8_EXHAUSTIVE_CALL_FUEL), reference);
}

const BOUNDARY_SPEC: &str = r"
fn u16_vec() -> (U16, (U16, (U16, (U16, (Bool, (U16, (Option<U16>, (U16, U16)))))))) {
    (U16::clz(1), (U16::ctz(32768), (U16::popcnt(65535), (U16::rotl(32769, 17),
    (U16::lt_s(32768, 32767), (U16::rem_s(32768, 65535), (U16::checked_div_s(32768, 65535),
    (U16::shr_s_masked(32768, 17), U16::sext(255, 8)))))))))
}
fn u32_vec() -> (U32, (U32, (U32, (U32, (Bool, (U32, (Option<U32>, (U32, U32)))))))) {
    (U32::clz(1), (U32::ctz(2147483648), (U32::popcnt(4294967295), (U32::rotr(1, 1),
    (U32::ge_s(4294967295, 0), (U32::div_s(4294967295, 2), (U32::checked_rem_s(7, 0),
    (U32::shr_s_sat(2147483648, 100), U32::sext(128, 8)))))))))
}
fn u64_vec() -> (U64, (U64, (U64, (U64, (Bool, (U64, (Option<U64>, (U64, U64)))))))) {
    (U64::clz(1), (U64::ctz(0), (U64::popcnt(18446744073709551615), (U64::rotl(9223372036854775808, 1),
    (U64::le_s(9223372036854775808, 9223372036854775807), (U64::rem_s(9223372036854775808, 18446744073709551615),
    (U64::checked_div_s(9223372036854775808, 18446744073709551615),
    (U64::shr_s_masked(9223372036854775808, 63), U64::sext(32768, 16)))))))))
}
fn u256_vec() -> (U256, (U256, (U256, (U256, (Bool, (U256, (U256, U256))))))) {
    let neg1 = U256::wrapping_sub(0, 1);
    let min = U256::rotr(1, 1);
    (U256::clz(1), (U256::ctz(0), (U256::popcnt(neg1), (U256::rotl(min, 1),
    (U256::gt_s(1, neg1), (U256::rem_s(min, neg1), (U256::shr_s_sat(min, 255), U256::sext(255, 8))))))))
}
fn u8_vec() -> (U8, (U8, (U8, (Bool, (U8, (Option<U8>, U8)))))) {
    (U8::clz(0), (U8::ctz(128), (U8::rotl(129, 9), (U8::gt_s(127, 128),
    (U8::rem_s(128, 255), (U8::checked_div_s(128, 255), U8::sext(15, 4)))))))
}
test t_fixed_width_boundary {
    (u8_vec(), (u16_vec(), (u32_vec(), (u64_vec(), u256_vec()))))
}
";

#[test]
fn fixed_width_boundary_vectors_agree_across_core_eval_native_and_symbolic() {
    let cases = vec![(
        "fixed_width_boundary".to_owned(),
        PathBuf::from("fixed_width_boundary.kayo"),
        BOUNDARY_SPEC.to_owned(),
    )];
    let legs = [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic];
    let report = compare_cases(&cases, &legs);
    assert!(report.is_consistent(), "{}", report.render_text());
    for name in ["core-eval", "native", "symbolic"] {
        let counts = &report.summaries[name];
        assert_eq!(counts.runtime_agree, 1, "leg {name}: {}", report.render_text());
        assert_eq!(
            (counts.incomplete, counts.disagree, counts.error),
            (0, 0, 0),
            "leg {name}: {}",
            report.render_text()
        );
    }
}

fn hosted_spec() -> CoreProgram {
    let spec = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let project = load_project_with_overrides(&spec, &BTreeMap::new()).expect("load spec");
    check_and_elaborate(&project.program).expect("elaborate spec")
}

fn hosted_probe(hosted: &CoreProgram, w: &str, op: &str, args: &[&str]) -> String {
    let list: Vec<Val> = args
        .iter()
        .map(|s| Val::Z(s.parse().expect("decimal")))
        .collect();
    let out = eval_fn_with_coverage(
        hosted,
        "eval_fixed_width_probe",
        vec![Val::str(w), Val::str(op), Val::List(list.into())],
        &BTreeMap::new(),
    )
    .0;
    match out {
        EvalOutcome::Finished(Val::Str(s)) => s.to_string(),
        other => format!("host:{other:?}"),
    }
}

fn rust_probe(w: IntWidth, op: &str, args: &[&str]) -> String {
    let vals: Vec<Val> = args
        .iter()
        .enumerate()
        .map(|(i, s)| {
            if op == "sext" && i == 1 {
                Val::Int(IntWidth::U32, s.parse().expect("u32"))
            } else if w == IntWidth::U256 {
                Val::U256(KayoU256::from_str_radix(s, 10).expect("u256"))
            } else {
                Val::Int(w, s.parse().expect("int"))
            }
        })
        .collect();
    match observe(eval_fixed_width_op(op_of(w, op).expect("op"), w, &vals)) {
        Ok(v) => canonicalize_val(&v),
        Err(code) => format!("refused:{code}"),
    }
}

fn boundary_values(w: IntWidth) -> Vec<String> {
    let bits = w.bit_width().expect("fixed width");
    let pow = |k: u32| -> String {
        if k >= 128 {
            let mut x = KayoU256::ONE;
            for _ in 0..k {
                x = x.wrapping_add(x);
            }
            x.to_dec_string()
        } else {
            (1u128 << k).to_string()
        }
    };
    let minus_one = |s: String| -> String {
        KayoU256::from_str_radix(&s, 10)
            .expect("u256")
            .wrapping_sub(KayoU256::ONE)
            .to_dec_string()
    };
    let max = if bits == 256 {
        KayoU256::MAX.to_dec_string()
    } else {
        minus_one(pow(bits))
    };
    let min = pow(bits - 1);
    vec![
        "0".to_owned(),
        "1".to_owned(),
        "2".to_owned(),
        "7".to_owned(),
        "8".to_owned(),
        "15".to_owned(),
        "16".to_owned(),
        minus_one(pow(bits - 1)),
        min.clone(),
        KayoU256::from_str_radix(&min, 10)
            .expect("u256")
            .wrapping_add(KayoU256::ONE)
            .to_dec_string(),
        minus_one(max.clone()),
        max,
    ]
}

#[test]
fn fixed_width_self_hosted_evaluator_matches_core_eval() {
    let hosted = hosted_spec();
    let mut mismatches = Vec::new();
    let mut checked = 0usize;
    let mut compare = |w: IntWidth, wn: &str, op: &str, args: &[&str]| {
        let want = rust_probe(w, op, args);
        let got = hosted_probe(&hosted, wn, op, args);
        checked += 1;
        if want != got {
            mismatches.push(format!("{wn}::{op}{args:?}: core-eval={want} self-hosted={got}"));
        }
    };
    // Exhaustive unary U8.
    for a in 0..=u8::MAX {
        let a = a.to_string();
        for op in UNARY {
            compare(IntWidth::U8, "U8", op, &[a.as_str()]);
        }
    }
    // Boundary grids for every binary op on every carrier.
    let u8_grid: Vec<String> = [
        "0", "1", "2", "7", "8", "9", "63", "64", "126", "127", "128", "129", "200", "254", "255",
    ]
    .iter()
    .map(|s| (*s).to_owned())
    .collect();
    let grids = [
        (IntWidth::U8, "U8", u8_grid),
        (IntWidth::U16, "U16", boundary_values(IntWidth::U16)),
        (IntWidth::U32, "U32", boundary_values(IntWidth::U32)),
        (IntWidth::U64, "U64", boundary_values(IntWidth::U64)),
        (IntWidth::U256, "U256", boundary_values(IntWidth::U256)),
    ];
    for (w, wn, owned) in &grids {
        let (w, wn) = (*w, *wn);
        let grid: Vec<&str> = owned.iter().map(String::as_str).collect();
        for &a in &grid {
            if w != IntWidth::U8 {
                for op in UNARY {
                    compare(w, wn, op, &[a]);
                }
            }
            for &b in &grid {
                for op in BINARY {
                    if op != "sext" {
                        compare(w, wn, op, &[a, b]);
                    }
                }
            }
            for m in SEXT_COUNTS {
                compare(w, wn, "sext", &[a, m]);
            }
        }
    }
    assert!(checked > 256 * 3, "checked {checked}");
    assert!(
        mismatches.is_empty(),
        "{} of {checked} self-hosted mismatches:\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

#[test]
fn fixed_width_self_hosted_source_evaluation_matches_core_eval() {
    let hosted = hosted_spec();
    let core = elaborate_spec(BOUNDARY_SPEC).expect("elaborate boundary spec");
    let want = match eval_program(&core) {
        EvalOutcome::Finished(v) => format!("ok:{}", canonicalize_val(&v)),
        other => panic!("core-eval: {other:?}"),
    };
    let got = match eval_fn_with_coverage(
        &hosted,
        "eval_kayo_source",
        vec![Val::str(BOUNDARY_SPEC)],
        &BTreeMap::new(),
    )
    .0
    {
        EvalOutcome::Finished(Val::Ok(b)) => match *b {
            Val::Str(s) => format!("ok:{s}"),
            other => format!("ok-raw:{other:?}"),
        },
        other => format!("host:{other:?}"),
    };
    assert_eq!(got, want);
}

#[test]
fn fixed_width_z3_bitvector_laws() {
    if !z3_available() {
        return;
    }
    let src = r"
law u8_rot_inverse: forall a: U8, k: U8. U8::rotr(U8::rotl(a, k), k) == a;
law u32_popcnt_bounded: forall a: U32. U32::popcnt(a) <= 32;
law u32_clz_ctz_zero: U32::clz(0) == 32 && U32::ctz(0) == 32;
law u16_signed_trichotomy: forall a: U16, b: U16. U16::lt_s(a, b) || U16::ge_s(a, b);
law u64_rem_s_min_neg1: U64::checked_rem_s(9223372036854775808, 18446744073709551615) == Option::Some(0);
law u8_sext_idempotent: forall a: U8. U8::sext(U8::sext(a, 4), 4) == U8::sext(a, 4);
law u16_shr_s_sat_sign: forall a: U16. U16::lt_s(a, 0) ==> U16::shr_s_sat(a, 15) == 65535;
law u256_signed_and_clz: forall a: U256, b: U256. (U256::lt_s(a, b) || U256::ge_s(a, b)) && U256::clz(0) == 256;
law u16_sext_full_width: forall a: U16. U16::sext(a, 16) == a;
law u16_false_checked_div_total: forall a: U16, b: U16. U16::checked_div_s(a, b) != Option::None;
law u8_false_lt_s_is_lt: forall a: U8, b: U8. U8::lt_s(a, b) == (a < b);
";
    let core = elaborate_spec(src).expect("elaborate fixed-width laws");
    let report = prove_core_laws_with_z3(&core).expect("z3 prove");
    let status = |name: &str| {
        report
            .laws
            .iter()
            .find(|l| l.name == name)
            .unwrap_or_else(|| panic!("missing law {name}: {:#?}", report.laws))
            .status
            .clone()
    };
    for name in [
        "u8_rot_inverse",
        "u32_popcnt_bounded",
        "u32_clz_ctz_zero",
        "u16_signed_trichotomy",
        "u64_rem_s_min_neg1",
        "u8_sext_idempotent",
        "u16_shr_s_sat_sign",
        "u256_signed_and_clz",
        "u16_sext_full_width",
    ] {
        assert_eq!(status(name), LawProofStatus::Proved, "{name}");
    }
    assert_eq!(status("u16_false_checked_div_total"), LawProofStatus::Refuted);
    assert_eq!(status("u8_false_lt_s_is_lt"), LawProofStatus::Refuted);
}

#[test]
fn fixed_width_z3_witnesses_wide_bitvector_counterexamples() {
    if !z3_available() {
        return;
    }
    let src = r"
law u256_signed_trichotomy: forall a: U256, b: U256. U256::lt_s(a, b) || U256::ge_s(a, b);
law u256_signed_complement: forall a: U256, b: U256. U256::le_s(a, b) == !U256::gt_s(a, b);
law u256_false_signed_total: forall a: U256, b: U256. U256::lt_s(a, b) || U256::gt_s(a, b);
law u256_false_rotations_agree: forall a: U256, k: U256. U256::lt_s(U256::rotl(a, k), U256::rotr(a, k)) || U256::clz(a) == 0;
law u256_false_clz_of_zero: forall a: U256, b: U256. (U256::lt_s(a, b) || U256::ge_s(a, b)) && U256::clz(0) == 255;
law u32_false_computed_operand: forall a: U32, b: U32. U32::lt_s(U32::wrapping_add(a, b), a);
law u256_vacuous_disjunct: forall a: U256, b: U256. U256::lt_s(a, b) || U256::ge_s(a, a);
";
    let core = elaborate_spec(src).expect("elaborate fixed-width laws");
    let report = prove_core_laws_with_z3(&core).expect("z3 prove");
    for law in &report.laws {
        let detail = law.detail.as_deref().unwrap_or_default();
        if law.name.contains("_false_") {
            assert_eq!(law.status, LawProofStatus::Refuted, "{law:?}");
            assert!(
                detail.contains("core_eval replay: confirmed false"),
                "{law:?}"
            );
        } else if law.name.contains("_vacuous_") {
            assert_eq!(law.status, LawProofStatus::Refuted, "{law:?}");
            assert!(detail.starts_with("vacuous law"), "{law:?}");
        } else {
            assert_eq!(law.status, LawProofStatus::Proved, "{law:?}");
        }
    }
    assert_eq!(report.laws.len(), 7);
}
