#![forbid(unsafe_code)]
//! End-to-end 5-leg verification for deterministic IEEE-754 `F32`/`F64` in `kayo-lang`:
//! `CoreEval`, Native (`#![no_std]` `kayo-native-rt`), Symbolic KORE, Lean 4 (`KayoPrelude.Float`),
//! and Z3 SMT-LIB2 `FloatingPoint` theorem proving.

use kayo_dsl::lang::compare::{CompareLeg, compare_cases, lean_toolchain_available};
use kayo_dsl::lang::elaborate_spec;
use kayo_dsl::lang::prove::{LawProofStatus, prove_core_laws_with_z3, z3_available};
use std::path::PathBuf;

const FLOAT_PARITY_SPEC: &str = r"
fn add_f32(a: F32, b: F32) -> F32 { a + b }
fn sub_f64(a: F64, b: F64) -> F64 { a - b }
fn f32_match(x: F32) -> Int {
    match x {
        -0.0f32 => 1,
        0.0f32 => 2,
        1.5f32 => 3,
        _ => 4,
    }
}

test t_arith_f32 {
    let a: F32 = 1.5;
    let b: F32 = 2.25f32;
    let sum = add_f32(a, b);
    let prod = sum * 2.0f32;
    let quot = prod / 3.0f32;
    let rem = 5.5f32 % 2.0f32;
    (sum, (prod, (quot, (rem, F32::sqrt(2.0f32)))))
}

test t_arith_f64 {
    let a: F64 = 0.1 + 0.2;
    let b = sub_f64(10.0, 3.25);
    let c = b * 1.5;
    let d = c / 7.0;
    let r = 7.0 % 2.0;
    let s = F64::sqrt(2.0);
    (a, (b, (c, (d, (r, s)))))
}

test t_nan_and_signed_zero {
    let nan1 = F32::from_bits(2143289345);
    let nan2 = F32::from_bits(4290772993);
    let pz: F32 = 0.0;
    let nz: F32 = -0.0;
    let inf = 1.0f32 / 0.0f32;
    let ninf = -1.0f32 / 0.0f32;
    let s_nan = F32::sqrt(-1.0f32);
    (
        (nan1 == nan2, (F32::to_bits(nan1) == 2143289344, F32::is_nan(nan1))),
        (
            (F32::ieee_eq(nan1, nan2), (F32::ieee_eq(nz, pz), (nz == pz, nz < pz))),
            (F32::is_infinite(inf), (ninf < nz, (inf < nan1, (s_nan == nan1, (f32_match(nz), f32_match(pz))))))
        )
    )
}

test t_casts_and_collections {
    let f32_val: F32 = 1.5;
    let widened: F64 = F32::to_f64(f32_val);
    let narrowed: F32 = F64::to_f32(widened);
    let m0: Map<F32, Int> = Map::empty();
    let m1 = Map::insert(m0, 0.0f32, 2);
    let m2 = Map::insert(m1, -0.0f32, 1);
    let m3 = Map::insert(m2, F32::from_bits(2143289344), 3);
    let m4 = Map::insert(m3, -1.0f32 / 0.0f32, 0);
    (widened, (narrowed == f32_val, Map::entries(m4)))
}
";

#[test]
fn float_f32_f64_four_leg_execution_parity() {
    let cases = vec![(
        "float_parity".to_owned(),
        PathBuf::from("float_parity.kayo"),
        FLOAT_PARITY_SPEC.to_owned(),
    )];
    let mut legs = vec![
        CompareLeg::CoreEval,
        CompareLeg::Symbolic,
        CompareLeg::Native,
    ];
    let lean_runs = lean_toolchain_available();
    if lean_runs {
        legs.push(CompareLeg::Lean);
    }
    let report = compare_cases(&cases, &legs);
    assert!(report.is_consistent(), "{}", report.render_text());
    for name in ["core-eval", "symbolic", "native"] {
        let counts = &report.summaries[name];
        assert_eq!(counts.runtime_agree, 4, "leg {name}: {}", report.render_text());
        assert_eq!(
            (counts.incomplete, counts.disagree, counts.error),
            (0, 0, 0),
            "leg {name}: {}",
            report.render_text()
        );
    }
    if lean_runs {
        let lean = &report.summaries["lean"];
        assert_eq!(lean.runtime_agree, 4, "lean: {}", report.render_text());
        assert_eq!(
            (lean.incomplete, lean.disagree, lean.error),
            (0, 0, 0),
            "lean: {}",
            report.render_text()
        );
    }
}

#[test]
fn float_f32_f64_z3_floating_point_proofs() {
    if !z3_available() {
        return;
    }
    let src = r"
law f32_neg_involutive: forall a: F32. -(-a) == a;
law f32_abs_idem: forall a: F32. F32::abs(F32::abs(a)) == F32::abs(a);
law f32_signed_zero_order: F32::ieee_eq(-0.0f32, 0.0f32) && (-0.0f32 != 0.0f32) && (-0.0f32 < 0.0f32);
law f32_nan_structural_vs_ieee: forall a: F32. F32::is_nan(a) ==> (a == a && !F32::ieee_eq(a, a));
law f64_nan_canon: forall u: U64. F64::is_nan(F64::from_bits(u)) ==> F64::to_bits(F64::from_bits(u)) == 9221120237041090560;
law f32_from_to_bits: forall a: F32. F32::from_bits(F32::to_bits(a)) == a;
law f64_add_exact_const: 0.1 + 0.2 == F64::from_bits(4599075939470750516);
law f32_false_assoc: forall a: F32, b: F32, c: F32. (a + b) + c == a + (b + c);
";
    let core = elaborate_spec(src).expect("elaborate float laws");
    let report = prove_core_laws_with_z3(&core).expect("z3 prove");
    let status = |name: &str| {
        report
            .laws
            .iter()
            .find(|l| l.name == name)
            .unwrap_or_else(|| panic!("missing law {name} in report: {:#?}", report.laws))
            .status
            .clone()
    };
    assert_eq!(status("f32_neg_involutive"), LawProofStatus::Proved);
    assert_eq!(status("f32_abs_idem"), LawProofStatus::Proved);
    assert_eq!(status("f32_signed_zero_order"), LawProofStatus::Proved);
    assert_eq!(status("f32_nan_structural_vs_ieee"), LawProofStatus::Proved);
    assert_eq!(status("f64_nan_canon"), LawProofStatus::Proved);
    assert_eq!(status("f32_from_to_bits"), LawProofStatus::Proved);
    assert_eq!(status("f64_add_exact_const"), LawProofStatus::Proved);
    assert_eq!(status("f32_false_assoc"), LawProofStatus::Refuted);
}

#[test]
fn float_typechecker_rejects_mixed_and_bitwise_ops() {
    let bad_mixed = "test t { 1 + 1.5 }";
    assert!(
        elaborate_spec(bad_mixed).is_err(),
        "mixing Int and F64 must be rejected"
    );
    let bad_widths = "test t { 1.0f32 + 1.0f64 }";
    assert!(
        elaborate_spec(bad_widths).is_err(),
        "mixing F32 and F64 must be rejected"
    );
    let bad_bitwise = "test t { 1.0f32 & 2.0f32 }";
    assert!(
        elaborate_spec(bad_bitwise).is_err(),
        "bitwise ops on floats must be rejected"
    );
}
