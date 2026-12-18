#![forbid(unsafe_code)]
//! Differential checks against concrete evaluation on signed and unsigned boundaries.

use kayo_dsl::lang::{
    core_eval::{EvalOutcome, Val, eval_tests_batch_with_wasm_hooks},
    elaborate_spec,
    prove::{LawProofStatus, prove_core_laws_with_z3, z3_available},
};
use std::{collections::BTreeMap, fmt::Write as _};

const BOUNDARIES: [i128; 11] = [
    0,
    1,
    -1,
    127,
    128,
    255,
    256,
    i64::MIN as i128,
    i64::MAX as i128,
    i128::MIN,
    i128::MAX,
];

fn fixture(width: &str, k: i128) -> String {
    let wrap = if width == "Int" { "U64" } else { width };
    let op =
        ["wrapping_add", "wrapping_sub", "wrapping_mul"][usize::try_from(k % 3).expect("index")];
    let mut src = format!(
        r"
const bias: Int = {k};
const x: Int = -7;
const v: Int = 999;
fn reduce(a: {width}) -> {width} {{ {wrap}::{op}(a, bias) }}
law inverse: forall x: {width}. {wrap}::wrapping_sub({wrap}::wrapping_add(x, bias), bias) == {wrap}::wrapping_add(0, x);
law mask: forall x: {width}. {{ let x: U8 = x; let x: Int = x; x < 256 && x + bias >= bias }};
law division: forall x: {width}. (x / {k}) * {k} + x % {k} == x;
law branch: forall x: {width}. if x < {k} {{ x != {k} }} else {{ x >= {k} }};
law lexical: forall x: {width}. match x {{ {k} => x == bias, v => v == x }};
law false_mask: forall x: {width}. {{ let x: U8 = x; x < {k} }};
machine Sample {{
  tapes {{ x: {width} }}
  states {{ Start, Ready {{ v: {width} }}, terminal Done }}
  rule start(v: {width}): Start -> Ready {{ v: v }} {{ x: old => v }} where {{ requires old == v; }}
  rule finish(): Ready {{ v }} -> Done {{ x: old => {{ let x = v; let x: {width} = x; x }} }}
    where {{ requires old == v; let x = v; let v = reduce(x); }}
}}
law transition: forall [s,t] in Sample::steps. t.tapes.x == s.tapes.x || t.tapes.x == reduce(s.tapes.x);
law false_step: forall [s,t] in Sample::steps. t.tapes.x == {k};
"
    );
    for (i, n) in BOUNDARIES.iter().enumerate() {
        let n = if *n == i128::MIN {
            format!("(0 - {} - 1)", i128::MAX)
        } else {
            n.to_string()
        };
        for law in [
            "inverse",
            "mask",
            "division",
            "branch",
            "lexical",
            "false_mask",
            "transition",
            "false_step",
        ] {
            let arg = if matches!(law, "transition" | "false_step") {
                format!("Sample::init({{x: {n}}}).start({n}).finish()")
            } else {
                n.clone()
            };
            writeln!(src, "test case_{law}_{i} {{ {law}({arg}) }}").expect("write case");
        }
    }
    src
}

#[test]
fn every_proved_law_holds_at_runtime() {
    if !z3_available() {
        return;
    }
    let mut proved = 0;
    let mut refuted = 0;
    let mut checked = 0;
    for width in ["U8", "U64", "I64", "U256", "Int"] {
        for k in 2..=13 {
            let source = fixture(width, k);
            let core = elaborate_spec(&source).unwrap_or_else(|e| panic!("{e}\n{source}"));
            let report = prove_core_laws_with_z3(&core).expect("Z3");
            assert_eq!(report.total, 8);
            let tests = core.tests.iter().collect::<Vec<_>>();
            let outcomes = eval_tests_batch_with_wasm_hooks(&core, &tests, &BTreeMap::new());
            assert_eq!(outcomes.len(), report.total * BOUNDARIES.len());
            for (j, law) in report.laws.iter().enumerate() {
                let mut witnessed = false;
                for (i, n) in BOUNDARIES.iter().enumerate() {
                    let result = &outcomes[i * report.total + j];
                    if law.status == LawProofStatus::Proved {
                        assert_eq!(
                            *result,
                            EvalOutcome::Finished(Val::Bool(true)),
                            "{width} {}({n}) with bias {k}",
                            law.name
                        );
                        checked += 1;
                    }
                    witnessed |= result == &EvalOutcome::Finished(Val::Bool(false));
                }
                if law.name.starts_with("false_") {
                    assert!(witnessed, "missing false control {law:?} on {width}");
                    assert_eq!(law.status, LawProofStatus::Refuted);
                } else {
                    assert_eq!(
                        law.status,
                        LawProofStatus::Proved,
                        "{law:?} on {width} with bias {k}"
                    );
                }
            }
            proved += report.proved;
            refuted += report.refuted;
        }
    }
    assert_eq!((proved, refuted, checked), (360, 120, 3960));
    eprintln!("{proved} proved, {refuted} refuted, {checked} concrete checks of proved laws");
}

#[test]
fn identical_guard_text_can_reference_different_bindings() {
    use kayo_dsl::lang::prove::OverlapZ3Status;
    if !z3_available() {
        return;
    }
    let core = elaborate_spec(
        r"
        machine M {
            tapes { x: Int, y: Int }
            rule a { x: v => 0 } where { requires v > 3; }
            rule b { y: v => 0 } where { requires v <= 3; }
        }
    ",
    )
    .expect("two tape patterns");
    let report = prove_core_laws_with_z3(&core).expect("Z3");
    assert_eq!(report.overlaps[0].status, OverlapZ3Status::Overlapping);
}

#[test]
fn stale_plan_cannot_prove_a_changed_law() {
    let mut core = elaborate_spec("law claim: true;").expect("true law");
    core.laws = elaborate_spec("law claim: false;").expect("false law").laws;
    core.semantic_digest = core.compute_world1_digest();
    assert!(prove_core_laws_with_z3(&core).is_err());
}
