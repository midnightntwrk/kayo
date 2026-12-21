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
    let op =
        ["wrapping_add", "wrapping_sub", "wrapping_mul"][usize::try_from(k % 3).expect("index")];
    let (reduce, inverse) = if width == "Int" {
        (
            format!(
                "a {} bias",
                ["+", "-", "*"][usize::try_from(k % 3).expect("index")]
            ),
            "(x + bias) - bias == x".to_owned(),
        )
    } else {
        (
            format!("{width}::{op}(a, bias)"),
            format!(
                "{width}::wrapping_sub({width}::wrapping_add(x, bias), bias) == {width}::wrapping_add(0, x)"
            ),
        )
    };
    let narrow = match width {
        "U8" => "x",
        "U64" => "U64::to_u8(x)",
        "I64" => "U64::to_u8(I64::to_u64(x))",
        "U256" => "U256::to_u8(x)",
        _ => "U64::to_u8(Int::to_u64(x))",
    };
    let mut src = format!(
        r"
const bias: {width} = {k};
const x: Int = -7;
const v: Int = 999;
fn reduce(a: {width}) -> {width} {{ {reduce} }}
law inverse: forall x: {width}. {inverse};
law mask: forall x: {width}. {{ let x: U8 = {narrow}; let x: Int = U8::to_int(x); x < 256 && x + {k} >= {k} }};
law truncating: forall x: {width}. {width}::trunc_div(x, {k}) * {k} + {width}::trunc_rem(x, {k}) == x;
law euclidean: forall x: {width}. x % {k} >= 0 && x % {k} < {k};
law division: forall x: {width}. (x / {k}) * {k} + x % {k} == x;
law branch: forall x: {width}. if x < {k} {{ x != {k} }} else {{ x >= {k} }};
law lexical: forall x: {width}. match x {{ {k} => x == bias, v => v == x }};
law false_mask: forall x: {width}. {{ let x: U8 = {narrow}; x < {k} }};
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
        let n = match width {
            "U8" => format!("U64::to_u8(Int::to_u64({n}))"),
            "U64" => format!("Int::to_u64({n})"),
            "I64" => format!("U64::to_i64(Int::to_u64({n}))"),
            "U256" => format!("U256::from_int({n})"),
            _ => n.to_string(),
        };
        for law in [
            "inverse",
            "mask",
            "truncating",
            "euclidean",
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
            assert_eq!(report.total, 10);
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
                if law.name == "division" && width == "I64" && !k.unsigned_abs().is_power_of_two() {
                    let min = i128::from(i64::MIN);
                    let i = BOUNDARIES
                        .iter()
                        .position(|n| *n == min)
                        .expect("signed minimum");
                    assert_eq!(
                        outcomes[i * report.total + j],
                        EvalOutcome::Refused("int-underflow".into())
                    );
                    assert_eq!(law.status, LawProofStatus::Refuted);
                } else if law.name.starts_with("false_") {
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
    assert_eq!((proved, refuted, checked), (471, 129, 5181));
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
    let core = elaborate_spec("law claim: true;").expect("true law");
    let false_laws = elaborate_spec("law claim: false;")
        .expect("false law")
        .laws
        .clone();
    let resealed = core
        .try_reseal(|draft| {
            draft.laws = false_laws;
        })
        .expect("reseal false law");
    if z3_available() {
        let report = prove_core_laws_with_z3(&resealed).expect("Z3");
        assert_eq!(report.laws[0].status, LawProofStatus::Refuted);
    }
}

#[test]
fn duplicate_declarations_never_reach_proof_generation() {
    for source in [
        "const x: Int = 1; const y: Int = x; const x: Int = 2; law bad: y == 2; test witness { bad() }",
        "law dup: false; law dup: true;",
        "fn f() -> Int { 1 } fn f() -> Int { 2 }",
        "query q() -> Bool { true } query q() -> Bool { false }",
        "machine M { tapes { x:Int } } machine M { tapes { y:Int } }",
        "struct T { x:Int } enum T { A }",
        "effect E { fn read() -> Int; } effect E { fn write() -> Int; }",
        "tapes T { x:Int } tapes T { y:Int }",
        r#"tokens T { X = "x", } tokens T { Y = "y", }"#,
        "enum T { A } mapping m : U8 <-> T { 0 <-> T::A, } mapping m : U8 <-> T { 1 <-> T::A, }",
        "enum T { A } mapping m : U8 <-> T { 0 <-> T::A, } fn m_decode() -> Int { 1 }",
        r#"enum T { A } grammar G : Str <-> T { "x" <-> T::A; } grammar G : Str <-> T { "y" <-> T::A; }"#,
    ] {
        let error = elaborate_spec(source).expect_err("duplicate accepted");
        assert_eq!(
            error.refusal_code(),
            Some("duplicate-declaration"),
            "{source}"
        );
    }
}

#[test]
fn host_int_domain_at_law_and_step_boundaries() {
    let source = "
        law bad: forall x: Int. x <= 170141183460469231731687303715884105727;
        machine M { tapes { x: Int } rule put(n: Int) { x: _ => n } }
        law step: forall [s,t] in M::steps. t.tapes.x <= 170141183460469231731687303715884105727;
        test quantifier { bad(170141183460469231731687303715884105728) }
        test parameter { step(M::init({x: 0}).put(170141183460469231731687303715884105728)) }
        test narrowed { M::init({x: 0}).put(170141183460469231731687303715884105728).last.tapes.x == (0 - 170141183460469231731687303715884105727 - 1) }
    ";
    let core = elaborate_spec(source).expect("typed laws");
    let tests = core.tests.iter().collect::<Vec<_>>();
    let results = eval_tests_batch_with_wasm_hooks(&core, &tests, &BTreeMap::new());
    assert_eq!(results, vec![EvalOutcome::Finished(Val::Bool(false)); 3]);
    if z3_available() {
        let report = prove_core_laws_with_z3(&core).expect("Z3");
        assert_eq!(report.refuted, 2);
    }
}

#[test]
fn explicit_widening_preserves_u256_and_implicit_conversion_is_rejected() {
    assert!(elaborate_spec("fn narrow(x: U256) -> Int { x }").is_err());
    let source = "
        fn narrow(x: U256) -> Int { U256::to_int(x) }
        law conversion: forall x: U256. narrow(x) == U256::to_int(x);
        law nonnegative: forall x: U256. narrow(x) >= 0;
        test witness { nonnegative(170141183460469231731687303715884105728) }
    ";
    let core = elaborate_spec(source).expect("typed conversion");
    let tests = core.tests.iter().collect::<Vec<_>>();
    let results = eval_tests_batch_with_wasm_hooks(&core, &tests, &BTreeMap::new());
    assert_eq!(results, vec![EvalOutcome::Finished(Val::Bool(true))]);
    if z3_available() {
        let report = prove_core_laws_with_z3(&core).expect("Z3");
        assert_eq!(report.laws[0].status, LawProofStatus::Proved);
        assert_eq!(report.laws[1].status, LawProofStatus::Proved);
    }
}

#[test]
fn intrinsic_names_are_reserved_before_proof_lowering() {
    for source in [
        "fn span_of(x: Int) -> Int { 1 } law bad: span_of(0) == 1; test t { bad() }",
        "const span_of: Int = 1;",
        "query span_of() -> Int { 1 }",
        "law span_of: true;",
        r#"enum E { A } grammar G : Str <-> E { "a" <-> E::A; } query G_lex() -> Int { 1 }"#,
    ] {
        assert_eq!(
            elaborate_spec(source).expect_err(source).refusal_code(),
            Some("duplicate-declaration")
        );
    }
}

#[test]
fn wrong_conversion_source_never_reaches_z3() {
    for source in [
        "law bad: forall x: U256. U64::to_int(x) == U256::to_int(x);
         test t { bad(18446744073709551616) }",
        "machine M { tapes { x: U256 }
           rule a { x: _ => 0 } where { requires U64::to_int(x) == 0; }
           rule b { x: _ => 1 } where { requires U256::to_int(x) > 0; }
         }",
        "fn bad(x: U32) -> U256 { U256::from_u64(x) }",
        "fn bad(x: U64) -> U32 { U8::to_u32(x) }",
    ] {
        assert_eq!(
            elaborate_spec(source).expect_err(source).refusal_code(),
            Some("type-mismatch")
        );
    }
    for width in [
        "U8", "U16", "U32", "U64", "U128", "U256", "I8", "I16", "I32", "I64", "I128",
    ] {
        let other = if width == "U256" { "U8" } else { "U256" };
        assert!(
            elaborate_spec(&format!(
                "fn bad(x:{other}) -> Int {{ {width}::to_int(x) }}"
            ))
            .is_err()
        );
    }
    if z3_available() {
        let core = elaborate_spec(
            "law low: U8::to_int(U64::to_u8(258)) == 2; law signed: I64::to_int(U64::to_i64(18446744073709551615)) == -1;",
        )
        .expect("literal conversions");
        assert_eq!(prove_core_laws_with_z3(&core).expect("Z3").proved, 2);
    }
}

#[test]
fn polymorphic_guard_uses_its_instantiated_domain() {
    use kayo_dsl::lang::prove::OverlapZ3Status;
    let core = elaborate_spec(
        "
        fn ident<T>(v: T) -> T { v }
        machine M {
            tapes { x: U256 }
            rule a { x: _ => 0 } where {
                requires ident(x) + 0 > 170141183460469231731687303715884105727;
            }
            rule b { x: _ => 1 } where { requires x > 0; }
        }
        test witness {
            let x: U256 = 170141183460469231731687303715884105728;
            (ident(x) + 0 > 170141183460469231731687303715884105727, x > 0)
        }",
    )
    .expect("typed guard");
    assert_eq!(
        kayo_dsl::lang::core_eval::eval_program(&core),
        EvalOutcome::Finished(Val::Tuple(
            Box::new(Val::Bool(true)),
            Box::new(Val::Bool(true))
        ))
    );
    if z3_available() {
        let report = prove_core_laws_with_z3(&core).expect("Z3");
        assert_eq!(report.overlaps[0].status, OverlapZ3Status::Overlapping);
    }
}

#[test]
fn checked_division_preserves_options_and_operand_refusals() {
    if !z3_available() {
        return;
    }
    let source = "
      fn checked(a: Int, b: Int) -> Option<Int> { Int::checked_div(a, b) }
      law masked: forall a: U8. { let x: Option<U8> = U8::checked_rem(a, 1); x is Option::Some(0) };
      law wrapper: forall a: Int. checked(a, 0) is Option::None;
      law absent: forall a: Int. Int::checked_div(a, 0) == Option::None;
      law present: forall a: Int. Int::checked_rem(a, -3) == Option::Some(a % -3);
      law guarded: forall a: U8, b: U8. match U8::checked_div(a,b) {
          Option::None => b == 0, Option::Some(q) => b != 0 && q == a / b
      };
      law wide: forall a: U256. U256::checked_rem(a, 0) == Option::None;
      law overflow: forall a: I64. (a == -9223372036854775808) ==>
          (I64::checked_div(a, -1) == Option::None && I64::checked_rem(a, -1) == Option::Some(0));
      law bad_operand: forall a: Int. Int::checked_div(a / 0, 0) == Option::None;
      law wrong_rounding: forall a: Int. Int::trunc_div(a, 3) == a / 3;
      law trunc_zero: forall a: Int. Int::trunc_rem(a, 0) == a;
      law trunc_overflow: forall a: I64. I64::trunc_div(a, -1) == I64::trunc_div(a, -1);
    ";
    let report =
        prove_core_laws_with_z3(&elaborate_spec(source).expect("typed options")).expect("Z3");
    assert_eq!(report.total, 11);
    for (i, law) in report.laws.iter().enumerate() {
        let expected = if i < 7 {
            LawProofStatus::Proved
        } else {
            LawProofStatus::Refuted
        };
        assert_eq!(law.status, expected, "{law:?}");
    }
}

#[test]
fn bare_where_expr_without_return_type_is_refused() {
    let source = "
      machine M {
        tapes { x: Int }
        states { A, terminal B }
        rule step: A -> B { x: n => n + 1 } where { 1 / 0 }
      }
    ";
    let err = elaborate_spec(source).expect_err("bare where expr without -> RetTy must refuse");
    assert!(
        err.to_string().contains("rule-return-without-type"),
        "expected rule-return-without-type, got: {err}"
    );
}

#[test]
fn standalone_ret_expr_and_int_div_do_not_falsely_prove_steps_or_bounds() {
    if !z3_available() {
        return;
    }
    let source = "
      machine M {
        tapes { x: Int, y: U8 }
        states { A, terminal B }
        rule step() -> Int: A -> B {
          x: n => n + 1,
          y: b => b + 1,
        } where {
          1 / 0
        }
      }
      law false_step: forall [s, t] in M::steps. t.tapes.x == s.tapes.x;
    ";
    let core = elaborate_spec(source).expect("typed rule with -> Int");
    let report = prove_core_laws_with_z3(&core).expect("Z3");
    assert_eq!(
        report.laws[0].status,
        LawProofStatus::Unknown,
        "a rule whose `where` return expression may refuse must stay Unknown (never falsely Proved or spuriously Refuted): {report:?}"
    );
    assert!(
        report.laws[0]
            .detail
            .as_deref()
            .is_some_and(|d| d.contains("may refuse")),
        "{report:?}"
    );
    assert!(
        !report.bounds_warnings.is_empty(),
        "U8 overflow must be warned, not masked by ret_expr: {report:?}"
    );
}

#[test]
fn int_division_by_zero_in_update_is_reported_by_bounds_and_not_popped() {
    if !z3_available() {
        return;
    }
    let source = "
      machine M {
        tapes { x: Int, y: U8 }
        states { A, terminal B }
        rule step: A -> B {
          x: n => (n / 0) + 1,
          y: b => b + 1,
        }
      }
      law false_step: forall [s, t] in M::steps. t.tapes.x == 0;
    ";
    let core = elaborate_spec(source).expect("elaborate");
    let report = prove_core_laws_with_z3(&core).expect("Z3");
    assert_ne!(
        report.laws[0].status,
        LawProofStatus::Proved,
        "intermediate Int div0 must not be popped by outer Int add: {report:?}"
    );
    assert!(
        report
            .bounds_warnings
            .iter()
            .any(|w| w.op.contains("Int::Div")),
        "W::Int division-by-zero must be emitted as a bounds warning: {report:?}"
    );
}
