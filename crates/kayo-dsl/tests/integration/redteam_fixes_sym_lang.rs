//! Regression cases for symbolic lowering, static checking and arithmetic proofs.

use kayo_dsl::lang::{
    LangError,
    backend::symbolic::{
        KoreProfile,
        decode::{Decoded, decode_final},
        emit_kore,
    },
    compare::{CanonicalOutcome, CompareLeg, RefusalPhase, evaluate_leg, resolve_kore_lean_binary},
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage},
    core_ir::CoreProgram,
    elaborate_spec, eval_spec,
    project::load_project,
    prove::{LawProofStatus, prove_core_laws_with_z3, z3_available},
};
use std::{collections::BTreeMap, path::Path, sync::OnceLock};

fn spec() -> &'static CoreProgram {
    static SPEC: OnceLock<CoreProgram> = OnceLock::new();
    SPEC.get_or_init(|| {
        load_project(
            &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec/kayo.toml"),
        )
        .expect("load spec")
        .core
    })
}

fn self_check(name: &str, arg: Val) -> Option<String> {
    match eval_fn_with_coverage(spec(), name, vec![arg], &BTreeMap::new()).0 {
        EvalOutcome::Finished(Val::Ok(_)) => None,
        EvalOutcome::Finished(Val::Err(v)) => match *v {
            Val::Str(code) => Some(code),
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    }
}

fn refusal(result: Result<CoreProgram, LangError>) -> Option<&'static str> {
    match result {
        Ok(_) => None,
        Err(LangError::Refusal { code, .. }) => Some(code),
        Err(LangError::Parse { .. }) => Some("parse-error"),
        Err(e) => panic!("{e}"),
    }
}

fn both_check(src: &str, expected: Option<&str>) {
    let got = self_check("check_kayo_source", Val::Str(src.into()));
    assert_eq!(
        (refusal(elaborate_spec(src)), got.as_deref()),
        (expected, expected),
        "{src}"
    );
}

fn both_run(src: &str, expected: &CanonicalOutcome) {
    assert_eq!(&evaluate_leg(CompareLeg::CoreEval, src), expected);
    let sym = evaluate_leg(CompareLeg::Symbolic, src);
    if resolve_kore_lean_binary().is_some() {
        assert_eq!(&evaluate_leg(CompareLeg::KoreLean, src), expected);
    }
    assert_eq!(&sym, expected);
}

#[test]
fn false_identity_cannot_rewrite_calls() {
    let src = "fn identity(x: Int) -> Int { x } law false_identity: forall x: Int. identity(x) == 0; test witness { identity(7) }";
    both_run(
        src,
        &CanonicalOutcome::Finished {
            value: "int(7)".into(),
        },
    );
    let core = elaborate_spec(src).expect("elaborate fixture");
    for profile in [KoreProfile::Default, KoreProfile::StrictExpression] {
        assert!(
            !emit_kore(&core, profile)
                .expect("emit KORE")
                .contains("simplification{}()")
        );
    }
}

fn refuted(src: &str) {
    if z3_available() {
        let report = prove_core_laws_with_z3(&elaborate_spec(src).expect("elaborate fixture"))
            .expect("run Z3");
        assert_eq!(report.laws[0].status, LawProofStatus::Refuted, "{src}");
    }
}

#[test]
fn rem_zero() {
    refuted("law rem_zero: forall b: U8. (b == 0) ==> ((0 - 1) % b == 0 - 1);");
}

#[test]
fn i64_div_min() {
    refuted(
        "law i64_div_min: forall a: I64, b: I64. (a == -9223372036854775808 && b == -1) ==> (a / b > 0);",
    );
}

#[test]
fn bounded_and_widened_arithmetic_is_provable() {
    if !z3_available() {
        return;
    }
    let src = "
        fn sum_int(a: Int, b: Int) -> Int { a + b }
        fn euclid_mod(n: Int, m: Int) -> Int { if m == 0 { n } else { n % m } }
        law wide_sum: forall a: U64, b: U64. euclid_mod(sum_int(U64::to_int(a), U64::to_int(b)), 18446744073709551616) == U64::to_int(U64::wrapping_add(a, b));
        law safe_inc: forall x: U8. x < 255 ==> x + 1 > x;
        law rem_bound: forall a: U8, b: U8. b > 0 ==> (a % b < b);
        law safe_div: forall n: I64. n >= 0 ==> (n / -1 <= 0);
        test witness { wide_sum(18446744073709551615, 1) }";
    let report =
        prove_core_laws_with_z3(&elaborate_spec(src).expect("elaborate laws")).expect("run Z3");
    assert_eq!(report.proved, 4, "{:?}", report.laws);
    assert_eq!(
        eval_spec(src).expect("evaluate sum"),
        EvalOutcome::Finished(Val::Bool(true))
    );
}

#[test]
fn addition_is_total_beyond_host_range() {
    let src = format!(
        "law comm: forall x: Int, y: Int. x + y == y + x; test t {{ comm({},1) }}",
        i128::MAX
    );
    assert_eq!(
        eval_spec(&src).expect("evaluate addition"),
        EvalOutcome::Finished(Val::Bool(true))
    );
    if z3_available() {
        assert_eq!(
            prove_core_laws_with_z3(&elaborate_spec(&src).expect("addition"))
                .expect("Z3")
                .proved,
            1
        );
    }
}

#[test]
fn invalid_sealed_diff() {
    let core = elaborate_spec("machine M { tapes { x: U8 } rule r { x: _ => 1, } }")
        .expect("seal machine");
    let core = core
        .try_reseal(|draft| {
            let diffs = &mut draft.machines[0].rules[0].diffs;
            diffs.push(diffs[0].clone());
        })
        .expect("reseal duplicate diff");
    assert!(emit_kore(&core, KoreProfile::Default).is_err());
}

#[test]
fn invalid_sorts() {
    for term in [
        r#"LblVBool{}(\dv{SortString{}}("true"))"#,
        r#"LblVStr{}(\dv{SortInt{}}("1"))"#,
        r#"LblVInt{}(\dv{SortString{}}("0"),\dv{SortInt{}}("1"))"#,
        r#"LblVU256{}(\dv{SortString{}}("1"))"#,
        r#"LblAbr{}(LblRefused{}(\dv{SortBool{}}("true")))"#,
    ] {
        assert!(
            matches!(
                decode_final(&kayo_kore::parse_pattern(term).expect("parse KORE")),
                Decoded::Malformed(_)
            ),
            "{term}"
        );
    }
}

#[test]
fn invalid_ranges() {
    for (w, n) in [
        (0, 256_i128),
        (1, -1),
        (2, 1 << 32),
        (3, 1 << 64),
        (4, 1 << 63),
        (4, -(1 << 63) - 1),
    ] {
        let term = format!(r#"LblVInt{{}}(\dv{{SortInt{{}}}}("{w}"),\dv{{SortInt{{}}}}("{n}"))"#);
        assert!(
            matches!(
                decode_final(&kayo_kore::parse_pattern(&term).expect("parse KORE")),
                Decoded::Malformed(_)
            ),
            "{term}"
        );
    }
}

#[test]
fn spec_wrapping_witness() {
    let src = "fn euclid_mod(n: Int, m: Int) -> Int { if m == 0 { n } else { ((n % m) + m) % m } }
    law kayo_mask_matches_wrapping_u64: forall a: U64, b: U64 . euclid_mod(U64::to_int(a + b), 18446744073709551616) == U64::to_int(U64::wrapping_add(a, b));
    test witness { kayo_mask_matches_wrapping_u64(18446744073709551615,1) }";
    assert_eq!(
        eval_spec(src).expect("evaluate law"),
        EvalOutcome::Refused("int-overflow".into())
    );
    refuted(src);
}

#[test]
fn round2_step_law_scopes() {
    if !z3_available() {
        return;
    }
    for (binding, predicate) in [
        (
            "let v = { let y: U8 = U64::to_u8(256); U8::to_int(y) };",
            "t.tapes.x == 256",
        ),
        ("let v = 2;", "t.tapes.x == v"),
        ("let v = old;", "t.tapes.x == old"),
    ] {
        let src = format!(
            "const v: Int = 5; const old: Int = 6;
            machine M {{ tapes {{ x: Int }} rule set() {{ x: old => v }} where {{ {binding} }} }}
            law bad: forall [s, t] in M::steps. {predicate};
            test witness {{ bad(M::init({{x: 1}}).set()) }}"
        );
        assert_eq!(
            eval_spec(&src).expect("witness"),
            EvalOutcome::Finished(Val::Bool(false))
        );
        let rep = prove_core_laws_with_z3(&elaborate_spec(&src).expect("step")).expect("Z3");
        assert_ne!(rep.laws[0].status, LawProofStatus::Proved, "{src}");
    }
}

#[test]
fn round3_mutable_tape_precedes_constant() {
    if !z3_available() {
        return;
    }
    for (rhs, clause) in [
        ("x", ""),
        ("v", "where { let v = x; }"),
        ("{ let y: Int = x; let z: Int = y; z }", ""),
        ("if x == 1 { x } else { 5 }", ""),
        ("identity(x)", ""),
    ] {
        let src = format!(
            "const x: Int = 5; fn identity(n: Int) -> Int {{ n }}
            machine M {{ tapes {{ x: Int }} rule set() {{ x: _ => {rhs} }} {clause} }}
            law bad: forall [s,t] in M::steps. t.tapes.x == 5;
            test witness {{ bad(M::init({{x: 1}}).set()) }}"
        );
        assert_eq!(
            eval_spec(&src).expect("run"),
            EvalOutcome::Finished(Val::Bool(false))
        );
        let rep = prove_core_laws_with_z3(&elaborate_spec(&src).expect("machine")).expect("prove");
        assert_eq!(rep.laws[0].status, LawProofStatus::Refuted, "{src}");
    }
}

#[test]
fn round4_smt_rebinding() {
    if !z3_available() {
        return;
    }
    for (rhs, clause) in [
        (
            "{ let x: U8 = U64::to_u8(Int::to_u64(x)); U8::to_int(x + 1) }",
            "",
        ),
        (
            "U8::to_int(x + 1)",
            "where { let x = U8::wrapping_add(U64::to_u8(Int::to_u64(x)), 0); }",
        ),
        (
            "U8::to_int(x + 1)",
            "where { let (x, y) = (U8::wrapping_add(U64::to_u8(Int::to_u64(x)), 0), 1); }",
        ),
    ] {
        let src = format!(
            "machine M {{ tapes {{ x: Int }} rule set() {{ x: _ => {rhs} }} {clause} }}
          law bad: forall [s,t] in M::steps. t.tapes.x <= 255;
          test w {{ bad(M::init({{x: 255}}).set()) }}"
        );
        let report =
            prove_core_laws_with_z3(&elaborate_spec(&src).expect("machine")).expect("prove");
        assert_ne!(report.laws[0].status, LawProofStatus::Proved, "{src}");
        assert_eq!(
            eval_spec(&src).expect("run"),
            EvalOutcome::Refused("int-overflow".into())
        );
    }
    for (prefix, body, status) in [
        ("", "let x: Int = 1; x == 1", LawProofStatus::Proved),
        ("", "let z = x; let z = 1; z == 1", LawProofStatus::Proved),
        (
            "const c: Int = 2;",
            "let c = 1; c == 1",
            LawProofStatus::Proved,
        ),
    ] {
        let src = format!("{prefix} law l: forall x: Int. {{ {body} }}; test t {{ l(2) }}");
        let report = prove_core_laws_with_z3(&elaborate_spec(&src).expect("law")).expect("prove");
        assert_eq!(report.laws[0].status, status, "{src}");
        if status == LawProofStatus::Proved {
            assert_eq!(
                eval_spec(&src).expect("shadow"),
                EvalOutcome::Finished(Val::Bool(true))
            );
        }
    }
}

#[test]
fn round5_state_binders() {
    if !z3_available() {
        return;
    }
    for (prefix, rhs, clause, relation) in [
        ("", "{ let v: U8 = 255; U8::to_int(v + 1) }", "", "<= 255"),
        (
            "",
            "U8::to_int(v + 1)",
            "where { let v = U8::wrapping_add(255, 0); }",
            "<= 255",
        ),
        ("const v: Int = 5;", "v", "", "== 5"),
    ] {
        for (decl, start, pat) in [
            ("Ready {v: Int}", "Ready {v: 255}", "Ready {v}"),
            ("Ready(Int)", "Ready(255)", "Ready(v)"),
            ("Ready(Int)", "Ready(255)", "Ready(v @ _)"),
        ] {
            let src = format!(
                "{prefix} machine M {{ tapes {{x: Int}} states {{Start, {decl}, terminal Done}}
                rule begin() : Start -> {start} {{ x: _ => 5 }}
                rule set() : {pat} -> Done {{ x: _ => {rhs} }} {clause} }}
                law bad: forall [s,t] in M::steps. t.tapes.x {relation};
                test w {{ bad(M::init({{x: 0}}).begin().set()) }}"
            );
            let report =
                prove_core_laws_with_z3(&elaborate_spec(&src).expect("state")).expect("prove");
            assert_ne!(report.laws[0].status, LawProofStatus::Proved, "{src}");
            for leg in [CompareLeg::CoreEval, CompareLeg::Symbolic] {
                assert_eq!(
                    evaluate_leg(leg, &src),
                    if prefix.is_empty() {
                        CanonicalOutcome::Refused {
                            phase: RefusalPhase::Runtime,
                            code: "int-overflow".into(),
                        }
                    } else {
                        CanonicalOutcome::Finished {
                            value: "bool(false)".into(),
                        }
                    },
                    "{src}"
                );
            }
        }
    }
}

#[test]
fn round6_state_payload_width() {
    if !z3_available() {
        return;
    }
    let src = "machine M {
        tapes { x: Int }
        states { Start, Ready { v: U8 }, terminal Done }
        rule begin() : Start -> Ready { v: 255 } { x: _ => 0 }
        rule set() : Ready { v } -> Done { x: _ => U8::to_int(v + 1) }
    }
    law bad: forall [s,t] in M::steps. t.tapes.x <= 255;
    test w {
        let tr = M::init({x: 0}).begin().set();
        (bad(tr), tr.last.tapes.x)
    }";
    both_run(
        src,
        &CanonicalOutcome::Refused {
            phase: RefusalPhase::Runtime,
            code: "int-overflow".into(),
        },
    );
    for (ty, expected) in [
        ("U8", LawProofStatus::Unknown),
        ("Int", LawProofStatus::Refuted),
    ] {
        let core = elaborate_spec(&src.replace("U8", ty).replace("Int::to_int(v + 1)", "v + 1"))
            .expect("state payload");
        let report = prove_core_laws_with_z3(&core).expect("prove");
        assert_eq!(report.laws[0].status, expected, "{ty}");
    }
}

#[test]
fn state_payload_preserves_runtime_width() {
    let machine = "machine M {
        tapes { x: Int }
        states { Start, Ready { v: U8 }, terminal Done }
        rule begin() : Start -> Ready { v: 255 } { x: _ => 0 }
        rule set() : Ready { v } -> Done { x: _ => U8::to_int(v + 1) }
    }";
    let src = format!("{machine} test t {{ M::init({{x: 0}}).begin() }}");
    let EvalOutcome::Finished(Val::List(trace)) = eval_spec(&src).expect("trace") else {
        panic!("expected trace")
    };
    let Some(Val::Step { state, .. }) = trace.last() else {
        panic!("expected step")
    };
    let Val::CtorStruct(_, name, fields) = state.as_ref() else {
        panic!("expected Ready")
    };
    assert_eq!(name, "Ready");
    assert_eq!(
        fields["v"],
        Val::Int(kayo_dsl::lang::core_ir::IntWidth::U8, 255)
    );
}

#[test]
fn typed_table_tracks_callback_width_and_shadowed_tuple() {
    use kayo_dsl::lang::{
        ast::Expr, core_ir::IntWidth, parser::parse_program, typecheck, typed_ir::Ty,
    };
    let source = "test t { let x = true; let x: List<(U8, Bool, Str)> = List::map([1], |i| (i, x, \"a\")); x }";
    let program = parse_program(source).expect("parse");
    let checked = typecheck::check(&program).expect("type check");
    let types = checked.types();
    let Expr::Let {
        pat: first, body, ..
    } = &program.tests[0].body
    else {
        panic!("outer let")
    };
    let Expr::Let {
        pat: second,
        value,
        body,
        ..
    } = body.as_ref()
    else {
        panic!("inner let")
    };
    assert_eq!(types.binding(first, "x"), Some(&Ty::Bool));
    let width = Ty::Int(IntWidth::U8);
    let result = Ty::List(Box::new(Ty::Tuple(vec![width.clone(), Ty::Bool, Ty::Str])));
    assert_eq!(types.binding(second, "x"), Some(&result));
    assert_eq!(types.expr(body), Some(&result));
    let Expr::QualCall {
        args: Some(args), ..
    } = value.as_ref()
    else {
        panic!("map call")
    };
    let Expr::Lambda { params, .. } = &args[1] else {
        panic!("callback")
    };
    assert_eq!(types.pat(&params[0]), Some(&width));
}

const GENERIC_U8: &str = "
    fn ident<T>(v: T) -> T { v }
    machine M {
        tapes { x: U8 }
        rule a { x: _ => 2 } where { requires 256 % U8::to_int(ident(x)) == 256; }
        rule b { x: _ => 1 } where { requires x == 0; }
    }
    test t { M::run({x: 0}).last.tapes.x }";

#[test]
fn audit_r3_generic_u8() {
    use kayo_dsl::lang::prove::OverlapZ3Status;
    let core = elaborate_spec(GENERIC_U8).expect("typed guards");
    if z3_available() {
        let report = prove_core_laws_with_z3(&core).expect("Z3");
        assert_eq!(report.overlaps[0].status, OverlapZ3Status::Disjoint);
    }
    let guarded = GENERIC_U8.replace("requires 256", "requires ident(x) != 0 && 256");
    for leg in [
        CompareLeg::CoreEval,
        CompareLeg::Symbolic,
        CompareLeg::Native,
        CompareLeg::Lean,
    ] {
        assert_eq!(
            evaluate_leg(leg, GENERIC_U8),
            CanonicalOutcome::Refused {
                phase: RefusalPhase::Runtime,
                code: "div-by-zero".into()
            },
            "{leg:?}"
        );
        assert_eq!(
            evaluate_leg(leg, &guarded),
            CanonicalOutcome::Finished {
                value: "int(1)".into()
            },
            "{leg:?}"
        );
    }
}

#[test]
fn audit_r3_comparison_bounds() {
    if !z3_available() {
        return;
    }
    for src in [
        include_str!("../../../../semantics/kayo-lang/corpus/207-widened-byte-bound.kayo"),
        include_str!("../../../../semantics/kayo-lang/corpus/208-widened-signed-bound.kayo"),
    ] {
        let core = elaborate_spec(src).expect("bound");
        assert_eq!(prove_core_laws_with_z3(&core).expect("Z3").proved, 1);
    }
}

#[test]
fn audit_r3_lean_rechecks_world2_order() {
    let core = elaborate_spec("query q() -> Bool { base() } law base: true;").expect("acyclic");
    let cyclic = elaborate_spec("query q() -> Bool { true } law base: q();").expect("call");
    let err = core
        .try_reseal(|draft| {
            draft.laws[0].clone_from(&cyclic.laws[0]);
        })
        .expect_err("world2-cycle rejected at seal boundary");
    assert_eq!(err.refusal_code(), Some("world2-cycle"));
}

#[test]
fn smt_accepts_integers_above_u256() {
    if !z3_available() {
        return;
    }
    let source = "
        law large: forall x: U256. U256::to_int(x) < 115792089237316195423570985008687907853269984665640564039457584007913129639936;
        law exact: 115792089237316195423570985008687907853269984665640564039457584007913129639936 / 2 == 57896044618658097711785492504343953926634992332820282019728792003956564819968;
        law unbounded: forall x: Int. x <= 115792089237316195423570985008687907853269984665640564039457584007913129639936;";
    let report = prove_core_laws_with_z3(&elaborate_spec(source).expect("large laws")).expect("Z3");
    assert_eq!((report.proved, report.refuted), (2, 1));
}

#[test]
fn refusal_matrix_agrees_with_self_hosted_checker() {
    #[derive(serde::Deserialize)]
    struct Matrix {
        case: Vec<Case>,
    }
    #[derive(serde::Deserialize)]
    struct Case {
        source: String,
        expect: String,
    }
    let matrix: Matrix = toml::from_str(include_str!(
        "../../../../semantics/kayo-lang/corpus/refusal-matrix.toml"
    ))
    .expect("refusal matrix");
    assert!(!matrix.case.is_empty());
    for case in matrix.case {
        both_check(
            &case.source,
            (case.expect != "ok").then_some(case.expect.as_str()),
        );
    }
}
