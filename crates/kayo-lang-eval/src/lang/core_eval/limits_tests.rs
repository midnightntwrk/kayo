#![forbid(unsafe_code)]

use super::pattern::{QueryClauseFlow, eval_query_clauses};
use super::{
    Env, EvalFlow, EvalOutcome, Val, eval_program_all_tests_with_limits, function_world,
    outcome_at,
};
use crate::lang::boundary::Boundary;
use crate::lang::core_ir::{CoreTy, Expr, IntWidth, QueryClause, VarId};
use kayo_budget::NormativeLimits;
use std::collections::BTreeMap;

fn run(src: &str, limits: NormativeLimits) -> Vec<EvalOutcome> {
    let core = crate::lang::elaborate_spec(src).expect("valid spec");
    eval_program_all_tests_with_limits(&core, limits)
        .into_iter()
        .map(|(_, o)| o)
        .collect()
}

fn incomplete(reason: &str) -> EvalOutcome {
    EvalOutcome::Incomplete {
        reason: reason.to_owned(),
    }
}

const COUNT: &str = "machine Count {
    tapes { x: U64 }
    rule tick { x: v => v + 1 } where { requires v < 8; }
}
test via_run { Count::run({ x: 0 }).last.tapes.x }
test via_resume { Count::init({ x: 0 }).resume().last.tapes.x }
";

#[test]
fn run_quiescent_after_exactly_machine_steps_is_ok() {
    let limits = NormativeLimits {
        machine_steps: 8,
        ..NormativeLimits::DEFAULT
    };
    let done = EvalOutcome::Finished(Val::Int(IntWidth::U64, 8));
    assert_eq!(run(COUNT, limits), vec![done.clone(), done]);
}

#[test]
fn run_still_enabled_after_machine_steps_is_incomplete() {
    let limits = NormativeLimits {
        machine_steps: 7,
        ..NormativeLimits::DEFAULT
    };
    let exhausted = incomplete("fuel-exhausted:7");
    assert_eq!(run(COUNT, limits), vec![exhausted.clone(), exhausted]);
}

const CALLS: &str = "partial fn d(n: Int) -> Int { if n == 0 { 0 } else { 1 + d(n - 1) } }
partial fn lp(n: Int, a: Int) -> Int { if n == 0 { a } else { lp(n - 1, a + 1) } }
test deep { d(20) }
test tail { lp(100, 0) }
";

#[test]
fn call_depth_comes_from_normative_limits_and_tail_calls_are_exempt() {
    let limits = NormativeLimits {
        call_depth: 16,
        ..NormativeLimits::DEFAULT
    };
    assert_eq!(
        run(CALLS, limits),
        vec![
            incomplete("call-depth-limit:16"),
            EvalOutcome::Finished(Val::Z(100_i128.into())),
        ]
    );
}

#[test]
fn call_fuel_exhaustion_is_incomplete_not_refused() {
    let limits = NormativeLimits {
        call_fuel: 10,
        ..NormativeLimits::DEFAULT
    };
    let got = run(CALLS, limits);
    assert_eq!(got[1], incomplete("call-fuel-exhausted"));
}

#[test]
fn init_tape_flow_propagates_incomplete() {
    let limits = NormativeLimits {
        call_depth: 16,
        ..NormativeLimits::DEFAULT
    };
    let got = run(
        "partial fn deep() -> Int { 1 + deep() }
         machine M { tapes { a: Int } }
         test via_init { M::init({ a: deep() }).last.tapes.a }
         test via_run { M::run({ a: deep() }).last.tapes.a }",
        limits,
    );
    assert_eq!(
        got,
        vec![incomplete("call-depth-limit:16"), incomplete("call-depth-limit:16")]
    );
}

#[test]
fn machine_state_uses_its_own_state_enum() {
    let got = run(
        "machine Sub {
             tapes { n: U8 }
             states { Idle, Busy, }
             rule go: Idle -> Busy { n: x => x + 2, }
         }
         test via_init { Sub::init({ n: 0 }).last.state }
         test via_run { Sub::run({ n: 0 }).last.state }",
        NormativeLimits::DEFAULT,
    );
    let ctor = |v: &str| EvalOutcome::Finished(Val::Ctor("Sub".into(), v.into(), Vec::new()));
    assert_eq!(got, vec![ctor("Idle"), ctor("Busy")]);
}

#[test]
fn temporal_requires_forall_resolves_constants() {
    let core = crate::lang::elaborate_spec("const ALLOWED: List<U8> = [1, 2];").expect("valid spec");
    let world = function_world(&core, &BTreeMap::new());
    let clause = |pred: bool| QueryClause::RequiresForall {
        var: VarId {
            id: 900,
            name_hint: "x".into(),
        },
        list_id: VarId {
            id: 901,
            name_hint: "ALLOWED".into(),
        },
        pred: Expr::Bool(pred, CoreTy::Bool),
    };
    assert!(matches!(
        eval_query_clauses(&[clause(true)], &mut Env::new(), &world),
        QueryClauseFlow::Matched
    ));
    assert!(matches!(
        eval_query_clauses(&[clause(false)], &mut Env::new(), &world),
        QueryClauseFlow::Failed
    ));
}

#[test]
fn boundary_absorb_decides_failing_try_outcomes() {
    assert_eq!(
        outcome_at(Boundary::Test, EvalFlow::PropNone),
        EvalOutcome::Refused("try-without-target".into())
    );
    assert_eq!(
        outcome_at(Boundary::Query, EvalFlow::PropNone),
        EvalOutcome::Finished(Val::None)
    );
    assert_eq!(
        outcome_at(Boundary::Fn, EvalFlow::PropErr(Val::Unit)),
        EvalOutcome::Finished(Val::Err(Box::new(Val::Unit)))
    );
}

fn nested_sum(levels: usize, inner: &str) -> String {
    format!("{}{inner}{}", "(1 + ".repeat(levels), ")".repeat(levels))
}

#[test]
fn call_depth_limit_is_reached_with_deeply_nested_bodies() {
    let nested = nested_sum(60, "deep()");
    let lets = "let x = 1; ".repeat(500);
    for src in [
        format!("partial fn deep() -> Int {{ {nested} }} test t {{ deep() }}"),
        format!("partial fn deep() -> Int {{ {lets} 1 + deep() }} test t {{ deep() }}"),
        format!("partial fn deep() -> Int {{ 1 + ({{ {lets} deep() }}) }} test t {{ deep() }}"),
    ] {
        assert_eq!(
            run(&src, NormativeLimits::DEFAULT),
            vec![incomplete("call-depth-limit:512")]
        );
    }
}

#[test]
fn constants_evaluate_nested_recursion_during_elaboration() {
    let body = nested_sum(60, "deep(n - 1)");
    let src = format!(
        "#[decreases(n)] fn deep(n: Int) -> Int {{ if n <= 0 {{ 0 }} else {{ {body} }} }}
        const C: Int = deep(250);
        test t {{ C }}"
    );
    assert_eq!(
        run(&src, NormativeLimits::DEFAULT),
        vec![EvalOutcome::Finished(Val::Z(15_000_i128.into()))]
    );
}

#[test]
fn static_nesting_evaluates_on_a_small_caller_stack() {
    let lets = "let x = 1; ".repeat(16);
    let blocks = format!("{}x{}", format!("1 + {{ {lets}").repeat(60), " }".repeat(60));
    let sources = [
        format!("test t {{ {blocks} }}"),
        format!("const C: Int = {blocks}; test t {{ C }}"),
        format!("fn f() -> Int {{ {blocks} }} test t {{ f() }}"),
    ];
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(move || {
            for src in sources {
                assert_eq!(
                    run(&src, NormativeLimits::DEFAULT),
                    vec![EvalOutcome::Finished(Val::Z(61_i128.into()))]
                );
            }
        })
        .expect("spawn")
        .join()
        .expect("evaluates");
}
