//! Self-hosting verification:
//! 1. `semantics/k-in-kayo/k-module-to-kore.kayo`: compiles a structured K module to Reference-K
//!    7.1.337 textual KORE across all 4 legs (`CoreEval == Native == Symbolic == Lean`), parses
//!    and validates the emitted KORE via `kayo_kore`, AND executes it live in `kayo_symbolic`!
//! 2. `semantics/kayo-in-kayo/kayo-in-kayo.kayo`: self-hosted `kayo-lang` Core-IR evaluator &
//!    machine stepper verified across all 4 legs + `hillclimb` Core-IR mutation killing!

use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, evaluate_leg, lean_toolchain_available,
};
use kayo_dsl::lang::core_eval::{EvalOutcome, Val};
use kayo_dsl::lang::eval_spec;
use kayo_dsl::lang::hillclimb::{run_core_ir_mutations, run_metamorphic_properties};
use kayo_kore::{parse_definition, parse_pattern, validate_definition, validate_pattern};
use kayo_symbolic::{
    ExecutionBudget, NativeSymbolicEngine, RunRequest, RuntimeConfig, StopReason, SymbolicEngine,
};
use kayo_telemetry::NullTelemetrySink;
use std::fs;
use std::path::{Path, PathBuf};

fn repo_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

fn active_legs() -> Vec<CompareLeg> {
    let mut legs = vec![CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic];
    if lean_toolchain_available() {
        legs.push(CompareLeg::Lean);
    }
    legs
}

#[test]
fn stage2_k_in_kayo_emits_valid_executable_kore_and_agrees_across_all_legs() {
    let path = repo_path("semantics/k-in-kayo/k-module-to-kore.kayo");
    let src = fs::read_to_string(&path).expect("read k-module-to-kore.kayo");

    // 1. Evaluate via CoreEval and extract the emitted KORE string!
    let EvalOutcome::Finished(Val::Str(emitted_kore)) =
        eval_spec(&src).expect("elaborate and evaluate k-module-to-kore.kayo")
    else {
        panic!("expected k-module-to-kore.kayo to finish with a KORE string");
    };

    // 2. Parse and validate the KORE emitted BY `k-in-kayo` with `kayo_kore`!
    assert!(
        emitted_kore.contains(r"\rewrites{SortCfg{}}")
            && emitted_kore.contains(r#"[priority{}("50")]"#),
        "rewrite rule must preserve declared priority(50) attribute:\n{emitted_kore}"
    );
    assert!(
        emitted_kore.contains(r#"[owise{}(), priority{}("200")]"#),
        "owise rule must preserve both owise and priority(200) attributes:\n{emitted_kore}"
    );
    let def = parse_definition(&emitted_kore)
        .unwrap_or_else(|e| panic!("k-in-kayo emitted invalid KORE: {e}\n{emitted_kore}"));
    validate_definition(&def)
        .unwrap_or_else(|e| panic!("k-in-kayo emitted ill-formed KORE: {e}\n{emitted_kore}"));

    // 2b. Verify arbitrary-precision positive & negative (>16-digit) IntLits are not truncated.
    let bigint_probe = format!(
        "{}\n\ntest bigint_and_priority_probe {{\n    (emit_kore_term(KTerm::IntLit(1234567890123456789012345)), emit_kore_term(KTerm::IntLit(-987654321098765432109876)))\n}}\n",
        src.split("\ntest stage2_k_module_compiles_to_executable_kore").next().expect("module prefix")
    );
    let EvalOutcome::Finished(Val::Tuple(pos_val, neg_val)) =
        eval_spec(&bigint_probe).expect("evaluate >16-digit bigint probe")
    else {
        panic!("expected tuple of formatted KORE domain values");
    };
    assert_eq!(
        *pos_val,
        Val::Str(r#"\dv{SortInt{}}("1234567890123456789012345")"#.to_owned())
    );
    assert_eq!(
        *neg_val,
        Val::Str(r#"\dv{SortInt{}}("-987654321098765432109876")"#.to_owned())
    );

    // 3. Execute the self-compiled `COUNTER` KORE definition live in `NativeSymbolicEngine`:
    //    `MkCfg(0)` rewrites `0 -> 1 -> 2 -> 3 -> 4 -> 5` and halts at `MkCfg(5)`!
    let init = parse_pattern(r#"LblMkCfg{}(\dv{SortInt{}}("0"))"#).expect("parse init pattern");
    validate_pattern(&init).expect("validate init pattern");
    let budget = ExecutionBudget::unbounded()
        .with_max_steps(100)
        .with_max_polls(10_000);
    let engine = NativeSymbolicEngine::from_kore_definition(
        &def,
        "COUNTER",
        RuntimeConfig::new().with_budget(budget).into_arc(),
    )
    .expect("construct NativeSymbolicEngine from k-in-kayo KORE");
    let outcome = engine
        .run(&RunRequest::single_path(init).with_budget(budget), &NullTelemetrySink)
        .expect("execute k-in-kayo compiled KORE");
    assert_eq!(outcome.stop_reason, StopReason::Finished);
    assert_eq!(outcome.steps, 5, "expected exactly 5 rewrite steps 0 -> 5");
    assert_eq!(outcome.states.len(), 1);
    assert!(
        outcome.states[0].to_kore_string().contains(r#"\dv{SortInt{}}("5")"#),
        "expected MkCfg(5), got: {}",
        outcome.states[0].to_kore_string()
    );

    // 4. Verify 4-leg parity (`CoreEval == Native == Symbolic == Lean`)!
    let legs = active_legs();
    let baseline = evaluate_leg(CompareLeg::CoreEval, &src);
    assert!(matches!(baseline, CanonicalOutcome::Finished { .. }));
    for &leg in &legs {
        let got = evaluate_leg(leg, &src);
        assert_eq!(
            got, baseline,
            "k-module-to-kore.kayo disagreed on leg `{leg:?}`"
        );
    }
    eprintln!("  [STAGE-2 k-in-kayo] emitted valid executable KORE (5 steps -> MkCfg(5)) & agreed across {legs:?}");
}

#[test]
fn stage2_kayo_in_kayo_self_hosts_across_all_legs_and_kills_hillclimb_mutants() {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(run_stage2_kayo_in_kayo_self_host)
        .expect("spawn self-host worker")
        .join()
        .expect("self-host worker");
}

fn run_stage2_kayo_in_kayo_self_host() {
    let path = repo_path("semantics/kayo-in-kayo/kayo-in-kayo.kayo");
    let src = fs::read_to_string(&path).expect("read kayo-in-kayo.kayo");

    let expected = CanonicalOutcome::Finished {
        value: "tuple(tuple(ctor(CoreOutcome::Ok(ctor(CoreVal::Int(int(120))))), ctor(CoreOutcome::Refused(str(\"int-overflow\")))), tuple(ctor(CoreOutcome::Ok(ctor(CoreVal::Int(int(42))))), tuple(ctor(CoreVal::Int(int(4))), int(4))))".to_owned(),
    };

    let legs = active_legs();
    for &leg in &legs {
        let got = evaluate_leg(leg, &src);
        assert_eq!(
            got, expected,
            "kayo-in-kayo.kayo disagreed on leg `{leg:?}`"
        );
    }

    // Run anti-shortcut metamorphic properties & Core-IR mutation hill-climbing on both self-hosted specs!
    let k_path = repo_path("semantics/k-in-kayo/k-module-to-kore.kayo");
    let k_src = fs::read_to_string(&k_path).expect("read k-module-to-kore.kayo");
    let cases = vec![
        ("k-module-to-kore".to_owned(), k_path, k_src),
        ("kayo-in-kayo".to_owned(), path, src),
    ];
    let props = run_metamorphic_properties(&cases);
    for p in &props {
        assert!(
            p.failures.is_empty(),
            "metamorphic property `{}` failed on self-hosted specs: {:?}",
            p.name,
            p.failures
        );
    }
    let mut_report = run_core_ir_mutations(&cases, 24);
    assert!(
        mut_report.total >= 3 && mut_report.killed > 0,
        "expected self-hosted hillclimb to generate & kill Core-IR mutants: {mut_report:?}"
    );
    eprintln!(
        "  [STAGE-2 kayo-in-kayo] agreed across {legs:?}; hillclimb killed {}/{} Core-IR mutants",
        mut_report.killed, mut_report.total
    );
}
