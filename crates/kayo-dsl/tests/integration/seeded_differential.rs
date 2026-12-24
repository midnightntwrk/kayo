//! Reproducible small programs with shared declarations and independent World-2 tests.

use kayo_dsl::lang::{
    compare::{CanonicalOutcome, CompareLeg, NotRunReason, RefusalPhase, compare_core_all_tests, evaluate_leg},
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage},
    core_ir::CoreProgram,
    elaborate_spec,
    project::load_project,
    prove::{LawProofStatus, prove_core_laws_with_z3},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    path::Path,
};

use kayo_lang_verify::lang::selftest_frontend::{
    COUNT, Feature, PRELUDE, SEED, Sources, TypeMutation, expressions, feature_cases,
    run_frontend_selftest, type_mutants,
};

fn hosted(spec: &CoreProgram, func: &str, src: &str) -> EvalOutcome {
    eval_fn_with_coverage(spec, func, vec![Val::Str(src.to_owned())], &BTreeMap::new()).0
}

fn check(spec: &CoreProgram, src: &str, valid: bool) {
    let expected = match elaborate_spec(src) {
        Ok(_) => {
            assert!(valid, "unexpected acceptance: {src}");
            Val::Ok(Box::new(Val::Str("ok".into())))
        }
        Err(e) => {
            assert!(!valid, "{src}: {e}");
            Val::Err(Box::new(Val::Str(
                e.refusal_code().expect("static refusal").into(),
            )))
        }
    };
    assert_eq!(
        hosted(spec, "check_kayo_source", src),
        EvalOutcome::Finished(expected),
        "{src}"
    );
}

fn oracle(spec: &CoreProgram, src: &str) -> CanonicalOutcome {
    match hosted(spec, "eval_kayo_source", src) {
        EvalOutcome::Finished(Val::Ok(v)) => {
            if let Val::Str(value) = *v {
                CanonicalOutcome::Finished { value }
            } else {
                panic!("{src}")
            }
        }
        EvalOutcome::Finished(Val::Err(v)) => {
            if let Val::Str(code) = *v {
                CanonicalOutcome::Refused {
                    phase: RefusalPhase::Runtime,
                    code,
                }
            } else {
                panic!("{src}")
            }
        }
        out => panic!("unexpected interpreter outcome {out:?}: {src}"),
    }
}

#[test]
fn seeded_backend_and_proof_parity() {
    let spec = load_project(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec/kayo.toml"),
    )
    .expect("spec")
    .core;
    let mut batch = PRELUDE.to_owned();
    let mut inputs = Vec::new();
    let mut laws = String::new();
    let negatives = [
        "let k: U8 = 1; Set::contains(Set::insert(Set::empty(), k), Int::to_u64(1))",
        "let k: U8 = 1; Map::get(Map::insert(Map::empty(), k, 1), Int::to_u64(1))",
        "let k: Int = 1; k & 1",
        "let k: U8 = 1; k + Int::to_u64(1)",
    ];
    for (i, expr) in expressions().enumerate() {
        let test = format!("test p{i} {{ {expr} }}\n");
        let src = format!("{PRELUDE}{test}");
        let bad = (i % 4 == (i / 16) % 4).then(|| {
            format!(
                "{PRELUDE}test p{i} {{ let _ = {{ {expr} }}; {} }}",
                negatives[(i / 4) % negatives.len()]
            )
        });
        if i % 16 == 15 {
            writeln!(laws, "law prop{i}: {expr};").expect("write law");
        }
        inputs.push((src, bad));
        batch.push_str(&test);
    }
    let core = elaborate_spec(&batch).expect("shared declarations");
    let legs = [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Lean];
    let (rows, expected) = std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for chunk in inputs.chunks(COUNT / 8) {
            workers.push(scope.spawn(|| {
                chunk
                    .iter()
                    .map(|(src, mutation)| {
                        check(&spec, src, true);
                        if let Some(bad) = mutation {
                            check(&spec, bad, false);
                        }
                        let expected = oracle(&spec, src);
                        assert_eq!(
                            evaluate_leg(CompareLeg::Symbolic, src),
                            expected,
                            "seed {SEED} symbolic: {src}"
                        );
                        (src, expected)
                    })
                    .collect::<Vec<_>>()
            }));
        }
        let rows = compare_core_all_tests(&core, &legs);
        let expected: Vec<_> = workers
            .into_iter()
            .flat_map(|w| w.join().expect("self-hosted worker"))
            .collect();
        (rows, expected)
    });
    assert_eq!(rows.len(), COUNT);
    for ((name, outcomes), (src, value)) in rows.iter().zip(&expected) {
        for leg in legs {
            assert_eq!(outcomes[&leg], *value, "seed {SEED} {name} {leg:?}: {src}");
        }
    }
    let report =
        prove_core_laws_with_z3(&elaborate_spec(&laws).expect("generated laws")).expect("Z3");
    assert_eq!((report.proved, report.refuted), (COUNT / 32, COUNT / 32));
    for law in report.laws {
        if law.status == LawProofStatus::Proved {
            let i = law.name[4..].parse::<usize>().expect("case index");
            assert_eq!(
                rows[i].1[&CompareLeg::CoreEval],
                CanonicalOutcome::Finished {
                    value: "bool(true)".into()
                },
                "{}",
                expected[i].0
            );
        }
    }
}

#[test]
fn frontend_selftest_has_no_failures() {
    let report = run_frontend_selftest(8);
    assert_eq!((report.feature_cases, report.binder_cases), (64, 775));
    assert!(report.failures.is_empty(), "{}", report.failures.join("\n---\n"));
    let types = report.type_mutations;
    assert!(types.failures.is_empty(), "{}", types.failures.join("\n---\n"));
    assert!(types.erased > 0 && types.overwritten > 0 && types.swapped > 0);
    let lake = kayo_process::ProcessSpec::new("lake").arg("--version").run();
    let lake_present = lake.is_ok_and(|out| out.success());
    match check_not_run(&report.not_run, lake_present) {
        Ok(diagnostics) => diagnostics.iter().for_each(|d| eprintln!("{d}")),
        Err(failure) => panic!("{failure}"),
    }
}

/// Describes each leg that did not run. Only Lean may be absent, and only without `lake`.
fn check_not_run(
    not_run: &[(CompareLeg, NotRunReason)],
    lake_present: bool,
) -> Result<Vec<String>, String> {
    let describe = |(leg, reason): &(CompareLeg, NotRunReason)| {
        let text = format!("NOT RUN: {} leg of the frontend self-test: {reason}", leg.as_str());
        if *leg != CompareLeg::Lean {
            Err(text)
        } else if lake_present {
            Err(format!("{text}, although `lake` is installed"))
        } else {
            Ok(text)
        }
    };
    not_run.iter().map(describe).collect()
}

#[test]
fn a_lean_leg_that_did_not_run_fails_when_lake_is_installed() {
    let lean = [(CompareLeg::Lean, NotRunReason::DisabledByCli)];
    let shown = check_not_run(&lean, false).expect("no lake");
    assert!(shown[0].starts_with("NOT RUN: lean leg"), "{shown:?}");
    assert!(check_not_run(&lean, true).is_err());
    assert!(check_not_run(&[(CompareLeg::Native, NotRunReason::DisabledByCli)], false).is_err());
    assert_eq!(check_not_run(&[], true), Ok(Vec::new()));
}

/// Static check result of the Rust compiler and of the self-hosted spec, `ok` or a refusal code.
fn check_codes(spec: &CoreProgram, src: &str) -> (String, String) {
    let rust = elaborate_spec(src).map_or_else(
        |e| e.refusal_code().expect("static refusal").to_owned(),
        |_| "ok".to_owned(),
    );
    let EvalOutcome::Finished(Val::Ok(v) | Val::Err(v)) = hosted(spec, "check_kayo_source", src)
    else {
        panic!("unexpected interpreter outcome: {src}")
    };
    let Val::Str(code) = *v else {
        panic!("result is not a string: {src}")
    };
    (rust, code)
}

/// Type mutants on which the self-hosted spec is known to differ, as (feature, Rust, spec).
/// The spec does not check the declared return type of a machine rule,
/// and it reports a `bits!` pattern on a `Str` with a different code.
const KNOWN_SPEC_DIVERGENCES: [(Feature, &str, &str); 2] = [
    (Feature::Bits, "invalid-ctor-pattern", "type-mismatch"),
    (Feature::Effect, "type-mismatch", "ok"),
];

#[test]
fn self_hosted_spec_matches_generated_features_and_type_mutants() {
    let spec = load_project(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec/kayo.toml"),
    )
    .expect("spec")
    .core;
    let mut divergences = BTreeSet::new();
    for case in feature_cases(SEED, 2).iter().filter(|c| c.lib.is_empty()) {
        let sources = Sources::new([case]);
        check(&spec, &sources.main, true);
        assert_eq!(oracle(&spec, &sources.main), case.expected, "{}", sources.main);
        for (kind, mutant) in type_mutants(&sources).expect("generated source") {
            let (rust, hosted) = check_codes(&spec, &mutant.main);
            assert_eq!(rust == "ok", kind == TypeMutation::Erase, "{}", mutant.main);
            if rust != hosted {
                divergences.insert((case.feature, rust, hosted));
            }
        }
    }
    let known = KNOWN_SPEC_DIVERGENCES.map(|(f, rust, spec)| (f, rust.to_owned(), spec.to_owned()));
    assert_eq!(divergences, BTreeSet::from(known));
}
