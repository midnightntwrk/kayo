//! Integration tests for `.kayo` `FLOW.toml` external oracle adapters, mutation killing,
//! live Z3 verification (`law`, `M::steps`, rule guard disjointness, checked-arithmetic bounds),
//! and isolation of unproved laws from KORE simplification.

use kayo_dsl::lang::compare::{CanonicalOutcome, CompareLeg, evaluate_leg};
use kayo_dsl::lang::flow::{
    KayoFlowMutationInput, is_kayo_flow_manifest, run_kayo_flow, run_kayo_flow_mutations,
};
use kayo_dsl::lang::compile_spec;
use kayo_kore::{parse_definition, validate_definition};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_test_dir(tag: &str) -> PathBuf {
    let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("kayo-flow-test-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn flow_kayo_tests_with_external_jsonl_oracle_and_mutations() {
    let dir = temp_test_dir("jsonl");
    let spec_path = dir.join("arith.kayo");
    fs::write(
        &spec_path,
        r"
fn double_plus_one(x: Int) -> Int {
    x * 2 + 1
}

test case_five {
    double_plus_one(5)
}

test case_zero {
    double_plus_one(0)
}
",
    )
    .expect("write spec");

    let flow_path = dir.join("FLOW.toml");
    fs::write(
        &flow_path,
        r#"
[spec]
entry = "arith.kayo"
driver = "kayo-tests"

[[subject]]
kind = "core-eval"

[[subject]]
kind = "command"
role = "oracle"
cmd = ["sh", "-c", "read line; case \"$line\" in *case_five*) printf '{\"outcome\":\"finished:int(11)\"}\\n' ;; *) printf '{\"outcome\":\"finished:int(1)\"}\\n' ;; esac"]

[[case]]
id = "case_five"
file = "case_five"

[[case]]
id = "case_zero"
file = "case_zero"
"#,
    )
    .expect("write FLOW.toml");

    assert!(is_kayo_flow_manifest(&flow_path).expect("FLOW.toml parses"));
    let (manifest, loaded, report) =
        run_kayo_flow(&flow_path, Some(&[CompareLeg::CoreEval]), None).expect("run flow");
    assert!(report.is_clean(), "{}", report.render_text());
    assert_eq!(report.holds, 2);

    let mut overrides = BTreeMap::new();
    let mutated = fs::read_to_string(&spec_path)
        .expect("read spec")
        .replace("x * 2 + 1", "x * 2 + 2");
    overrides.insert(spec_path.canonicalize().unwrap_or(spec_path), mutated);
    let mut_report = run_kayo_flow_mutations(
        &manifest,
        &loaded,
        &report,
        &[KayoFlowMutationInput {
            id: "wrong-offset".to_owned(),
            misunderstanding: "wrong offset".to_owned(),
            expect_survive: false,
            overrides,
        }],
        Some(&[CompareLeg::CoreEval]),
        false,
    )
    .expect("run mutations");
    assert_eq!(mut_report.killed, 1, "{}", mut_report.render_text());
    assert_eq!(mut_report.does_not_hold, 0);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn symbolic_backend_evaluates_laws_without_assuming_them() {
    let src = r"
fn enc(x: Int) -> Int { x + 7 }
fn dec(x: Int) -> Int { x - 7 }
fn add2(a: Int, b: Int) -> Int { a + b }

law dec_enc_id: forall x: Int. dec(enc(x)) == x;

law add2_comm: forall a: Int, b: Int. add2(a, b) == add2(b, a);

test smoke {
    (dec_enc_id(42), add2_comm(2, 3))
}
";
    let compiled = compile_spec(src).expect("compile spec");
    let kore_file = compiled
        .symbolic
        .files
        .iter()
        .find(|f| {
            Path::new(&f.path)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
        })
        .expect("emitted kore file");

    assert!(!kore_file.contents.contains("simplification{}()"));
    assert_eq!(
        evaluate_leg(CompareLeg::Symbolic, src),
        CanonicalOutcome::Finished {
            value: "tuple(bool(true), bool(true))".into()
        }
    );

    let def = parse_definition(&kore_file.contents).expect("parse emitted KORE");
    validate_definition(&def).expect("validate emitted KORE");
}

#[test]
fn external_semantics_flow_manifests_hold() {
    let Ok(ext_root) = std::env::var("KAYO_EXTERNAL_SEMANTICS_DIR") else {
        return;
    };
    let sem_root = PathBuf::from(ext_root);
    if !sem_root.exists() {
        return;
    }

    kayo_flow_adapters::register_builtin_adapters();
    for (spec, min_cases) in [
        ("evm", 19_usize),
        ("mir", 12_usize),
        ("gameboy-mini", 1_usize),
        ("wasm", 520_usize),
    ] {
        let flow = sem_root.join(spec).join("hillclimb.toml");
        if !flow.exists() {
            continue;
        }
        let (_, _, report) = run_kayo_flow(&flow, Some(&[CompareLeg::CoreEval]), None)
            .unwrap_or_else(|e| panic!("run {}: {e}", flow.display()));
        assert!(report.is_clean(), "{}", report.render_text());
        assert!(
            report.holds >= min_cases,
            "{}: expected at least {min_cases} holds, got {}",
            flow.display(),
            report.holds
        );
    }
}
