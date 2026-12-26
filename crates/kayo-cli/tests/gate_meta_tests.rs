#![forbid(unsafe_code)]
//! Gate meta-test suite: injects canonical failure modes into gate commands and verifies every
//! single one fails closed (non-zero exit / rejected verdict).

use std::fs;
use std::path::PathBuf;

use kayo_process::ProcessSpec;

#[cfg(feature = "legacy-kore-k")]
use kayo_check::{AnswerTerm, FlowConfig, compare_answer_terms};
use kayo_verify::{MutantOutcome, VerdictKind, gate_passed};
use kayo_dsl::lang::audit::review::{
    ReviewDecision, ReviewEntry, ReviewLedger, blake3_hex, load_review_ledger, review_ledger_path,
    save_review_ledger,
};
use kayo_dsl::lang::project::KayoManifest;
use tempfile::tempdir;

fn kayo_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_kayo"))
}

#[test]
fn shared_verdict_and_mutant_outcome_lattice_fails_closed() {
    // (a) 0 obligations fails unless explicitly allowed.
    assert!(!gate_passed(0, false, []));
    assert!(gate_passed(0, true, []));

    // (b) NotEvaluated never satisfies a gate.
    assert!(!gate_passed(
        2,
        false,
        [VerdictKind::Pass, VerdictKind::NotEvaluated]
    ));

    // (c) ToolError and Inconclusive never satisfy a gate.
    assert!(!gate_passed(
        2,
        false,
        [VerdictKind::Pass, VerdictKind::ToolError]
    ));
    assert!(!gate_passed(
        2,
        false,
        [VerdictKind::Pass, VerdictKind::Inconclusive]
    ));

    // Only Pass + Waived over >0 obligations passes.
    assert!(gate_passed(
        2,
        false,
        [VerdictKind::Pass, VerdictKind::Waived]
    ));

    // MutantOutcome: only Killed counts as killed; errors never fold into kills.
    assert!(
        MutantOutcome::Killed {
            witness: "c1".to_owned()
        }
        .is_killed()
    );
    assert!(!MutantOutcome::Survived.is_killed());
    assert!(
        !MutantOutcome::InvalidMutant {
            reason: "parse error".to_owned()
        }
        .is_killed()
    );
    assert!(
        !MutantOutcome::LegError {
            reason: "rustc failed".to_owned()
        }
        .is_killed()
    );
    assert!(
        !MutantOutcome::HostError {
            reason: "oom".to_owned()
        }
        .is_killed()
    );
}

#[test]
fn gate_rejects_zero_obligations_unknown_keys_and_refused_assertions() {
    let dir = tempdir().expect("tempdir");

    // (a) 0 obligations in hillclimb.toml -> `kayo check` exits non-zero.
    let spec_path = dir.path().join("spec.kayo");
    fs::write(&spec_path, "fn id(x: Int) -> Int { x }\n").expect("write spec");
    let empty_flow = dir.path().join("empty-hillclimb.toml");
    fs::write(
        &empty_flow,
        "[spec]\nentry = \"spec.kayo\"\ndriver = \"kayo-tests\"\n",
    )
    .expect("write empty flow");
    let out = kayo_process::run(
        &ProcessSpec::new(kayo_bin()).args(["check", &empty_flow.display().to_string()]),
    )
    .expect("run kayo check");
    assert!(
        !out.success(),
        "kayo check must fail closed on 0 obligations, stdout={}",
        out.stdout_lossy()
    );

    // (d) Unknown manifest key in FLOW.toml / hillclimb.toml / kayo.toml.
    let bad_hillclimb = dir.path().join("bad-hillclimb.toml");
    fs::write(
        &bad_hillclimb,
        "[spec]\nentry = \"spec.kayo\"\nunknown_typo_key = true\n",
    )
    .expect("write bad hillclimb");
    let bad_out = kayo_process::run(
        &ProcessSpec::new(kayo_bin()).args(["check", &bad_hillclimb.display().to_string()]),
    )
    .expect("run kayo check bad");
    assert!(
        !bad_out.success(),
        "unknown manifest key must fail closed"
    );

    #[cfg(feature = "legacy-kore-k")]
    {
        let bad_k_flow = dir.path().join("bad-k-flow.toml");
        fs::write(
            &bad_k_flow,
            "[spec]\nentry = \"kore.k\"\nmain_module = \"M\"\nsneaky_extra = 1\n",
        )
        .expect("write bad k-flow");
        assert!(
            FlowConfig::load(&bad_k_flow).is_err(),
            "FlowConfig must reject unknown keys"
        );
    }
    assert!(
        KayoManifest::parse(
            "[package]\nname = \"demo\"\nentry = \"main.kayo\"\ntypo = 1\n",
            dir.path().to_path_buf()
        )
        .is_err(),
        "kayo.toml must reject unknown keys"
    );

    // (e) Failed assertion (`Refused`) in `kayo run` must exit non-zero.
    let refusing_spec = dir.path().join("refuse.kayo");
    fs::write(
        &refusing_spec,
        "test bad_assert { assert(false); 1 }\n",
    )
    .expect("write refusing spec");
    let run_out = kayo_process::run(
        &ProcessSpec::new(kayo_bin()).args(["run", &refusing_spec.display().to_string()]),
    )
    .expect("run kayo run");
    assert!(
        !run_out.success(),
        "kayo run must exit non-zero on unexpected Refused assertion, stdout={}",
        run_out.stdout_lossy()
    );
}

#[test]
fn gate_rejects_lapsed_waiver_and_schema1_review_ledger() {
    let dir = tempdir().expect("tempdir");

    // Directory target resolves REVIEW.toml INSIDE the directory (never <dir>/../REVIEW.toml).
    assert_eq!(
        review_ledger_path(dir.path()),
        dir.path().join("REVIEW.toml")
    );

    // Schema 1 is rejected.
    let schema1 = dir.path().join("schema1.toml");
    fs::write(&schema1, "schema = 1\n").expect("write schema 1");
    assert!(
        load_review_ledger(&schema1).is_err(),
        "REVIEW.toml schema 1 must be rejected"
    );

    // (f) Lapsed / stale waiver exits non-zero in `kayo review <dir> status` and `kayo hillclimb --gate`.
    let case_path = dir.path().join("c1.kayo");
    let orig_src = "test ok { 1 + 1 }\n";
    fs::write(&case_path, orig_src).expect("write c1.kayo");
    let manifest_path = dir.path().join("hillclimb.toml");
    fs::write(
        &manifest_path,
        r#"
[spec]
entry = "c1.kayo"
driver = "kayo-tests"

[[case]]
id = "c1"
file = "c1.kayo"
"#,
    )
    .expect("write hillclimb.toml");

    let mut ledger = ReviewLedger::default();
    ledger.cases.insert(
        "c1".to_owned(),
        ReviewEntry {
            blake3: blake3_hex(orig_src),
            semantic_blake3: None,
            outcome_blake3: None,
            status: ReviewDecision::Waived,
            commit: None,
            reviewer: Some("tester".to_owned()),
            reason: Some("temporary waiver".to_owned()),
        },
    );
    save_review_ledger(&dir.path().join("REVIEW.toml"), &ledger).expect("save schema 2 ledger");

    // Modify waived file -> waiver becomes stale!
    fs::write(&case_path, "test ok { 1 + 2 }\n").expect("mutate c1.kayo");
    let status_out = kayo_process::run(
        &ProcessSpec::new(kayo_bin()).args([
            "certify",
            "review",
            &dir.path().display().to_string(),
            "status",
        ]),
    )
    .expect("run kayo certify review status");
    assert!(
        !status_out.success(),
        "kayo review status must exit non-zero on stale waiver, stdout={}",
        status_out.stdout_lossy()
    );
}

#[test]
fn relocated_binary_runs_outside_workspace() {
    let dir = tempdir().expect("tempdir");
    let relocated = dir.path().join("kayo-relocated");
    fs::copy(kayo_bin(), &relocated).expect("copy kayo binary to temp dir");
    let spec = dir.path().join("smoke.kayo");
    fs::write(&spec, "fn add1(x: Int) -> Int { x + 1 }\ntest t { add1(2) }\n").expect("write spec");

    let run_out = kayo_process::run(
        &ProcessSpec::new(&relocated)
            .current_dir(dir.path())
            .args(["run", &spec.display().to_string()]),
    )
    .expect("run relocated kayo");
    assert!(
        run_out.success(),
        "relocated kayo binary must run outside workspace:\nstdout={}\nstderr={}",
        run_out.stdout_lossy(),
        run_out.stderr_lossy()
    );

    let explain_out = kayo_process::run(
        &ProcessSpec::new(&relocated)
            .current_dir(dir.path())
            .args(["inspect", "explain", "readonly-tape-mutation"]),
    )
    .expect("run relocated kayo inspect explain");
    assert!(
        explain_out.success(),
        "relocated kayo explain failed: {}",
        explain_out.stderr_lossy()
    );
}

#[cfg(feature = "legacy-kore-k")]
#[test]
fn flow_gate_set_comparator_checks_all_elements_without_early_none() {
    // Two sets whose element[0] differs in raw order (nested unsorted Set) yet compares equal,
    // while element[1] genuinely differs. Previously `return diff;` returned `None` at idx 0!
    let expected = AnswerTerm::Set(vec![
        AnswerTerm::Set(vec![
            AnswerTerm::String("a".to_owned()),
            AnswerTerm::String("b".to_owned()),
        ]),
        AnswerTerm::String("x".to_owned()),
    ]);
    let actual = AnswerTerm::Set(vec![
        AnswerTerm::Set(vec![
            AnswerTerm::String("b".to_owned()),
            AnswerTerm::String("a".to_owned()),
        ]),
        AnswerTerm::String("y".to_owned()),
    ]);
    assert!(
        compare_answer_terms(&expected, &actual).is_some(),
        "set comparator must detect element[1] mismatch even when element[0] differs in raw order"
    );
}
