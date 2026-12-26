//! Exercise the public CLI, including the pure Core IR scorecard.
#![forbid(unsafe_code)]

use kayo_process::ProcessSpec;
use serde_json::Value;
use std::path::Path;

fn kayo(args: &[&str]) -> Vec<u8> {
    let output = kayo_process::run(
        &ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .args(args),
    )
    .expect("run kayo");
    assert!(
        output.success(),
        "{args:?}\n{}\n{}",
        output.stderr_lossy(),
        output.stdout_lossy()
    );
    output.stdout
}

#[test]
fn cli_dump_is_canonical() {
    let dump = kayo(&[
        "internal",
        "core-dump",
        "semantics/kayo-lang-ir/examples/shadow.kayo",
    ]);
    assert_eq!(
        dump,
        include_bytes!("../../../semantics/kayo-lang-ir/corpus/shadow.core")
    );
}

#[test]
fn pure_core_gate() {
    let json = kayo(&[
        "hillclimb",
        "semantics/kayo-lang-ir",
        "--legs",
        "core-eval",
        "--json",
    ]);
    let report: Value = serde_json::from_slice(&json).expect("audit JSON");
    assert_eq!(
        report["gate_failures"],
        serde_json::json!([
            "manifest [[subject]] role `spec` requires native, symbolic, kore-lean, lean; disabled by --legs"
        ])
    );
    assert_eq!(report["soundness_ok"], true);
    for entry in report["curated_mutations"]["entries"]
        .as_array()
        .expect("curated mutations")
    {
        assert_eq!(entry["holds"], true, "{entry}");
        match entry["status"].as_str() {
            Some("killed") => assert!(entry["killer_case"].is_string(), "{entry}"),
            Some("static_refused") => {}
            other => panic!("unexpected curated mutation status {other:?}: {entry}"),
        }
    }
    let grammar = &report["proofs"]["grammars"][0];
    assert_eq!(grammar["class"], "lr1");
    assert_eq!(grammar["conflicts"], serde_json::json!([]));
    assert_eq!(grammar["proved_unambiguous"], true);
    for key in [
        "checks",
        "rule-obligations",
        "grammar-obligations",
        "declared-obligations",
        "curated-mutations",
        "mutations",
        "properties",
        "z3-laws",
    ] {
        let axis = report["axes"]
            .as_array()
            .expect("audit axes")
            .iter()
            .find(|axis| axis["key"] == key)
            .unwrap_or_else(|| panic!("missing {key}"));
        let total = axis["total"].as_u64().expect("total");
        let passed = axis["passed"].as_u64().expect("passed");
        assert!(total > 0, "{axis}");
        assert_eq!(passed, total, "{axis}");
        if key == "z3-laws" {
            assert_eq!(total, 4);
        }
    }
}
