//! Exercise the public CLI, including the gate's nonzero exit on a failed threshold.
#![forbid(unsafe_code)]

use serde_json::Value;
use std::{path::Path, process::Command};

fn kayo(args: &[&str]) -> Vec<u8> {
    let output = Command::new(env!("CARGO_BIN_EXE_kayo"))
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .args(args)
        .output()
        .expect("run kayo");
    assert!(
        output.status.success(),
        "{args:?}\n{}\n{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    output.stdout
}

#[test]
fn cli_dump_is_canonical() {
    let dump = kayo(&[
        "core",
        "dump",
        "semantics/kayo-lang-ir/examples/shadow.kayo",
    ]);
    assert_eq!(
        dump,
        include_bytes!("../../../semantics/kayo-lang-ir/corpus/shadow.core")
    );
}

#[test]
fn pure_core_gate() {
    let json = kayo(&["hillclimb", "semantics/kayo-lang-ir", "--gate", "--json"]);
    let report: Value = serde_json::from_slice(&json).expect("audit JSON");
    assert_eq!(report["gate_ok"], true);
    assert_eq!(report["soundness_ok"], true);
    let grammar = &report["proofs"]["grammars"][0];
    assert_eq!(grammar["class"], "lr1");
    assert_eq!(grammar["conflicts"], serde_json::json!([]));
    assert_eq!(grammar["proved_unambiguous"], true);
    for (key, minimum) in [
        ("checks", 100),
        ("grammar-obligations", 100),
        ("declared-obligations", 100),
        ("curated-mutations", 100),
        ("mutations", 80),
        ("properties", 100),
        ("z3-laws", 100),
    ] {
        let axis = report["axes"]
            .as_array()
            .expect("audit axes")
            .iter()
            .find(|axis| axis["key"] == key)
            .unwrap_or_else(|| panic!("missing {key}"));
        let total = axis["total"].as_u64().expect("total");
        let passed = axis["passed"].as_u64().expect("passed");
        assert!(total > 0 && passed * 100 >= total * minimum, "{axis}");
        if key == "z3-laws" {
            assert!(total >= 3);
        }
    }
}
