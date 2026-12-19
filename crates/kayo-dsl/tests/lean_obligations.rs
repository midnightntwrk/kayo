#![forbid(unsafe_code)]
//! Live Z3, Lean and `KayoPlausible` integration.

use kayo_dsl::lang::{
    audit::{AuditOptions, html::render_audit_html, run_audit},
    backend::lean::{TOOLCHAIN, obligations},
    compare::{CompareLeg, lean_toolchain_available},
    elaborate_spec,
    prove::{prove_core_laws_with_z3, z3_available},
};
use std::{fs, process::Command};

const SOURCE: &str = r"
law identity_list: forall xs: List<Int>. List::len(List::concat(xs, [])) == List::len(xs);
law too_short: forall xs: List<Int>. List::len(xs) < 3;
enum ExprTree { Leaf(Int), Node(ExprTree, ExprTree) }
law tree_refl: forall t: ExprTree. t == t;
enum Rose { Branch(List<Rose>) }
law rose_refl: forall r: Rose. r == r;
law result_refl: forall r: Result<Int, Str>. r == r;
law int_struct: forall x: Int. List::len([x]) == 1;
machine Count {
 tapes { x: Int }
 rule inc() { x: n => n + 1 }
}
law trace_refl: forall t: Trace<Count>. t == t;
law step_l: forall [s,t] in Count::steps. List::len([s.tapes.x]) == 1;
law run_l: forall [s, .., t] in Count::runs. t.tapes.x > s.tapes.x;
law known: forall x: Int. x == x;
test smoke { known(42) }
";

#[test]
fn unknown_laws_compile_and_shrink() {
    if !z3_available() || !lean_toolchain_available() {
        return;
    }
    let core = elaborate_spec(SOURCE).expect("structural laws");
    let report = prove_core_laws_with_z3(&core).expect("Z3");
    assert_eq!((report.unknown, report.proved), (9, 1));
    let dir = tempfile::tempdir().expect("temporary Lake package");
    let root = dir.path();
    obligations::write(&core, &report, root).expect("generate");
    assert_eq!(
        fs::read_to_string(root.join("lean-toolchain"))
            .expect("pin")
            .trim(),
        TOOLCHAIN
    );
    let src = fs::read_to_string(root.join("Obligations.lean")).expect("statements");
    assert!(src.contains("def identity_list_stmt : Prop := KayoSpec.law_identity_list"));
    assert!(src.contains("def too_short_stmt : Prop := KayoSpec.law_too_short"));
    assert!(!src.contains("known_stmt"));
    for p in [root.to_owned(), root.join("Spec")] {
        for file in fs::read_dir(p).expect("sources") {
            let path = file.expect("file").path();
            if path.extension().is_some_and(|e| e == "lean") {
                let text = fs::read_to_string(path).expect("source");
                for forbidden in [
                    "sorry",
                    "admit",
                    "native_decide",
                    "unsafe",
                    "implemented_by",
                    "axiom",
                    "partial def",
                    "KoreLean",
                ] {
                    assert!(!text.contains(forbidden), "{forbidden}");
                }
            }
        }
    }
    let output = Command::new("lake")
        .current_dir(root)
        .args(["build"])
        .output()
        .expect("Lake build");
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.status.success() && !log.contains("warning:"),
        "{log}"
    );
    let output = Command::new("lake")
        .current_dir(root)
        .args(["exe", "check-obligations", "--json"])
        .output()
        .expect("run checks");
    assert_eq!(output.status.code(), Some(1));
    let rows: Vec<serde_json::Value> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|s| serde_json::from_str(s).ok())
        .collect();
    assert_eq!(rows.len(), report.unknown, "{output:?}");
    assert_eq!(rows[0]["status"], "passed");
    assert_eq!(rows[0]["tests"], 500);
    assert_eq!(rows[1]["status"], "falsified");
    assert_eq!(rows[1]["witness"], "[0, 0, 0]");
    assert!(rows[1]["shrinkSteps"].as_u64().is_some_and(|k| k > 0));
    for row in &rows[2..] {
        assert_eq!(row["status"], "passed", "{row}");
    }
    eprintln!("{rows:?}");
}

#[test]
fn proofs_panel_keeps_sampled_laws_pending() {
    if !z3_available() || !lean_toolchain_available() {
        return;
    }
    let dir = tempfile::tempdir().expect("spec");
    let path = dir.path().join("example.kayo");
    fs::write(&path, SOURCE).expect("write spec");
    let report = run_audit(
        &path,
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("audit");
    assert_eq!(report.proofs.lean_pending_laws.len(), 9);
    let html = render_audit_html(&report, false);
    assert!(
        html.contains("Obligations.identity_list_stmt")
            && html.contains("KayoPlausible passed (500 tests)")
    );
    assert!(html.contains("Obligations.too_short_stmt") && html.contains("falsified [[0, 0, 0]]"));
    assert!(!report.soundness_ok);
}

#[test]
fn pending_query_laws_compile_and_are_falsified() {
    if !z3_available() || !lean_toolchain_available() {
        return;
    }
    let source = "query q() -> Bool { false } law bad: q();
        const answer: Int = 42;
        struct Boxed { value: Int }
        fn helper(x: Boxed) -> Bool { x.value != answer }
        query derived() -> Bool { inner() }
        query inner() -> Bool { helper(new Boxed { value: answer }) }
        law also_bad: derived();";
    let core = elaborate_spec(source).expect("query laws");
    let report = prove_core_laws_with_z3(&core).expect("Z3");
    assert_eq!(report.unknown, 2);
    let dir = tempfile::tempdir().expect("package");
    obligations::write(&core, &report, dir.path()).expect("emit obligations");
    let output = Command::new("lake")
        .current_dir(dir.path())
        .args(["exe", "check-obligations", "--json"])
        .output()
        .expect("run obligations");
    let rows = String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 2, "{output:?}");
    assert_eq!(output.status.code(), Some(1));
    for row in rows {
        assert_eq!(row["status"], "falsified", "{row}");
    }
}

#[test]
fn query_calling_law_compiles_and_is_falsified() {
    if !z3_available() || !lean_toolchain_available() {
        return;
    }
    let core = elaborate_spec("query q() -> Bool { base() } law base: false; law bad: q();")
        .expect("law dependency");
    let report = prove_core_laws_with_z3(&core).expect("Z3");
    assert_eq!(report.unknown, 1);
    let dir = tempfile::tempdir().expect("package");
    obligations::write(&core, &report, dir.path()).expect("emit obligations");
    assert_eq!(
        fs::read_to_string(dir.path().join("lean-toolchain"))
            .expect("pin")
            .trim(),
        "leanprover/lean4:v4.37.0"
    );
    let output = Command::new("lake")
        .current_dir(dir.path())
        .args(["exe", "check-obligations", "--json"])
        .output()
        .expect("run checks");
    assert_eq!(output.status.code(), Some(1));
    let rows = String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 1, "{output:?}");
    assert_eq!(rows[0]["name"], "bad");
    assert_eq!(rows[0]["status"], "falsified");
}
