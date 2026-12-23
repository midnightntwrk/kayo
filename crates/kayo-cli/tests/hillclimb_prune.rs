//! CLI integration tests for `kayo hillclimb --prune` and `--prune-domain`.
#![forbid(unsafe_code)]

use std::fs;
use std::path::Path;

use kayo_process::{ProcessOutput, ProcessSpec};
use serde_json::Value;

const MANIFEST: &str = r#"
[spec]
entry = "spec.kayo"
driver = "source"

[[corpus]]
name = "core"
glob = "core/*.txt"

[[corpus]]
name = "regression"
glob = "regression/*.txt"

[[subject]]
kind = "native"

[coverage]
domain = "core"

[domain.single]
cases = ["c2"]
"#;

const SPEC: &str = r#"
fn special(s: Str) -> Str { "ok:special" }
fn plain(s: Str) -> Str { "ok:plain" }
fn eval_source(s: Str) -> Str { if (s == "special") { special(s) } else { plain(s) } }
"#;

fn corpus() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    let write = |path: &str, text: &str| {
        let path = dir.path().join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, text).expect("write");
    };
    write("hillclimb.toml", MANIFEST);
    write("spec.kayo", SPEC);
    for (id, text) in [("c0", "plain"), ("c1", "plain"), ("c2", "special")] {
        write(&format!("core/{id}.txt"), text);
    }
    for id in ["r0", "r1", "r2"] {
        write(&format!("regression/{id}.txt"), "plain");
    }
    dir
}

fn hillclimb(dir: &Path, args: &[&str]) -> ProcessOutput {
    let base = ["hillclimb", ".", "--no-cache", "--no-mutations", "--no-prove", "--no-fuzz"];
    let args: Vec<&str> = base.iter().chain(args).copied().collect();
    kayo_process::run(
        &ProcessSpec::new(env!("CARGO_BIN_EXE_kayo")).current_dir(dir).args(args),
    )
    .expect("run kayo")
}

fn files(dir: &Path) -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    for sub in ["", "core", "regression"] {
        for entry in fs::read_dir(dir.join(sub)).expect("read dir") {
            out.push(entry.expect("entry").path());
        }
    }
    out.sort();
    out
}

#[test]
fn prune_text_is_deterministic_and_modifies_nothing() {
    let dir = corpus();
    let before = files(dir.path());
    let out = hillclimb(dir.path(), &["--prune"]);
    let text = out.stdout_lossy();
    assert!(
        text.starts_with("Corpus prune report [domain=core]: spanning=2/3 cases ("),
        "{text}\n{}",
        out.stderr_lossy()
    );
    assert!(text.contains("| unique_witness=1 | zero_marginal=1\n"), "{text}");
    assert!(
        text.contains("Zero-marginal cases — candidates for removal or missing-obligation audit"),
        "{text}"
    );
    assert!(text.contains("\n  c1  (") && text.contains("core/c1.txt, corpus=core)\n"), "{text}");
    assert!(text.contains("Load-bearing unique witnesses: 1\n  c2 ("), "{text}");
    assert!(!text.contains("regression/"), "{text}");
    assert_eq!(hillclimb(dir.path(), &["--prune"]).stdout, out.stdout);
    assert_eq!(files(dir.path()), before);
}

#[test]
fn prune_json_and_domains() {
    let dir = corpus();
    let json = |args: &[&str]| -> Value {
        let out = hillclimb(dir.path(), args);
        serde_json::from_slice(&out.stdout)
            .unwrap_or_else(|e| panic!("{e}: {}\n{}", out.stdout_lossy(), out.stderr_lossy()))
    };
    let whole = json(&["--json", "--prune"]);
    assert_eq!(whole["domain"], "core");
    assert_eq!(whole["total_holding_cases"], 3);
    assert_eq!(whole["zero_marginal_cases"][0]["case_id"], "c1");
    assert_eq!(whole["zero_marginal_cases"][0]["corpus"], "core");
    assert_eq!(whole["unique_witness_cases"][0]["case_id"], "c2");

    let single = json(&["--json", "--prune", "--prune-domain", "single"]);
    assert_eq!(single["domain"], "single");
    assert_eq!(single["minimal_spanning_cases"], serde_json::json!(["c2"]));
    assert_eq!(json(&["--json", "--prune-domain", "single"]), single);

    let regression = json(&["--json", "--prune", "--prune-domain", "regression"]);
    assert_eq!(regression["zero_marginal_cases"], serde_json::json!([]));
    assert_eq!(regression["outside_coverage"], 3);
}

#[test]
fn unknown_prune_domain_and_conflicting_modes_are_rejected() {
    let dir = corpus();
    let out = hillclimb(dir.path(), &["--prune", "--prune-domain", "ghost"]);
    assert!(!out.success());
    assert!(
        out.stderr_lossy()
            .contains("unknown domain `ghost` (expected one of: all, core, regression, single)"),
        "{}",
        out.stderr_lossy()
    );
    assert!(out.stdout.is_empty());
    assert!(!hillclimb(dir.path(), &["--prune", "--next"]).success());
}
