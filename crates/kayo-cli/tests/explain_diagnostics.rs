//! CLI integration tests for `kayo explain` and source-annotated / `--json` diagnostic rendering.

use std::path::PathBuf;
use std::process::Command;

fn kayo_bin() -> &'static str {
    env!("CARGO_BIN_EXE_kayo")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

#[test]
fn explain_single_code_text_and_json() {
    let out = Command::new(kayo_bin())
        .args(["explain", "readonly-tape-mutation"])
        .output()
        .expect("run kayo explain");
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("readonly-tape-mutation"));
    assert!(stdout.contains("Explanation:"));
    assert!(stdout.contains("How to fix:"));

    let json_out = Command::new(kayo_bin())
        .args(["--json", "explain", "readonly-tape-mutation"])
        .output()
        .expect("run kayo --json explain");
    assert!(json_out.status.success());
    let parsed: serde_json::Value =
        serde_json::from_slice(&json_out.stdout).expect("valid explain json");
    assert_eq!(parsed["code"], "readonly-tape-mutation");
    assert_eq!(parsed["phase"], "static");
    assert!(parsed["explanation"].as_str().is_some_and(|s| !s.is_empty()));
}

#[test]
fn explain_list_and_manifest_examples() {
    let list_out = Command::new(kayo_bin())
        .args(["--json", "explain", "--list", "--phase", "static"])
        .output()
        .expect("run kayo explain --list");
    assert!(list_out.status.success());
    let parsed: serde_json::Value =
        serde_json::from_slice(&list_out.stdout).expect("valid list json");
    let count = parsed["count"].as_u64().expect("count");
    assert!(count >= 50, "expected >= 50 static codes, got {count}");

    let manifest_dir = repo_root().join("semantics/kayo-lang");
    let ex_out = Command::new(kayo_bin())
        .args([
            "explain",
            "readonly-tape-mutation",
            "--manifest",
            manifest_dir.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run kayo explain --manifest");
    assert!(
        ex_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&ex_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&ex_out.stdout);
    assert!(
        stdout.contains("Verified corpus examples"),
        "expected verified corpus example section:\n{stdout}"
    );
    assert!(
        stdout.contains("22-refuse-readonly-mutation"),
        "expected matching hillclimb.toml case:\n{stdout}"
    );
}

#[test]
fn explain_unknown_code_suggests_close_match() {
    let out = Command::new(kayo_bin())
        .args(["explain", "readonly-tape-mutaton"])
        .output()
        .expect("run kayo explain typo");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("did you mean `readonly-tape-mutation`"),
        "expected typo suggestion in stderr:\n{stderr}"
    );
}

#[test]
fn dsl_check_renders_snippet_and_json_diagnostic_on_refusal() {
    let refusal_file = repo_root().join("semantics/kayo-lang/corpus/22-refuse-readonly-mutation.kayo");

    let text_out = Command::new(kayo_bin())
        .args(["dsl", "check", refusal_file.to_str().expect("utf8 path")])
        .output()
        .expect("run kayo dsl check");
    assert!(!text_out.status.success());
    let stderr = String::from_utf8_lossy(&text_out.stderr);
    assert!(
        stderr.contains("error[readonly-tape-mutation]"),
        "expected annotate-snippets header:\n{stderr}"
    );
    assert!(
        stderr.contains("schedule: s => s + 1"),
        "expected source snippet in stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("kayo explain readonly-tape-mutation"),
        "expected explain hint in stderr:\n{stderr}"
    );

    let json_out = Command::new(kayo_bin())
        .args([
            "--json",
            "dsl",
            "check",
            refusal_file.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run kayo --json dsl check");
    assert!(!json_out.status.success());
    let diag: serde_json::Value =
        serde_json::from_slice(&json_out.stderr).expect("valid diagnostic json on stderr");
    assert_eq!(diag["kind"], "refusal");
    assert_eq!(diag["code"], "readonly-tape-mutation");
    assert_eq!(diag["explain"], "kayo explain readonly-tape-mutation");
    assert!(diag["path"].as_str().is_some_and(|p| p.ends_with("22-refuse-readonly-mutation.kayo")));
    assert_eq!(diag["span"]["line"], 9);
}

#[test]
fn world2_cycles_refused_before_emission() {
    let dir = tempfile::tempdir().expect("temporary directory");
    let file = dir.path().join("cycle.kayo");
    std::fs::write(&file, "query q() -> Bool { base() } law base: q();").expect("cycle");
    for command in ["check", "emit"] {
        let out = Command::new(kayo_bin())
            .args(["dsl", command])
            .arg(&file)
            .output()
            .expect("run kayo");
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("world2-cycle"), "{command}: {stderr}");
    }
}
