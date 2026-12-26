//! CLI integration tests for `kayo explain` and source-annotated / `--json` diagnostic rendering.

use std::path::PathBuf;

use kayo_process::{ProcessOutput, ProcessSpec};

fn run_kayo(args: &[&str]) -> ProcessOutput {
    kayo_process::run(&ProcessSpec::new(env!("CARGO_BIN_EXE_kayo")).args(args)).expect("run kayo")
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
    let out = run_kayo(&["inspect", "explain", "readonly-tape-mutation"]);
    assert!(out.success(), "stderr: {}", out.stderr_lossy());
    for phase in ["static", "runtime"] {
        let phased = run_kayo(&[
            "inspect",
            "explain",
            &format!("refused:{phase}:readonly-tape-mutation"),
        ]);
        assert!(phased.success(), "{}", phased.stderr_lossy());
        assert_eq!(phased.stdout, out.stdout);
    }
    let stdout = out.stdout_lossy();
    assert!(stdout.contains("readonly-tape-mutation"));
    assert!(stdout.contains("Explanation:"));
    assert!(stdout.contains("How to fix:"));

    let json_out = run_kayo(&["--json", "inspect", "explain", "readonly-tape-mutation"]);
    assert!(json_out.success());
    let parsed: serde_json::Value =
        serde_json::from_slice(&json_out.stdout).expect("valid explain json");
    assert_eq!(parsed["schema"], "kayo-inspect-explain/1");
    assert_eq!(parsed["code"], "readonly-tape-mutation");
    assert_eq!(parsed["phase"], "static");
    assert!(parsed["explanation"].as_str().is_some_and(|s| !s.is_empty()));
}

#[test]
fn explain_list_and_manifest_examples() {
    let list_out = run_kayo(&["--json", "inspect", "explain", "--list", "--phase", "static"]);
    assert!(list_out.success());
    let parsed: serde_json::Value =
        serde_json::from_slice(&list_out.stdout).expect("valid list json");
    assert_eq!(parsed["schema"], "kayo-inspect-explain/1");
    let count = parsed["count"].as_u64().expect("count");
    assert!(count >= 50, "expected >= 50 static codes, got {count}");

    let manifest_dir = repo_root().join("semantics/kayo-lang");
    let ex_out = run_kayo(&[
        "inspect",
        "explain",
        "readonly-tape-mutation",
        "--manifest",
        manifest_dir.to_str().expect("utf8 path"),
    ]);
    assert!(ex_out.success(), "stderr: {}", ex_out.stderr_lossy());
    let stdout = ex_out.stdout_lossy();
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
    let out = run_kayo(&["inspect", "explain", "readonly-tape-mutaton"]);
    assert!(!out.success());
    let stderr = out.stderr_lossy();
    assert!(
        stderr.contains("did you mean `readonly-tape-mutation`"),
        "expected typo suggestion in stderr:\n{stderr}"
    );
}

#[test]
fn dsl_check_renders_snippet_and_json_diagnostic_on_refusal() {
    let refusal_file = repo_root().join("semantics/kayo-lang/corpus/22-refuse-readonly-mutation.kayo");

    let text_out = run_kayo(&["check", refusal_file.to_str().expect("utf8 path")]);
    assert!(!text_out.success());
    let stderr = text_out.stderr_lossy();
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

    let json_out = run_kayo(&[
        "--json",
        "check",
        refusal_file.to_str().expect("utf8 path"),
    ]);
    assert!(!json_out.success());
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
    let file_str = file.to_string_lossy().into_owned();
    for argv in [
        vec!["check", &file_str],
        vec!["build", "emit", &file_str],
    ] {
        let out = run_kayo(&argv);
        assert!(!out.success());
        let stderr = out.stderr_lossy();
        assert!(stderr.contains("world2-cycle"), "{argv:?}: {stderr}");
    }
}

#[test]
fn json_flag_emits_structured_error_envelope_for_non_lang_errors_and_core_dump() {
    let err_out = run_kayo(&["--json", "inspect", "explain", "no-such-refusal-code"]);
    assert!(!err_out.success());
    let envelope: serde_json::Value =
        serde_json::from_slice(&err_out.stderr).expect("valid JSON error envelope on stderr");
    assert_eq!(envelope["schema"], "kayo-error/1");
    assert_eq!(envelope["kind"], "invalid-argument");
    assert!(
        envelope["message"]
            .as_str()
            .is_some_and(|m| m.contains("no-such-refusal-code")),
        "{envelope}"
    );

    let tool_code = run_kayo(&["--json", "inspect", "explain", "tool-eval-refused"]);
    assert!(tool_code.success(), "stderr: {}", tool_code.stderr_lossy());
    let explained: serde_json::Value =
        serde_json::from_slice(&tool_code.stdout).expect("valid explain json");
    assert_eq!(explained["code"], "tool-eval-refused");

    let dump_out = run_kayo(&[
        "--json",
        "internal",
        "core-dump",
        repo_root()
            .join("semantics/kayo-lang-ir/examples/shadow.kayo")
            .to_str()
            .expect("utf8 path"),
    ]);
    assert!(dump_out.success(), "stderr: {}", dump_out.stderr_lossy());
    let dump_json: serde_json::Value =
        serde_json::from_slice(&dump_out.stdout).expect("valid core dump json");
    assert_eq!(dump_json["schema"], "kayo-core-dump/1");
    assert_eq!(
        dump_json["core"].as_str(),
        Some(include_str!("../../../semantics/kayo-lang-ir/corpus/shadow.core"))
    );
}
