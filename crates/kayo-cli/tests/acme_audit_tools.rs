#![forbid(unsafe_code)]
//! End-to-end CLI proof that a 3rd-party external tool (`acme-audit` via `[dev-dependencies]` +
//! `[tools]`) and a pure `[tools]`-only IDE spec (`toy_lang_tools`) run with zero compiler PRs.

use std::path::{Path, PathBuf};
use std::time::Duration;

use kayo_process::ProcessSpec;
use serde_json::{Value, json};

fn ide_fixture_dir(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../kayo-lang-eval/tests/fixtures/ide")
        .join(rel)
}

fn run_acme_audit_call(spec_arg: &str, payload_args: &str, sandbox: &str) -> kayo_process::ProcessOutput {
    ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args([
            "tools",
            "call",
            "--spec",
            spec_arg,
            "--effect",
            "SecurityAudit",
            "--rule",
            "audit",
            "--args",
            payload_args,
            "--sandbox",
            sandbox,
            "--json",
        ])
        .timeout(Duration::from_secs(120))
        .run()
        .expect("run kayo tools call")
}

#[test]
fn acme_audit_third_party_tool_list_and_call_end_to_end() {
    let app_manifest = ide_fixture_dir("acme_audit/app/kayo.toml");
    let spec_arg = app_manifest.to_str().expect("utf8 path");

    let list_out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args(["tools", "list", "--spec", spec_arg, "--json"])
        .timeout(Duration::from_secs(60))
        .run()
        .expect("run kayo tools list");
    assert!(
        list_out.success(),
        "kayo tools list failed:\nstdout={}\nstderr={}",
        list_out.stdout_lossy(),
        list_out.stderr_lossy()
    );
    let list_json: Value =
        serde_json::from_slice(&list_out.stdout).expect("valid tools list JSON");
    let handlers = list_json["handlers"].as_array().expect("handlers array");
    assert_eq!(handlers.len(), 1, "{list_json}");
    let h = &handlers[0];
    assert_eq!(h["tool"], json!("audit"));
    assert_eq!(h["handler"], json!("ToyAudit"));
    assert_eq!(h["stateless"], json!(true));
    assert_eq!(h["effects"][0]["package"], json!("acme-audit"));
    assert_eq!(h["effects"][0]["version"], json!("0.1.0"));
    assert_eq!(h["effects"][0]["effect"], json!("SecurityAudit"));
    assert_eq!(
        h["effects"][0]["contract_digest"].as_str().map(str::len),
        Some(64)
    );
    assert_eq!(
        h["effects"][0]["law_digest"].as_str().map(str::len),
        Some(64)
    );
    let audit_rule = &h["rules"][0];
    assert_eq!(audit_rule["name"], json!("audit"));
    assert_eq!(audit_rule["synthetic_fn"], json!("__tool__ToyAudit__audit"));
    assert_eq!(audit_rule["backends"]["core"], json!(true));
    assert_eq!(audit_rule["backends"]["native"], json!(true));
    assert_eq!(
        audit_rule["backends"]["wasm"],
        json!(cfg!(feature = "wasm-hooks"))
    );

    let payload_args =
        r#"[[["ok.kayo", "pub fn clean() -> U64 { 1 }"], ["bad.kayo", "let x = \"UNSAFE_BACKDOOR\";"]]]"#;
    let expected_result = json!(["FAIL:bad.kayo:forbidden UNSAFE_BACKDOOR"]);

    for sandbox in ["core", "native"] {
        let out = run_acme_audit_call(spec_arg, payload_args, sandbox);
        assert!(
            out.success(),
            "kayo tools call --sandbox {sandbox} failed:\nstdout={}\nstderr={}",
            out.stdout_lossy(),
            out.stderr_lossy()
        );
        let call_json: Value = serde_json::from_slice(&out.stdout).expect("valid call JSON");
        assert_eq!(call_json["handler"], json!("ToyAudit"));
        assert_eq!(call_json["rule"], json!("audit"));
        assert_eq!(call_json["backend"], json!(sandbox));
        assert_eq!(call_json["result"], expected_result);
    }

    let wasm_out = run_acme_audit_call(spec_arg, payload_args, "wasm");
    #[cfg(feature = "wasm-hooks")]
    {
        assert!(
            wasm_out.success(),
            "kayo tools call --sandbox wasm failed:\nstdout={}\nstderr={}",
            wasm_out.stdout_lossy(),
            wasm_out.stderr_lossy()
        );
        let wasm_json: Value = serde_json::from_slice(&wasm_out.stdout).expect("valid wasm JSON");
        assert_eq!(wasm_json["backend"], json!("wasm"));
        assert_eq!(wasm_json["result"], expected_result);
    }
    #[cfg(not(feature = "wasm-hooks"))]
    {
        assert!(!wasm_out.success());
        assert!(
            wasm_out.stderr_lossy().contains("wasm-hooks"),
            "expected wasm-hooks hint on stderr: {}",
            wasm_out.stderr_lossy()
        );
    }
}

#[test]
fn inspect_tools_only_emits_no_deprecation_while_legacy_ide_emits_nonfatal_deprecation() {
    let tools_manifest = ide_fixture_dir("toy_lang_tools/kayo.toml");
    let tools_out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args([
            "inspect",
            "--spec",
            tools_manifest.to_str().expect("utf8 path"),
            "--capabilities",
            "--json",
        ])
        .timeout(Duration::from_secs(60))
        .run()
        .expect("run kayo inspect toy_lang_tools");
    assert!(
        tools_out.success(),
        "toy_lang_tools inspect failed: {}",
        tools_out.stderr_lossy()
    );
    assert!(
        !tools_out.stderr_lossy().contains("deprecated"),
        "pure [tools] spec must not emit legacy [ide] deprecation: {}",
        tools_out.stderr_lossy()
    );
    let caps: Value = serde_json::from_slice(&tools_out.stdout).expect("valid caps JSON");
    assert_eq!(caps["spec_name"], json!("toy-lang-tools"));
    assert_eq!(caps["has_grammar"], json!(true));
    assert_eq!(caps["has_hover"], json!(true));

    let legacy_manifest = ide_fixture_dir("toy_isa/kayo.toml");
    let legacy_out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args([
            "inspect",
            "--spec",
            legacy_manifest.to_str().expect("utf8 path"),
            "--capabilities",
            "--json",
        ])
        .timeout(Duration::from_secs(60))
        .run()
        .expect("run kayo inspect toy_isa");
    assert!(
        legacy_out.success(),
        "legacy [ide] inspect must remain non-fatal: {}",
        legacy_out.stderr_lossy()
    );
    assert!(
        legacy_out.stderr_lossy().contains("deprecated"),
        "legacy [ide] fallback should emit non-fatal deprecation notice on stderr: {}",
        legacy_out.stderr_lossy()
    );
    let legacy_caps: Value =
        serde_json::from_slice(&legacy_out.stdout).expect("valid legacy caps JSON");
    assert_eq!(legacy_caps["spec_name"], json!("toy-isa"));
    assert_eq!(legacy_caps["has_grammar"], json!(false));
    assert_eq!(legacy_caps["has_hover"], json!(false));
}
