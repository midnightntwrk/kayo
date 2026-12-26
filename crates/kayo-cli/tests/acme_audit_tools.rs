#![forbid(unsafe_code)]
//! End-to-end CLI proof that a 3rd-party external tool (`acme-audit` via `[dev-dependencies]` +
//! `[tools]`) and a pure `[tools]`-only IDE spec (`toy_lang_tools`) run with zero compiler PRs.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

use kayo_process::{ProcessSpec, StderrMode, StreamingChild};
use serde_json::{Value, json};
use tempfile::tempdir;

fn ide_fixture_dir(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../kayo-lang-eval/tests/fixtures/ide")
        .join(rel)
}

fn run_acme_audit_call(spec_arg: &str, payload_args: &str, sandbox: &str) -> kayo_process::ProcessOutput {
    ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args([
            "inspect",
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
        .args(["inspect", "tools", "list", "--spec", spec_arg, "--json"])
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
    assert_eq!(
        audit_rule["synthetic_fn"],
        json!(kayo_dsl::lang::tool_contract::synthesized_tool_fn_name("ToyAudit", "audit"))
    );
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

fn copy_tree(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).expect("mkdir dst");
    for entry in fs::read_dir(src).expect("read src dir") {
        let entry = entry.expect("dir entry");
        let path = entry.path();
        let target = dst.join(entry.file_name());
        if path.is_dir() {
            copy_tree(&path, &target);
        } else if path.is_file() {
            fs::copy(&path, &target).expect("copy file");
        }
    }
}

struct McpSubprocess {
    child: StreamingChild,
    stdin: Option<std::process::ChildStdin>,
    stdout: BufReader<std::process::ChildStdout>,
}

impl McpSubprocess {
    fn spawn(spec: &Path, sandbox: &str) -> Self {
        let proc_spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "serve",
                "mcp",
                "--stdio",
                "--spec",
                spec.to_str().expect("utf8 spec path"),
                "--sandbox",
                sandbox,
            ])
            .stderr_mode(StderrMode::default())
            .timeout(Duration::from_secs(120));
        let mut child = StreamingChild::spawn(&proc_spec).expect("spawn kayo mcp");
        let stdin = child.take_stdin().expect("stdin");
        let stdout = BufReader::new(child.take_stdout().expect("stdout"));
        Self {
            child,
            stdin: Some(stdin),
            stdout,
        }
    }

    fn request(&mut self, id: u64, method: &str, params: &Value) -> Value {
        let msg = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        });
        let stdin = self.stdin.as_mut().expect("stdin open");
        let line = serde_json::to_string(&msg).expect("encode json");
        stdin.write_all(line.as_bytes()).expect("write line");
        stdin.write_all(b"\n").expect("write newline");
        stdin.flush().expect("flush");

        let mut resp_line = String::new();
        let n = self.stdout.read_line(&mut resp_line).expect("read stdout");
        assert!(
            n > 0,
            "unexpected EOF from kayo mcp; stderr={}",
            self.child.stderr_tail()
        );
        let resp: Value = serde_json::from_str(resp_line.trim()).expect("valid JSON-RPC");
        assert_eq!(resp["id"], json!(id));
        resp
    }

    fn close(mut self) {
        self.stdin.take();
        let status = self.child.wait().expect("wait kayo mcp");
        assert!(
            status.success(),
            "expected clean exit, got {status:?}; stderr={}",
            self.child.stderr_tail()
        );
    }
}

#[test]
fn mcp_bridges_acme_audit_custom_tool_with_wasm_sandbox_drift_and_reload() {
    // 1. Copy acme_audit workspace so we can test live on-disk drift + reload safely.
    let tmp = tempdir().expect("tempdir");
    let ws_copy = tmp.path().join("acme_audit");
    copy_tree(&ide_fixture_dir("acme_audit"), &ws_copy);
    let app_manifest = ws_copy.join("app/kayo.toml");

    // 2. Pure IDE-only `[tools]` spec (`toy_lang_tools`) must still expose the EXACT 11 core tools.
    let toy_tools_manifest = ide_fixture_dir("toy_lang_tools/kayo.toml");
    let mut ide_only_client = McpSubprocess::spawn(&toy_tools_manifest, "core");
    let _ = ide_only_client.request(1, "initialize", &json!({"protocolVersion": "2025-11-25"}));
    let ide_list = ide_only_client.request(2, "tools/list", &json!({}));
    let ide_names: Vec<&str> = ide_list["result"]["tools"]
        .as_array()
        .expect("tools array")
        .iter()
        .map(|t| t["name"].as_str().expect("tool name"))
        .collect();
    assert_eq!(
        ide_names,
        vec![
            "kayo_capabilities",
            "kayo_inspect",
            "kayo_symbol",
            "kayo_query",
            "kayo_try_law",
            "kayo_diff_spec",
            "kayo_trace_summary",
            "kayo_trace_bisect",
            "kayo_trace_watch",
            "kayo_trace_step",
            "kayo_trace_replay_probe",
        ],
        "IDE-only [tools] spec must keep exact 11 core MCP tools"
    );
    ide_only_client.close();

    // 3. Custom `[tools]` spec (`acme-audit`) exposes `tool__ToyAudit__audit`, executes it
    //    (including under `--sandbox wasm` when `wasm-hooks` is enabled), enforces `-32001` drift
    //    on `tools/audit.kayo` edit, and re-discovers tools on `allow_reload: true`.
    let sandbox = if cfg!(feature = "wasm-hooks") {
        "wasm"
    } else {
        "core"
    };
    let mut client = McpSubprocess::spawn(&app_manifest, sandbox);
    let init = client.request(1, "initialize", &json!({"protocolVersion": "2025-11-25"}));
    let initial_digest = init["result"]["_meta"]["spec_digest"]
        .as_str()
        .expect("initial spec_digest")
        .to_owned();
    assert_eq!(initial_digest.len(), 64);

    let list = client.request(2, "tools/list", &json!({}));
    let tools = list["result"]["tools"].as_array().expect("tools array");
    assert_eq!(tools.len(), 12, "expected 11 core + 1 custom tool: {tools:?}");
    let audit_tool = tools
        .iter()
        .find(|t| t["name"] == "tool__ToyAudit__audit")
        .expect("tool__ToyAudit__audit in tools/list");
    let desc = audit_tool["description"].as_str().expect("description");
    assert!(
        desc.contains("SecurityAudit") && desc.contains("contract_digest:"),
        "description must include effect name and contract_digest: {desc}"
    );
    assert_eq!(
        audit_tool["inputSchema"]["properties"]["files"]["type"],
        json!("array"),
        "expected JSON Schema array for `files` param: {audit_tool}"
    );
    assert_eq!(
        audit_tool["inputSchema"]["required"],
        json!(["files"]),
        "expected `files` in required: {audit_tool}"
    );

    // Call dynamic tool with matching `expected_spec_digest`.
    let call_resp = client.request(
        3,
        "tools/call",
        &json!({
            "name": "tool__ToyAudit__audit",
            "arguments": {
                "files": [
                    ["ok.kayo", "pub fn clean() -> U64 { 1 }"],
                    ["bad.kayo", "let x = \"UNSAFE_BACKDOOR\";"]
                ],
                "expected_spec_digest": initial_digest,
            }
        }),
    );
    assert!(call_resp.get("error").is_none(), "unexpected error: {call_resp}");
    assert_eq!(call_resp["result"]["isError"], json!(false), "{call_resp}");
    let payload = &call_resp["result"]["structuredContent"];
    assert_eq!(payload["handler"], json!("ToyAudit"));
    assert_eq!(payload["rule"], json!("audit"));
    assert_eq!(payload["backend"], json!(sandbox));
    assert_eq!(
        payload["result"],
        json!(["FAIL:bad.kayo:forbidden UNSAFE_BACKDOOR"])
    );

    // Digest mismatch on dynamic tool call -> -32001!
    let mismatch = client.request(
        4,
        "tools/call",
        &json!({
            "name": "tool__ToyAudit__audit",
            "arguments": {
                "files": [],
                "expected_spec_digest": "0000000000000000000000000000000000000000000000000000000000000000",
            }
        }),
    );
    assert_eq!(mismatch["error"]["code"], json!(-32001), "{mismatch}");

    // Edit `tools/audit.kayo` on disk -> triggers -32001 drift until `allow_reload: true`!
    let audit_file = ws_copy.join("app/tools/audit.kayo");
    let orig_src = fs::read_to_string(&audit_file).expect("read audit.kayo");
    fs::write(
        &audit_file,
        orig_src.replace("forbidden UNSAFE_BACKDOOR", "blocked UNSAFE_BACKDOOR_V2"),
    )
    .expect("rewrite audit.kayo");

    let drifted = client.request(
        5,
        "tools/call",
        &json!({
            "name": "tool__ToyAudit__audit",
            "arguments": {
                "files": [["bad.kayo", "let x = \"UNSAFE_BACKDOOR\";"]],
            }
        }),
    );
    assert_eq!(
        drifted["error"]["code"],
        json!(-32001),
        "editing tools/audit.kayo must trigger -32001 drift: {drifted}"
    );

    // Reload with `allow_reload: true` picks up updated behavior and new spec_digest!
    let reloaded = client.request(
        6,
        "tools/call",
        &json!({
            "name": "tool__ToyAudit__audit",
            "arguments": {
                "files": [["bad.kayo", "let x = \"UNSAFE_BACKDOOR\";"]],
                "allow_reload": true,
            }
        }),
    );
    assert!(reloaded.get("error").is_none(), "{reloaded}");
    assert_eq!(reloaded["result"]["isError"], json!(false), "{reloaded}");
    assert_eq!(
        reloaded["result"]["structuredContent"]["result"],
        json!(["FAIL:bad.kayo:blocked UNSAFE_BACKDOOR_V2"])
    );
    let new_digest = reloaded["result"]["_meta"]["spec_digest"]
        .as_str()
        .expect("reloaded spec_digest");
    assert_ne!(new_digest, initial_digest);

    client.close();
}
