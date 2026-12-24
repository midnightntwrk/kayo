#![forbid(unsafe_code)]
//! End-to-end MCP JSON-RPC 2.0 conformance tests for `kayo mcp --stdio`.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

use kayo_dsl::lang::prove::z3_available;
use kayo_process::{ProcessSpec, StderrMode, StreamingChild};
use serde_json::{Value, json};
use tempfile::tempdir;

fn ide_fixture_dir(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../kayo-lang-eval/tests/fixtures/ide")
        .join(name)
}

fn copy_dir_files(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).expect("mkdir dst");
    for entry in fs::read_dir(src).expect("read src dir") {
        let entry = entry.expect("dir entry");
        let path = entry.path();
        if path.is_file() {
            fs::copy(&path, dst.join(entry.file_name())).expect("copy file");
        }
    }
}

struct McpClient {
    child: StreamingChild,
    stdin: Option<std::process::ChildStdin>,
    stdout: BufReader<std::process::ChildStdout>,
}

impl McpClient {
    fn spawn_with_spec(spec_path: Option<&Path>) -> Self {
        let mut args = vec!["mcp".to_owned(), "--stdio".to_owned()];
        if let Some(path) = spec_path {
            args.push("--spec".to_owned());
            args.push(path.to_str().expect("utf8 spec path").to_owned());
        }
        let proc_spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args(args)
            .stderr_mode(StderrMode::default())
            .timeout(Duration::from_secs(60));
        let mut child = StreamingChild::spawn(&proc_spec).expect("spawn kayo mcp");
        let stdin = child.take_stdin().expect("child stdin");
        let stdout = BufReader::new(child.take_stdout().expect("child stdout"));
        Self {
            child,
            stdin: Some(stdin),
            stdout,
        }
    }

    fn send_line(&mut self, msg: &Value) {
        let stdin = self.stdin.as_mut().expect("stdin open");
        let line = serde_json::to_string(msg).expect("encode json");
        stdin.write_all(line.as_bytes()).expect("write json line");
        stdin.write_all(b"\n").expect("write newline");
        stdin.flush().expect("flush stdin");
    }

    fn send_content_length(&mut self, msg: &Value) {
        let stdin = self.stdin.as_mut().expect("stdin open");
        let body = serde_json::to_string(msg).expect("encode json");
        let frame = format!("Content-Length: {}\r\n\r\n{body}", body.len());
        stdin.write_all(frame.as_bytes()).expect("write frame");
        stdin.flush().expect("flush stdin");
    }

    fn recv(&mut self) -> Value {
        let mut line = String::new();
        let n = self.stdout.read_line(&mut line).expect("read stdout line");
        assert!(
            n > 0,
            "unexpected EOF from kayo mcp; stderr={}",
            self.child.stderr_tail()
        );
        serde_json::from_str(line.trim()).expect("valid JSON-RPC response")
    }

    fn request(&mut self, id: u64, method: &str, params: &Value) -> Value {
        self.send_line(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        }));
        let resp = self.recv();
        assert_eq!(resp["jsonrpc"], "2.0");
        assert_eq!(resp["id"], id);
        resp
    }

    fn call_tool(&mut self, id: u64, name: &str, arguments: &Value) -> Value {
        self.request(
            id,
            "tools/call",
            &json!({
                "name": name,
                "arguments": arguments,
            }),
        )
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

fn parse_tool_payload(resp: &Value) -> Value {
    assert!(resp.get("error").is_none(), "unexpected RPC error: {resp}");
    assert_eq!(resp["result"]["isError"], json!(false), "{resp}");
    let text = resp["result"]["content"][0]["text"]
        .as_str()
        .expect("content[0].text string");
    let from_text: Value = serde_json::from_str(text).expect("valid JSON in content[0].text");
    assert_eq!(resp["result"]["structuredContent"], from_text);
    from_text
}

fn initialize_pinned(client: &mut McpClient, id: u64) -> String {
    let init = client.request(
        id,
        "initialize",
        &json!({
            "protocolVersion": "2024-11-05",
            "capabilities": {},
            "clientInfo": {"name": "conformance", "version": "0.1"}
        }),
    );
    let digest = init["result"]["serverInfo"]["world1_digest"]
        .as_str()
        .expect("serverInfo.world1_digest")
        .to_owned();
    assert_eq!(digest.len(), 64, "expected BLAKE3 hex digest: {init}");
    assert_eq!(
        init["result"]["_meta"]["world1_digest"].as_str(),
        Some(digest.as_str())
    );
    client.send_line(&json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));
    digest
}

#[test]
fn mcp_initialize_and_tools_list_expose_exact_six_tools() {
    let toy_lang_manifest = ide_fixture_dir("toy_lang").join("kayo.toml");
    let mut client = McpClient::spawn_with_spec(Some(&toy_lang_manifest));
    let pinned_digest = initialize_pinned(&mut client, 1);

    client.send_content_length(&json!({"jsonrpc": "2.0", "id": 2, "method": "ping"}));
    let ping = client.recv();
    assert_eq!(ping["id"], 2);
    assert_eq!(ping["result"], json!({}));

    let list = client.request(3, "tools/list", &json!({}));
    let tools = list["result"]["tools"].as_array().expect("tools array");
    let tool_names: Vec<&str> = tools
        .iter()
        .map(|t| t["name"].as_str().expect("tool name"))
        .collect();
    assert_eq!(
        tool_names,
        vec![
            "kayo_capabilities",
            "kayo_inspect",
            "kayo_symbol",
            "kayo_query",
            "kayo_try_law",
            "kayo_diff_spec",
        ]
    );
    for tool in tools {
        assert_eq!(tool["inputSchema"]["type"], "object", "{tool}");
        assert!(
            tool["description"].as_str().is_some_and(|d| !d.is_empty()),
            "{tool}"
        );
    }

    let caps = parse_tool_payload(&client.call_tool(
        4,
        "kayo_capabilities",
        &json!({"expected_spec_digest": pinned_digest}),
    ));
    assert_eq!(caps["spec_name"], "toy-lang");
    assert_eq!(caps["world1_digest"], pinned_digest);
    assert_eq!(caps["has_grammar"], true);
    assert_eq!(caps["grammar_name"], "ToyLang");

    client.close();
}

#[test]
fn mcp_executes_toy_lang_inspect_symbol_query_and_diff_spec() {
    let tmp = tempdir().expect("tempdir");
    let toy_lang_manifest = ide_fixture_dir("toy_lang").join("kayo.toml");
    let sample = tmp.path().join("sample.toy");
    fs::write(&sample, "let x = 1;\nlet x = 2;\neval x + y;\n").expect("write sample.toy");

    let mut client = McpClient::spawn_with_spec(Some(&toy_lang_manifest));
    let _digest = initialize_pinned(&mut client, 1);

    let inspected = parse_tool_payload(&client.call_tool(
        2,
        "kayo_inspect",
        &json!({
            "file": sample.to_str().expect("utf8 path"),
            "diagnostics": true,
            "symbols": true,
            "at": "3:6",
        }),
    ));
    assert!(
        inspected["diagnostics"]
            .as_array()
            .is_some_and(|d| d.len() >= 2),
        "{inspected}"
    );
    assert!(
        inspected["symbols"].as_array().is_some_and(|s| s.len() >= 2),
        "{inspected}"
    );
    assert!(inspected["definition"].is_object(), "{inspected}");
    assert!(inspected["hover"]["markdown"].is_string(), "{inspected}");

    let sym = parse_tool_payload(&client.call_tool(
        3,
        "kayo_symbol",
        &json!({
            "file": sample.to_str().expect("utf8 path"),
            "symbol": "x",
        }),
    ));
    assert_eq!(sym["symbol_lookup"]["query"], "x");
    assert_eq!(
        sym["symbol_lookup"]["matches"].as_array().map(Vec::len),
        Some(2)
    );
    assert!(
        sym["symbol_lookup"]["references"]
            .as_array()
            .is_some_and(|r| r.len() >= 2),
        "{sym}"
    );
    assert!(
        sym["symbol_lookup"]["hover"]["markdown"]
            .as_str()
            .is_some_and(|m| m.contains("let x")),
        "{sym}"
    );

    let queried = parse_tool_payload(&client.call_tool(
        4,
        "kayo_query",
        &json!({
            "file": sample.to_str().expect("utf8 path"),
            "query": "check",
        }),
    ));
    assert_eq!(
        queried["query_result"],
        json!(["duplicate binding: x", "undefined variable: y"])
    );

    let old_spec_dir = tmp.path().join("old_toy_lang");
    copy_dir_files(&ide_fixture_dir("toy_lang"), &old_spec_dir);
    let old_main = fs::read_to_string(old_spec_dir.join("main.kayo")).expect("read main");
    fs::write(
        old_spec_dir.join("main.kayo"),
        old_main.replace("duplicate binding `", "redefined binding `"),
    )
    .expect("write mutated old_spec");
    let corpus = tmp.path().join("corpus");
    fs::create_dir_all(&corpus).expect("mkdir corpus");
    fs::write(corpus.join("dup.toy"), "let a = 1;\nlet a = 2;\n").expect("write corpus file");

    let diff = parse_tool_payload(&client.call_tool(
        5,
        "kayo_diff_spec",
        &json!({
            "old_spec": old_spec_dir.join("kayo.toml").to_str().expect("utf8 path"),
            "corpus": corpus.to_str().expect("utf8 path"),
        }),
    ));
    assert_eq!(diff["summary"]["files_total"], 1);
    assert_eq!(diff["summary"]["files_changed"], 1);
    assert_eq!(diff["files"][0]["path"], "dup.toy");
    assert_eq!(diff["files"][0]["changed"], true);

    client.close();
}

#[test]
fn mcp_executes_toy_isa_try_law_and_bounded_prove() {
    let tmp = tempdir().expect("tempdir");
    let toy_isa_manifest = ide_fixture_dir("toy_isa").join("kayo.toml");
    let ok_isa = tmp.path().join("ok.isa");
    fs::write(&ok_isa, "ISA:0102").expect("write ok.isa");

    let mut client = McpClient::spawn_with_spec(Some(&toy_isa_manifest));
    let _digest = initialize_pinned(&mut client, 1);

    let caps = parse_tool_payload(&client.call_tool(2, "kayo_capabilities", &json!({})));
    assert_eq!(caps["spec_name"], "toy-isa");
    assert_eq!(caps["has_grammar"], false);
    assert_eq!(caps["law_count"], 2);

    let queried = parse_tool_payload(&client.call_tool(
        3,
        "kayo_query",
        &json!({"query": "isa_diag([[\"file:///bad.isa\", \"NOP\"]])"}),
    ));
    assert_eq!(queried["query_result"].as_array().map(Vec::len), Some(1));

    if z3_available() {
        let proved = parse_tool_payload(&client.call_tool(
            4,
            "kayo_inspect",
            &json!({
                "file": ok_isa.to_str().expect("utf8 path"),
                "prove": true,
                "rlimit": 250_000,
            }),
        ));
        let laws = proved["laws"].as_array().expect("laws array");
        assert_eq!(laws.len(), 2, "{proved}");
        assert!(laws.iter().all(|l| l["status"] == "proved"), "{proved}");

        let try_ok = parse_tool_payload(&client.call_tool(
            5,
            "kayo_try_law",
            &json!({
                "law_expr": "forall [s1, s2] in ToyCpu::steps. s2.tapes.acc >= s1.tapes.acc",
                "rlimit": 250_000,
            }),
        ));
        assert_eq!(try_ok["try_law"]["status"], "proved", "{try_ok}");

        let try_refuted = parse_tool_payload(&client.call_tool(
            6,
            "kayo_try_law",
            &json!({
                "law_expr": "forall [s1, s2] in ToyCpu::steps. s2.tapes.pc == s1.tapes.pc",
                "rlimit": 250_000,
            }),
        ));
        assert_eq!(try_refuted["try_law"]["status"], "refuted", "{try_refuted}");
        assert!(
            try_refuted["try_law"]["counterexample"]
                .as_str()
                .is_some_and(|c| !c.trim().is_empty()),
            "{try_refuted}"
        );
    }

    client.close();
}

#[test]
fn mcp_rejects_digest_mismatch_and_on_disk_spec_drift_with_32001_until_allow_reload() {
    let tmp = tempdir().expect("tempdir");
    let spec_dir = tmp.path().join("toy_lang_copy");
    copy_dir_files(&ide_fixture_dir("toy_lang"), &spec_dir);
    let manifest = spec_dir.join("kayo.toml");

    let mut client = McpClient::spawn_with_spec(Some(&manifest));
    let initial_digest = initialize_pinned(&mut client, 1);

    let mismatch = client.call_tool(
        2,
        "kayo_capabilities",
        &json!({"expected_spec_digest": "0000000000000000000000000000000000000000000000000000000000000000"}),
    );
    assert_eq!(mismatch["error"]["code"], -32001, "{mismatch}");
    assert!(
        mismatch["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("spec digest mismatch or drift detected")),
        "{mismatch}"
    );

    let matched = parse_tool_payload(&client.call_tool(
        3,
        "kayo_capabilities",
        &json!({"expected_spec_digest": initial_digest}),
    ));
    assert_eq!(matched["world1_digest"], initial_digest);

    let main_path = spec_dir.join("main.kayo");
    let mut main_src = fs::read_to_string(&main_path).expect("read main.kayo");
    main_src.push_str("\npub fn mcp_drift_sentinel(n: Int) -> Int {\n    n + 1\n}\n");
    fs::write(&main_path, main_src).expect("write drifted main.kayo");

    let drifted = client.call_tool(4, "kayo_capabilities", &json!({}));
    assert_eq!(drifted["error"]["code"], -32001, "{drifted}");
    assert!(
        drifted["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("spec digest mismatch or drift detected")),
        "{drifted}"
    );

    let reloaded = parse_tool_payload(&client.call_tool(
        5,
        "kayo_capabilities",
        &json!({"allow_reload": true}),
    ));
    let new_digest = reloaded["world1_digest"]
        .as_str()
        .expect("reloaded world1_digest")
        .to_owned();
    assert_ne!(new_digest, initial_digest, "world1_digest must change after edit");

    let after_repin = parse_tool_payload(&client.call_tool(
        6,
        "kayo_capabilities",
        &json!({"expected_spec_digest": new_digest}),
    ));
    assert_eq!(after_repin["world1_digest"], new_digest);

    client.close();
}

#[test]
fn mcp_supports_standalone_kayo_blast_radius_without_spec() {
    let tmp = tempdir().expect("tempdir");
    let file = tmp.path().join("standalone.kayo");
    fs::write(
        &file,
        "pub fn double(x: Int) -> Int {\n    x + x\n}\n\npub fn quad(y: Int) -> Int {\n    double(double(y))\n}\n",
    )
    .expect("write standalone.kayo");

    let mut client = McpClient::spawn_with_spec(None);
    let init = client.request(1, "initialize", &json!({}));
    assert!(init["result"]["serverInfo"].get("world1_digest").is_none());

    let inspected = parse_tool_payload(&client.call_tool(
        2,
        "kayo_inspect",
        &json!({
            "file": file.to_str().expect("utf8 path"),
            "blast_radius": "double",
        }),
    ));
    assert!(
        inspected["blast_radius"]["reverse_cone"]
            .to_string()
            .contains("quad"),
        "{inspected}"
    );

    let unexpected_pin = client.call_tool(
        3,
        "kayo_capabilities",
        &json!({"expected_spec_digest": "deadbeef"}),
    );
    assert_eq!(unexpected_pin["error"]["code"], -32001, "{unexpected_pin}");

    client.close();
}
