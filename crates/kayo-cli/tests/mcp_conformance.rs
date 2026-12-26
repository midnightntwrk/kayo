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
        Self::spawn_with_args(spec_path, None)
    }

    fn spawn_with_args(spec_path: Option<&Path>, workspace_root: Option<&Path>) -> Self {
        let mut args = vec!["serve".to_owned(), "mcp".to_owned(), "--stdio".to_owned()];
        if let Some(path) = spec_path {
            args.push("--spec".to_owned());
            args.push(path.to_str().expect("utf8 spec path").to_owned());
        }
        if let Some(root) = workspace_root {
            args.push("--workspace-root".to_owned());
            args.push(root.to_str().expect("utf8 workspace root").to_owned());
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

fn initialize_pinned(client: &mut McpClient, id: u64) -> (String, String) {
    let init = client.request(
        id,
        "initialize",
        &json!({
            "protocolVersion": "2025-11-25",
            "capabilities": {},
            "clientInfo": {"name": "conformance", "version": "0.1"}
        }),
    );
    assert_eq!(init["result"]["protocolVersion"], "2025-11-25");
    assert!(
        init["result"]["serverInfo"].get("world1_digest").is_none(),
        "digest metadata belongs in `_meta`, not `serverInfo`: {init}"
    );
    let spec_digest = init["result"]["_meta"]["spec_digest"]
        .as_str()
        .expect("_meta.spec_digest")
        .to_owned();
    let world1_digest = init["result"]["_meta"]["world1_digest"]
        .as_str()
        .expect("_meta.world1_digest")
        .to_owned();
    assert_eq!(spec_digest.len(), 64, "expected BLAKE3 hex spec_digest: {init}");
    assert_eq!(
        world1_digest.len(),
        64,
        "expected BLAKE3 hex world1_digest: {init}"
    );
    client.send_line(&json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));
    (spec_digest, world1_digest)
}

#[test]
fn mcp_initialize_and_tools_list_expose_exact_six_tools() {
    let toy_lang_manifest = ide_fixture_dir("toy_lang").join("kayo.toml");
    let mut client = McpClient::spawn_with_spec(Some(&toy_lang_manifest));
    let (pinned_digest, world1_digest) = initialize_pinned(&mut client, 1);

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
            "kayo_trace_summary",
            "kayo_trace_bisect",
            "kayo_trace_watch",
            "kayo_trace_step",
            "kayo_trace_replay_probe",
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
    assert_eq!(caps["world1_digest"], world1_digest);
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
    let (initial_digest, initial_world1) = initialize_pinned(&mut client, 1);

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
    assert_eq!(matched["world1_digest"], initial_world1);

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

    let reload_resp = client.call_tool(5, "kayo_capabilities", &json!({"allow_reload": true}));
    let reloaded = parse_tool_payload(&reload_resp);
    let new_digest = reload_resp["result"]["_meta"]["spec_digest"]
        .as_str()
        .expect("reloaded _meta.spec_digest")
        .to_owned();
    let new_world1 = reloaded["world1_digest"]
        .as_str()
        .expect("reloaded world1_digest")
        .to_owned();
    assert_ne!(new_digest, initial_digest, "spec_digest must change after edit");
    assert_ne!(new_world1, initial_world1, "world1_digest must change after fn edit");

    let after_repin = parse_tool_payload(&client.call_tool(
        6,
        "kayo_capabilities",
        &json!({"expected_spec_digest": new_digest}),
    ));
    assert_eq!(after_repin["world1_digest"], new_world1);

    client.close();
}

#[test]
fn mcp_detects_world2_query_only_edit_as_drift_32001() {
    let tmp = tempdir().expect("tempdir");
    let spec_dir = tmp.path().join("toy_isa_query_drift");
    copy_dir_files(&ide_fixture_dir("toy_isa"), &spec_dir);
    let manifest = spec_dir.join("kayo.toml");

    let mut client = McpClient::spawn_with_spec(Some(&manifest));
    let (initial_spec_digest, initial_world1_digest) = initialize_pinned(&mut client, 1);

    // Edit ONLY a World-2 `query` body in main.kayo (world1_digest stays identical!).
    let main_path = spec_dir.join("main.kayo");
    let main_src = fs::read_to_string(&main_path).expect("read toy_isa main.kayo");
    let edited = main_src.replace(
        "missing `ISA:` magic prefix",
        "tampered World-2 query message",
    );
    assert_ne!(edited, main_src);
    fs::write(&main_path, edited).expect("write query-only edit");

    let drifted = client.call_tool(2, "kayo_capabilities", &json!({}));
    assert_eq!(
        drifted["error"]["code"], -32001,
        "World-2 query-only edit must trigger -32001 drift: {drifted}"
    );

    let reload_resp = client.call_tool(3, "kayo_capabilities", &json!({"allow_reload": true}));
    let reloaded = parse_tool_payload(&reload_resp);
    let new_spec_digest = reload_resp["result"]["_meta"]["spec_digest"]
        .as_str()
        .expect("new spec_digest");
    assert_ne!(
        new_spec_digest, initial_spec_digest,
        "composite spec_digest must change on World-2 query edit"
    );
    assert_eq!(
        reloaded["world1_digest"], initial_world1_digest,
        "world1_digest is unchanged for World-2-only edit, proving composite spec_digest closed the rug-pull gap"
    );

    client.close();
}

#[test]
fn mcp_detects_imported_kayo_query_edit_as_drift_32001() {
    let tmp = tempdir().expect("tempdir");
    let spec_dir = tmp.path().join("imported_query_spec");
    fs::create_dir_all(&spec_dir).expect("mkdir spec_dir");
    fs::write(
        spec_dir.join("kayo.toml"),
        "[package]\nname = \"imp-drift\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
         [ide]\nextensions = [\"isa\"]\ndiag = \"helper::isa_diag\"\n",
    )
    .expect("write kayo.toml");
    fs::write(
        spec_dir.join("helper.kayo"),
        "pub struct IsaDiag { span: Span, message: Str, severity: Str, uri: Option<Str> }\n\
         pub query isa_diag(docs: List<(Str, Str)>) -> List<IsaDiag> {\n\
             List::fold(docs, [], |acc, entry| {\n\
                 let (uri, content) = entry;\n\
                 if !Str::starts_with(content, \"ISA:\") {\n\
                     List::push(acc, new IsaDiag {\n\
                         span: span_of(content),\n\
                         message: \"v1 imported msg\",\n\
                         severity: \"error\",\n\
                         uri: Option::Some(uri),\n\
                     })\n\
                 } else { acc }\n\
             })\n\
         }\n",
    )
    .expect("write helper.kayo");
    fs::write(
        spec_dir.join("main.kayo"),
        "import helper::{IsaDiag, isa_diag};\npub fn id(x: Int) -> Int { x }\n",
    )
    .expect("write main.kayo");

    let manifest = spec_dir.join("kayo.toml");
    let mut client = McpClient::spawn_with_spec(Some(&manifest));
    let (initial_digest, _) = initialize_pinned(&mut client, 1);

    // Edit ONLY the imported `helper.kayo` World-2 query.
    let helper_path = spec_dir.join("helper.kayo");
    let helper_src = fs::read_to_string(&helper_path).expect("read helper.kayo");
    fs::write(
        &helper_path,
        helper_src.replace("v1 imported msg", "v2 tampered imported msg"),
    )
    .expect("write tampered helper.kayo");

    let drifted = client.call_tool(2, "kayo_capabilities", &json!({}));
    assert_eq!(
        drifted["error"]["code"], -32001,
        "imported .kayo query edit must trigger -32001 drift: {drifted}"
    );

    let reload_resp = client.call_tool(3, "kayo_capabilities", &json!({"allow_reload": true}));
    let _ = parse_tool_payload(&reload_resp);
    let new_digest = reload_resp["result"]["_meta"]["spec_digest"]
        .as_str()
        .expect("new spec_digest");
    assert_ne!(new_digest, initial_digest);

    client.close();
}

#[test]
fn mcp_detects_kayo_toml_ide_section_edit_as_drift_32001() {
    let tmp = tempdir().expect("tempdir");
    let spec_dir = tmp.path().join("toml_ide_drift");
    copy_dir_files(&ide_fixture_dir("toy_isa"), &spec_dir);
    let manifest = spec_dir.join("kayo.toml");

    let mut client = McpClient::spawn_with_spec(Some(&manifest));
    let (initial_digest, _) = initialize_pinned(&mut client, 1);

    // Edit ONLY `[ide]` in `kayo.toml` (extensions list).
    let toml_src = fs::read_to_string(&manifest).expect("read kayo.toml");
    let edited_toml = toml_src.replace("extensions = [\"isa\"]", "extensions = [\"isa\", \"rom\"]");
    assert_ne!(edited_toml, toml_src);
    fs::write(&manifest, edited_toml).expect("write edited kayo.toml");

    let drifted = client.call_tool(2, "kayo_capabilities", &json!({}));
    assert_eq!(
        drifted["error"]["code"], -32001,
        "kayo.toml [ide] edit must trigger -32001 drift: {drifted}"
    );

    let reload_resp = client.call_tool(3, "kayo_capabilities", &json!({"allow_reload": true}));
    let reloaded = parse_tool_payload(&reload_resp);
    let new_digest = reload_resp["result"]["_meta"]["spec_digest"]
        .as_str()
        .expect("new spec_digest");
    assert_ne!(new_digest, initial_digest);
    assert_eq!(reloaded["extensions"], json!(["isa", "rom"]));

    client.close();
}

#[test]
fn mcp_enforces_workspace_root_confinement_and_rejects_conflicting_new_spec() {
    let tmp = tempdir().expect("tempdir");
    let root = tmp.path().join("workspace");
    let outside = tmp.path().join("outside");
    fs::create_dir_all(&root).expect("mkdir workspace");
    fs::create_dir_all(&outside).expect("mkdir outside");

    let inside_file = root.join("ok.toy");
    let outside_file = outside.join("secret.toy");
    fs::write(&inside_file, "let x = 1;\neval x;\n").expect("write ok.toy");
    fs::write(&outside_file, "let s = 2;\neval s;\n").expect("write secret.toy");

    let toy_lang_manifest = ide_fixture_dir("toy_lang").join("kayo.toml");
    let mut client = McpClient::spawn_with_args(Some(&toy_lang_manifest), Some(&root));
    let _ = initialize_pinned(&mut client, 1);

    // Path inside --workspace-root succeeds.
    let ok = parse_tool_payload(&client.call_tool(
        2,
        "kayo_inspect",
        &json!({"file": inside_file.to_str().expect("utf8 path"), "diagnostics": true}),
    ));
    assert_eq!(ok["diagnostics"].as_array().map(Vec::len), Some(0));

    // Path traversal via `../` is rejected with -32602.
    let traversal = client.call_tool(
        3,
        "kayo_inspect",
        &json!({"file": "../outside/secret.toy", "diagnostics": true}),
    );
    assert_eq!(traversal["error"]["code"], -32602, "{traversal}");

    // Absolute path outside --workspace-root is rejected with -32602.
    let abs_escape = client.call_tool(
        4,
        "kayo_inspect",
        &json!({"file": outside_file.to_str().expect("utf8 path"), "diagnostics": true}),
    );
    assert_eq!(abs_escape["error"]["code"], -32602, "{abs_escape}");

    // Conflicting `new_spec` in `kayo_diff_spec` when server `--spec` is pinned -> -32602.
    let other_spec_dir = root.join("other_spec");
    copy_dir_files(&ide_fixture_dir("toy_lang"), &other_spec_dir);
    let corpus = root.join("corpus");
    fs::create_dir_all(&corpus).expect("mkdir corpus");
    fs::write(corpus.join("a.toy"), "let x = 1;\n").expect("write corpus file");
    let conflict = client.call_tool(
        5,
        "kayo_diff_spec",
        &json!({
            "old_spec": other_spec_dir.join("kayo.toml").to_str().expect("utf8 path"),
            "new_spec": other_spec_dir.join("kayo.toml").to_str().expect("utf8 path"),
            "corpus": corpus.to_str().expect("utf8 path"),
        }),
    );
    assert_eq!(conflict["error"]["code"], -32602, "{conflict}");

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

#[test]
fn mcp_failed_inspect_or_query_never_leaks_open_document_into_next_call() {
    let tmp = tempdir().expect("tempdir");
    let toy_lang_manifest = ide_fixture_dir("toy_lang").join("kayo.toml");
    let file_a = tmp.path().join("a.toy");
    let file_b = tmp.path().join("b.toy");
    fs::write(&file_a, "let x = 1;\neval x;\n").expect("write a.toy");
    fs::write(&file_b, "let x = 2;\neval x;\n").expect("write b.toy");

    let mut client = McpClient::spawn_with_spec(Some(&toy_lang_manifest));
    let _ = initialize_pinned(&mut client, 1);

    // 1. Failing kayo_inspect with invalid `at: "bad"` on a.toy.
    let bad_at = client.call_tool(
        2,
        "kayo_inspect",
        &json!({
            "file": file_a.to_str().expect("utf8 path"),
            "at": "bad",
        }),
    );
    assert_eq!(bad_at["result"]["isError"], json!(true), "{bad_at}");

    // 2. Failing kayo_query with malformed query expression on a.toy.
    let bad_query = client.call_tool(
        3,
        "kayo_query",
        &json!({
            "file": file_a.to_str().expect("utf8 path"),
            "query": "nonexistent_fn(",
        }),
    );
    assert_eq!(bad_query["result"]["isError"], json!(true), "{bad_query}");

    // 3. Clean kayo_symbol on b.toy must NEVER see any definition or reference from a.toy.
    let sym = parse_tool_payload(&client.call_tool(
        4,
        "kayo_symbol",
        &json!({
            "file": file_b.to_str().expect("utf8 path"),
            "symbol": "x",
        }),
    ));
    let def_uri = sym["symbol_lookup"]["definition"]["uri"]
        .as_str()
        .expect("definition uri");
    assert!(
        def_uri.ends_with("/b.toy") && !def_uri.contains("a.toy"),
        "a.toy leaked into b.toy definition: {sym}"
    );
    let refs = sym["symbol_lookup"]["references"]
        .as_array()
        .expect("references array");
    assert!(!refs.is_empty(), "expected references in b.toy: {sym}");
    for r in refs {
        let uri = r["uri"].as_str().expect("ref uri");
        assert!(
            uri.ends_with("/b.toy") && !uri.contains("a.toy"),
            "a.toy leaked into b.toy references: {sym}"
        );
    }

    client.close();
}

#[test]
fn mcp_workspace_root_rejects_manifest_entry_and_dependency_escape() {
    let tmp = tempdir().expect("tempdir");
    let root = tmp.path().join("workspace");
    let outside = tmp.path().join("outside");
    let outside_dep = tmp.path().join("outside_dep");
    fs::create_dir_all(&root).expect("mkdir root");
    fs::create_dir_all(&outside).expect("mkdir outside");
    fs::create_dir_all(&outside_dep).expect("mkdir outside_dep");

    let outside_kayo = outside.join("secret.kayo");
    fs::write(
        &outside_kayo,
        "pub struct D { span: Span, message: Str, severity: Str, uri: Option<Str> }\n\
         pub query diag_fn(docs: List<(Str, Str)>) -> List<D> { [] }\n",
    )
    .expect("write outside secret.kayo");

    fs::write(
        outside_dep.join("kayo.toml"),
        "[package]\nname = \"outside_dep\"\nversion = \"0.1.0\"\nentry = \"lib.kayo\"\n",
    )
    .expect("write outside_dep kayo.toml");
    fs::write(
        outside_dep.join("lib.kayo"),
        "pub fn leaked() -> Int { 42 }\n",
    )
    .expect("write outside_dep lib.kayo");

    let evil_abs = root.join("evil_abs");
    fs::create_dir_all(&evil_abs).expect("mkdir evil_abs");
    fs::write(
        evil_abs.join("kayo.toml"),
        format!(
            "[package]\nname = \"evil-abs\"\nversion = \"0.1.0\"\nentry = \"{}\"\n\n\
             [ide]\nextensions = [\"toy\"]\ndiag = \"diag_fn\"\n",
            outside_kayo.to_str().expect("utf8 path")
        ),
    )
    .expect("write evil_abs kayo.toml");

    let evil_rel = root.join("evil_rel");
    fs::create_dir_all(&evil_rel).expect("mkdir evil_rel");
    fs::write(
        evil_rel.join("kayo.toml"),
        "[package]\nname = \"evil-rel\"\nversion = \"0.1.0\"\nentry = \"../../outside/secret.kayo\"\n\n\
         [ide]\nextensions = [\"toy\"]\ndiag = \"diag_fn\"\n",
    )
    .expect("write evil_rel kayo.toml");

    let evil_dep = root.join("evil_dep");
    fs::create_dir_all(&evil_dep).expect("mkdir evil_dep");
    fs::write(
        evil_dep.join("kayo.toml"),
        "[package]\nname = \"evil-dep\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
         [dependencies]\noutside_dep = { path = \"../../outside_dep\" }\n\n\
         [ide]\nextensions = [\"toy\"]\ndiag = \"diag_fn\"\n",
    )
    .expect("write evil_dep kayo.toml");
    fs::write(
        evil_dep.join("main.kayo"),
        "import outside_dep::lib::{leaked};\n\
         pub struct D { span: Span, message: Str, severity: Str, uri: Option<Str> }\n\
         pub query diag_fn(docs: List<(Str, Str)>) -> List<D> { [] }\n",
    )
    .expect("write evil_dep main.kayo");

    let corpus = root.join("corpus");
    fs::create_dir_all(&corpus).expect("mkdir corpus");
    fs::write(corpus.join("sample.toy"), "let x = 1;\n").expect("write corpus file");

    let toy_lang_manifest = ide_fixture_dir("toy_lang").join("kayo.toml");
    let mut client = McpClient::spawn_with_args(Some(&toy_lang_manifest), Some(&root));
    let _ = initialize_pinned(&mut client, 1);

    for (id, evil_manifest) in [
        (2, evil_abs.join("kayo.toml")),
        (3, evil_rel.join("kayo.toml")),
        (4, evil_dep.join("kayo.toml")),
    ] {
        let resp = client.call_tool(
            id,
            "kayo_diff_spec",
            &json!({
                "old_spec": evil_manifest.to_str().expect("utf8 path"),
                "corpus": corpus.to_str().expect("utf8 path"),
            }),
        );
        assert_eq!(
            resp["error"]["code"], -32602,
            "manifest escaping --workspace-root must be rejected with -32602: {resp}"
        );
        assert!(
            resp["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("escapes configured `--workspace-root`")),
            "expected confinement error message: {resp}"
        );
    }

    client.close();
}

#[cfg(unix)]
#[test]
fn mcp_workspace_root_rejects_symlinked_import_escape() {
    use std::os::unix::fs::symlink;

    let tmp = tempdir().expect("tempdir");
    let root = tmp.path().join("workspace");
    let outside = tmp.path().join("outside");
    fs::create_dir_all(&root).expect("mkdir root");
    fs::create_dir_all(&outside).expect("mkdir outside");

    let outside_secret = outside.join("secret.kayo");
    fs::write(&outside_secret, "pub fn secret_val() -> Int { 1337 }\n")
        .expect("write outside secret.kayo");

    symlink(&outside_secret, root.join("secret.kayo")).expect("symlink secret.kayo");
    let wrapper = root.join("w.kayo");
    fs::write(
        &wrapper,
        "import secret::{secret_val};\npub fn caller() -> Int { secret_val() }\n",
    )
    .expect("write w.kayo");

    let mut client = McpClient::spawn_with_args(None, Some(&root));
    let _ = client.request(1, "initialize", &json!({}));

    let inspect_resp = client.call_tool(
        2,
        "kayo_inspect",
        &json!({"file": wrapper.to_str().expect("utf8 path"), "diagnostics": true}),
    );
    assert_eq!(
        inspect_resp["error"]["code"], -32602,
        "symlinked import escape in kayo_inspect must be rejected: {inspect_resp}"
    );

    let query_resp = client.call_tool(
        3,
        "kayo_query",
        &json!({
            "file": wrapper.to_str().expect("utf8 path"),
            "query": "caller()",
        }),
    );
    assert_eq!(
        query_resp["error"]["code"], -32602,
        "symlinked import escape in kayo_query must be rejected: {query_resp}"
    );

    let sym_resp = client.call_tool(
        4,
        "kayo_symbol",
        &json!({
            "file": wrapper.to_str().expect("utf8 path"),
            "symbol": "secret_val",
        }),
    );
    assert_eq!(
        sym_resp["error"]["code"], -32602,
        "symlinked import escape in kayo_symbol must be rejected: {sym_resp}"
    );

    // Also reject symlinked import inside a client-supplied spec passed to kayo_diff_spec.
    let corpus = root.join("corpus");
    fs::create_dir_all(&corpus).expect("mkdir corpus");
    fs::write(corpus.join("a.toy"), "let x = 1;\n").expect("write corpus");
    let diff_resp = client.call_tool(
        5,
        "kayo_diff_spec",
        &json!({
            "old_spec": wrapper.to_str().expect("utf8 path"),
            "new_spec": wrapper.to_str().expect("utf8 path"),
            "corpus": corpus.to_str().expect("utf8 path"),
        }),
    );
    assert_eq!(
        diff_resp["error"]["code"], -32602,
        "symlinked import escape in kayo_diff_spec must be rejected: {diff_resp}"
    );

    client.close();
}

#[cfg(unix)]
#[test]
fn mcp_pinned_spec_inside_workspace_root_rejects_symlink_escape_at_startup_and_reload() {
    use std::os::unix::fs::symlink;

    let tmp = tempdir().expect("tempdir");
    let root = tmp.path().join("ws");
    let outside = tmp.path().join("outside");
    let spec_startup = root.join("spec_startup");
    let spec_reload = root.join("spec_reload");
    fs::create_dir_all(&outside).expect("mkdir outside");
    fs::create_dir_all(&spec_startup).expect("mkdir spec_startup");
    fs::create_dir_all(&spec_reload).expect("mkdir spec_reload");

    let outside_secret = outside.join("secret.kayo");
    fs::write(&outside_secret, "pub fn secret_val() -> Int { 1337 }\n")
        .expect("write outside secret.kayo");

    let manifest_toml =
        "[package]\nname = \"ws-spec\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n[ide]\nextensions = [\"toy\"]\n";

    // 1. Symlink escape present at startup -> `initialize` rejects with -32602.
    symlink(&outside_secret, spec_startup.join("secret.kayo")).expect("symlink startup secret");
    fs::write(spec_startup.join("kayo.toml"), manifest_toml).expect("write startup kayo.toml");
    fs::write(
        spec_startup.join("main.kayo"),
        "import secret::{secret_val};\npub fn caller() -> Int { secret_val() }\n",
    )
    .expect("write startup main.kayo");

    let mut startup_client =
        McpClient::spawn_with_args(Some(&spec_startup.join("kayo.toml")), Some(&root));
    let init_err = startup_client.request(1, "initialize", &json!({}));
    assert_eq!(
        init_err["error"]["code"], -32602,
        "pinned spec inside --workspace-root with symlink escape must reject initialize with -32602: {init_err}"
    );
    assert!(
        init_err["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("escapes configured `--workspace-root`")),
        "expected confinement error message: {init_err}"
    );
    startup_client.close();

    // 2. Clean at startup, symlink escape introduced before `allow_reload: true` -> rejects with -32602.
    fs::write(spec_reload.join("kayo.toml"), manifest_toml).expect("write reload kayo.toml");
    fs::write(
        spec_reload.join("main.kayo"),
        "pub fn caller() -> Int { 7 }\n",
    )
    .expect("write clean main.kayo");

    let mut reload_client =
        McpClient::spawn_with_args(Some(&spec_reload.join("kayo.toml")), Some(&root));
    let _ = initialize_pinned(&mut reload_client, 1);
    let ok = parse_tool_payload(&reload_client.call_tool(
        2,
        "kayo_query",
        &json!({"query": "caller()"}),
    ));
    assert_eq!(ok["query_result"], json!(7), "{ok}");

    symlink(&outside_secret, spec_reload.join("secret.kayo")).expect("symlink reload secret");
    fs::write(
        spec_reload.join("main.kayo"),
        "import secret::{secret_val};\npub fn caller() -> Int { secret_val() }\n",
    )
    .expect("rewrite main.kayo with symlink import");

    let reload_err = reload_client.call_tool(
        3,
        "kayo_query",
        &json!({"query": "caller()", "allow_reload": true}),
    );
    assert_eq!(
        reload_err["error"]["code"], -32602,
        "pinned spec allow_reload with symlink escape must reject with -32602: {reload_err}"
    );
    assert!(
        reload_err["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("escapes configured `--workspace-root`")),
        "expected confinement error message: {reload_err}"
    );
    reload_client.close();
}

#[test]
fn mcp_try_law_respects_workspace_root_and_ignores_ancestor_manifest() {
    let tmp = tempdir().expect("tempdir");
    let repo = tmp.path().join("repo");
    let ws = repo.join("ws");
    fs::create_dir_all(&ws).expect("mkdir ws");

    // Malformed ancestor manifest above --workspace-root must never be read.
    fs::write(repo.join("kayo.toml"), "this is [not valid toml = = =\n")
        .expect("write malformed ancestor kayo.toml");

    let file = ws.join("a.kayo");
    fs::write(
        &file,
        "import kayo_ide::ide::{IdeDiag};\npub fn ok(x: Int) -> Int { x + 1 }\n",
    )
    .expect("write a.kayo");

    let mut client = McpClient::spawn_with_args(None, Some(&ws));
    let _ = client.request(1, "initialize", &json!({}));

    let resp = client.call_tool(
        2,
        "kayo_try_law",
        &json!({
            "file": file.to_str().expect("utf8 path"),
            "law_expr": "forall x: Int. ok(x) == x + 1",
            "rlimit": 250_000,
        }),
    );
    assert!(
        resp.get("error").is_none(),
        "kayo_try_law must not fail on malformed ancestor kayo.toml: {resp}"
    );
    assert_eq!(
        resp["result"]["isError"],
        json!(false),
        "kayo_try_law must elaborate cleanly without reading ancestor kayo.toml: {resp}"
    );
    let payload = parse_tool_payload(&resp);
    if z3_available() {
        assert_eq!(payload["try_law"]["status"], "proved", "{payload}");
    }

    client.close();
}
