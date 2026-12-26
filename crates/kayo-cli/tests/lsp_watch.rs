#![forbid(unsafe_code)]
//! Integration tests for `kayo lsp --watch-spec` hot-reload and standalone default `kayo lsp`.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::sync::mpsc;
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use kayo_process::{ProcessSpec, StderrMode, StreamingChild};
use serde_json::{Value, json};

fn frame(v: &Value) -> Vec<u8> {
    let b = serde_json::to_vec(v).expect("encode json");
    format!(
        "Content-Length: {}\r\n\r\n{}",
        b.len(),
        String::from_utf8(b).expect("utf8")
    )
    .into_bytes()
}

fn read_lsp_message<R: BufRead>(reader: &mut R) -> Option<Value> {
    let mut content_length: Option<usize> = None;
    let mut header = String::new();
    loop {
        header.clear();
        let n = reader.read_line(&mut header).ok()?;
        if n == 0 {
            return None;
        }
        let trimmed = header.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
            content_length = rest.trim().parse::<usize>().ok();
        }
    }
    let len = content_length?;
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf).ok()?;
    serde_json::from_slice(&buf).ok()
}

fn recv_until(
    rx: &mpsc::Receiver<Value>,
    seen: &mut Vec<Value>,
    timeout: Duration,
    mut pred: impl FnMut(&Value) -> bool,
) -> Option<Value> {
    if let Some(existing) = seen.iter().find(|m| pred(m)) {
        return Some(existing.clone());
    }
    let deadline = Instant::now() + timeout;
    while let Some(rem) = deadline.checked_duration_since(Instant::now()) {
        match rx.recv_timeout(rem) {
            Ok(msg) => {
                let matched = pred(&msg);
                seen.push(msg.clone());
                if matched {
                    return Some(msg);
                }
            }
            Err(mpsc::RecvTimeoutError::Timeout | mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    None
}

struct LspClient {
    child: StreamingChild,
    stdin: Option<std::process::ChildStdin>,
    rx: mpsc::Receiver<Value>,
    reader_handle: Option<JoinHandle<()>>,
}

impl LspClient {
    fn spawn(spec: &ProcessSpec) -> Self {
        let mut child = StreamingChild::spawn(spec).expect("spawn kayo lsp");
        let stdin = child.take_stdin().expect("child stdin");
        let stdout = child.take_stdout().expect("child stdout");
        let (tx, rx) = mpsc::channel();
        let reader_handle = std::thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            while let Some(msg) = read_lsp_message(&mut reader) {
                if tx.send(msg).is_err() {
                    break;
                }
            }
        });
        Self {
            child,
            stdin: Some(stdin),
            rx,
            reader_handle: Some(reader_handle),
        }
    }

    fn send(&mut self, msg: &Value) {
        let stdin = self.stdin.as_mut().expect("stdin open");
        stdin.write_all(&frame(msg)).expect("write lsp frame");
        stdin.flush().expect("flush lsp stdin");
    }

    fn wait_for(
        &self,
        seen: &mut Vec<Value>,
        timeout: Duration,
        pred: impl FnMut(&Value) -> bool,
    ) -> Option<Value> {
        recv_until(&self.rx, seen, timeout, pred)
    }

    fn shutdown_and_exit(mut self, req_id: u64) {
        self.send(&json!({"jsonrpc": "2.0", "id": req_id, "method": "shutdown", "params": null}));
        self.send(&json!({"jsonrpc": "2.0", "method": "exit", "params": null}));
        self.stdin.take();
        let status = self.child.wait().expect("wait lsp child");
        if let Some(h) = self.reader_handle.take() {
            let _ = h.join();
        }
        assert!(
            status.success(),
            "expected clean exit, got {status:?}; stderr={}",
            self.child.stderr_tail()
        );
    }
}

fn write_watchable_spec(dir: &Path, required_prefix: &str) {
    fs::write(
        dir.join("kayo.toml"),
        "[package]\nname = \"watch-test\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
         [ide]\nextensions = [\"isa\"]\ndiag = \"isa_diag\"\nsymbols = \"isa_symbols\"\n",
    )
    .expect("write kayo.toml");
    fs::write(
        dir.join("main.kayo"),
        format!(
            "pub struct IsaDiag {{ span: Span, message: Str, severity: Str, uri: Option<Str> }}\n\
             pub struct IsaSymbol {{ name: Str, kind: Str, span: Span, uri: Option<Str> }}\n\
             pub query isa_diag(docs: List<(Str, Str)>) -> List<IsaDiag> {{\n\
                 List::fold(docs, [], |acc, entry| {{\n\
                     let (uri, content) = entry;\n\
                     if !Str::starts_with(content, \"{required_prefix}\") {{\n\
                         List::push(acc, new IsaDiag {{\n\
                             span: span_of(content),\n\
                             message: \"expected prefix {required_prefix}\",\n\
                             severity: \"error\",\n\
                             uri: Option::Some(uri),\n\
                         }})\n\
                     }} else {{ acc }}\n\
                 }})\n\
             }}\n\
             pub query isa_symbols(docs: List<(Str, Str)>) -> List<IsaSymbol> {{\n\
                 List::fold(docs, [], |acc, entry| {{\n\
                     let (uri, _) = entry;\n\
                     List::push(acc, new IsaSymbol {{ name: uri, kind: \"image\", span: span_of(uri), uri: Option::Some(uri) }})\n\
                 }})\n\
             }}\n"
        ),
    )
    .expect("write main.kayo");
}

fn assert_broken_edit_keeps_last_good(client: &mut LspClient, spec_dir: &Path, corpus_uri: &str) {
    let mut seen = Vec::new();
    fs::write(spec_dir.join("main.kayo"), "pub query broken_spec( -> {\n")
        .expect("write broken spec");

    let warn_log = client
        .wait_for(&mut seen, Duration::from_secs(10), |m| {
            m.get("method") == Some(&json!("window/logMessage"))
                && m["params"]["type"] == json!(2)
        })
        .unwrap_or_else(|| panic!("expected warning logMessage on broken spec; seen={seen:?}"));
    assert!(
        warn_log["params"]["message"]
            .as_str()
            .unwrap_or("")
            .contains("retaining last-known-good"),
        "unexpected warning log: {warn_log}"
    );

    client.send(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/documentSymbol",
        "params": { "textDocument": { "uri": corpus_uri } }
    }));
    let sym_resp = client
        .wait_for(&mut seen, Duration::from_secs(10), |m| {
            m.get("id") == Some(&json!(2))
        })
        .unwrap_or_else(|| panic!("last-good engine did not answer documentSymbol; seen={seen:?}"));
    assert_eq!(sym_resp["result"].as_array().map(Vec::len), Some(1));
}

fn assert_fixed_spec_hot_reloads(client: &mut LspClient, spec_dir: &Path, corpus_uri: &str) {
    let mut seen = Vec::new();
    write_watchable_spec(spec_dir, "ROM:");

    let refreshed_diag = client
        .wait_for(&mut seen, Duration::from_secs(10), |m| {
            m.get("method") == Some(&json!("textDocument/publishDiagnostics"))
                && m["params"]["uri"] == json!(corpus_uri)
                && m["params"]["diagnostics"]
                    .as_array()
                    .is_some_and(|ds| !ds.is_empty())
        })
        .unwrap_or_else(|| panic!("expected refreshed publishDiagnostics after fix; seen={seen:?}"));
    assert!(
        refreshed_diag["params"]["diagnostics"][0]["message"]
            .as_str()
            .unwrap_or("")
            .contains("expected prefix ROM:"),
        "expected new ROM: diagnostic after hot-reload: {refreshed_diag}"
    );
    let cl_req = client
        .wait_for(&mut seen, Duration::from_secs(5), |m| {
            m.get("method") == Some(&json!("workspace/codeLens/refresh"))
        })
        .unwrap_or_else(|| panic!("expected workspace/codeLens/refresh; seen={seen:?}"));
    let ih_req = client
        .wait_for(&mut seen, Duration::from_secs(5), |m| {
            m.get("method") == Some(&json!("workspace/inlayHint/refresh"))
        })
        .unwrap_or_else(|| panic!("expected workspace/inlayHint/refresh; seen={seen:?}"));

    let cl_id = cl_req["id"]
        .as_u64()
        .unwrap_or_else(|| panic!("expected numeric id on codeLens/refresh: {cl_req}"));
    let ih_id = ih_req["id"]
        .as_u64()
        .unwrap_or_else(|| panic!("expected numeric id on inlayHint/refresh: {ih_req}"));
    assert!(
        ih_id > cl_id,
        "refresh server request IDs must be monotonically increasing: {cl_id} vs {ih_id}"
    );

    // Send client responses back to verify the reader ignores response frames with zero ping-pong.
    client.send(&json!({"jsonrpc": "2.0", "id": cl_id, "result": null}));
    client.send(&json!({"jsonrpc": "2.0", "id": ih_id, "result": null}));
}

#[test]
fn lsp_watch_spec_survives_broken_edit_and_hot_reloads_on_fix() {
    let spec_dir = tempfile::tempdir().expect("spec tempdir");
    write_watchable_spec(spec_dir.path(), "ISA:");
    let manifest_path = spec_dir.path().join("kayo.toml");

    let spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args([
            "serve",
            "lsp",
            "--spec",
            manifest_path.to_str().expect("utf8 manifest path"),
            "--watch-spec",
        ])
        .stderr_mode(StderrMode::default())
        .timeout(Duration::from_secs(60));
    let mut client = LspClient::spawn(&spec);

    let corpus_uri = "file:///corpus_buf.isa";
    client.send(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {
            "capabilities": {
                "workspace": {
                    "codeLens": { "refreshSupport": true },
                    "inlayHint": { "refreshSupport": true }
                }
            }
        }
    }));
    client.send(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": corpus_uri,
                "languageId": "isa",
                "version": 1,
                "text": "ISA:0102"
            }
        }
    }));

    let mut seen = Vec::new();
    let init_resp = client
        .wait_for(&mut seen, Duration::from_secs(15), |m| {
            m.get("id") == Some(&json!(1))
        })
        .unwrap_or_else(|| panic!("timed out waiting for initialize; seen={seen:?}"));
    assert!(init_resp["result"]["capabilities"]["codeLensProvider"].is_object());

    let initial_diag = client
        .wait_for(&mut seen, Duration::from_secs(15), |m| {
            m.get("method") == Some(&json!("textDocument/publishDiagnostics"))
                && m["params"]["uri"] == json!(corpus_uri)
        })
        .unwrap_or_else(|| panic!("timed out waiting for initial publishDiagnostics; seen={seen:?}"));
    assert!(
        initial_diag["params"]["diagnostics"]
            .as_array()
            .expect("diags")
            .is_empty(),
        "initial ISA:0102 buffer should be clean: {initial_diag}"
    );

    assert_broken_edit_keeps_last_good(&mut client, spec_dir.path(), corpus_uri);
    assert_fixed_spec_hot_reloads(&mut client, spec_dir.path(), corpus_uri);
    client.shutdown_and_exit(3);
}

#[test]
fn lsp_exit_without_shutdown_exits_nonzero() {
    let spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args(["serve", "lsp", "--stdio"])
        .stderr_mode(StderrMode::default())
        .timeout(Duration::from_secs(30));
    let mut client = LspClient::spawn(&spec);
    client.send(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}));
    let mut seen = Vec::new();
    let _ = client
        .wait_for(&mut seen, Duration::from_secs(10), |m| {
            m.get("id") == Some(&json!(1))
        })
        .expect("initialize response");
    client.send(&json!({"jsonrpc": "2.0", "method": "exit", "params": null}));
    client.stdin.take();
    let status = client.child.wait().expect("wait lsp child");
    if let Some(h) = client.reader_handle.take() {
        let _ = h.join();
    }
    assert!(
        !status.success(),
        "LSP 3.17 requires exit code 1 when exit arrives without shutdown, got {status:?}"
    );
}

#[test]
fn lsp_watch_spec_requires_spec_flag() {
    let out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args(["serve", "lsp", "--watch-spec"])
        .run()
        .expect("run kayo lsp --watch-spec");
    assert!(!out.success());
    let stderr = out.stderr_lossy();
    assert!(
        stderr.contains("--watch-spec") && stderr.contains("--spec"),
        "expected helpful error message, got: {stderr}"
    );
}

#[test]
fn lsp_default_standalone_kayo_file_outside_repo_subprocess() {
    let tmp = tempfile::tempdir().expect("tempdir outside repo");
    let file = tmp.path().join("outside.kayo");
    let src = "pub fn inc(x: Int) -> Int {\n    x + 1\n}\npub fn call_inc(y: Int) -> Int {\n    inc(y)\n}\nlaw inc_gt: forall x: Int . inc(x) > x;\n";
    fs::write(&file, src).expect("write outside.kayo");
    let uri = format!("file://{}", file.display());

    let spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
        .args(["serve", "lsp", "--stdio"])
        .current_dir(tmp.path())
        .stderr_mode(StderrMode::default())
        .timeout(Duration::from_secs(30));
    let mut client = LspClient::spawn(&spec);

    client.send(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}));
    client.send(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {"textDocument": {"uri": uri, "languageId": "kayo", "version": 1, "text": src}}
    }));
    client.send(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 5}}
    }));
    client.send(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "kayo/blastRadius",
        "params": {"uri": uri, "decl": "inc"}
    }));

    let mut seen = Vec::new();
    let hov = client
        .wait_for(&mut seen, Duration::from_secs(10), |m| {
            m.get("id") == Some(&json!(2))
        })
        .unwrap_or_else(|| panic!("expected hover response; seen={seen:?}"));
    assert!(
        hov["result"]["contents"]["value"]
            .as_str()
            .unwrap_or("")
            .contains("fn inc")
    );

    let br = client
        .wait_for(&mut seen, Duration::from_secs(10), |m| {
            m.get("id") == Some(&json!(3))
        })
        .unwrap_or_else(|| panic!("expected blastRadius response; seen={seen:?}"));
    assert!(br["result"]["reverse_cone"].to_string().contains("call_inc"));

    client.shutdown_and_exit(4);
}
