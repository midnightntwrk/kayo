#![forbid(unsafe_code)]
//! Integration tests for `--sandbox native|core|wasm`, `--wasm-fuel`, and `--wasm-max-memory-bytes`
//! on `kayo inspect` and `kayo lsp`.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use kayo_process::ProcessSpec;

fn toy_isa_manifest() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../kayo-lang-eval/tests/fixtures/ide/toy_isa/kayo.toml")
}

#[cfg(feature = "wasm-hooks")]
mod wasm_enabled {
    use std::io::{BufRead, BufReader, Write};
    use std::sync::mpsc;
    use std::thread::JoinHandle;
    use std::time::Instant;

    use kayo_process::{StderrMode, StreamingChild};
    use serde_json::{Value, json};

    use super::*;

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
                Err(mpsc::RecvTimeoutError::Timeout | mpsc::RecvTimeoutError::Disconnected) => {
                    break;
                }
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
            self.send(
                &json!({"jsonrpc": "2.0", "id": req_id, "method": "shutdown", "params": null}),
            );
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

    fn run_inspect_json(manifest: &Path, sandbox: &str, target: &Path) -> (bool, Value) {
        let out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "inspect",
                "--spec",
                manifest.to_str().expect("utf8 manifest"),
                "--sandbox",
                sandbox,
                "--json",
                target.to_str().expect("utf8 target"),
            ])
            .timeout(Duration::from_secs(120))
            .run()
            .expect("run kayo inspect");
        let stdout = out.stdout_lossy();
        let parsed: Value = serde_json::from_str(&stdout).unwrap_or_else(|e| {
            panic!(
                "invalid JSON from `--sandbox {sandbox}`: {e}\nstdout={stdout}\nstderr={}",
                out.stderr_lossy()
            )
        });
        (out.success(), parsed)
    }

    #[test]
    fn inspect_toy_isa_wasm_matches_native_and_core() {
        let manifest = toy_isa_manifest();
        let tmp = tempfile::tempdir().expect("tempdir");
        let ok_file = tmp.path().join("ok.isa");
        let bad_file = tmp.path().join("bad.isa");
        fs::write(&ok_file, "ISA:0102").expect("write ok.isa");
        fs::write(&bad_file, "NOP").expect("write bad.isa");

        for (target, expected_clean) in [(&ok_file, true), (&bad_file, false)] {
            let (native_clean, native_json) = run_inspect_json(&manifest, "native", target);
            let (core_clean, core_json) = run_inspect_json(&manifest, "core", target);
            let (wasm_clean, wasm_json) = run_inspect_json(&manifest, "wasm", target);

            assert_eq!(native_clean, expected_clean, "native clean mismatch");
            assert_eq!(core_clean, expected_clean, "core clean mismatch");
            assert_eq!(wasm_clean, expected_clean, "wasm clean mismatch");
            assert_eq!(wasm_json, native_json, "wasm vs native JSON mismatch");
            assert_eq!(wasm_json, core_json, "wasm vs core JSON mismatch");
        }
    }

    #[test]
    fn lsp_toy_isa_wasm_initializes_and_publishes_diagnostics_and_symbols() {
        let manifest = toy_isa_manifest();
        let spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "serve",
                "lsp",
                "--stdio",
                "--spec",
                manifest.to_str().expect("utf8 manifest"),
                "--sandbox",
                "wasm",
            ])
            .stderr_mode(StderrMode::default())
            .timeout(Duration::from_secs(120));
        let mut client = LspClient::spawn(&spec);

        let uri = "file:///wasm_buf.isa";
        client.send(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "isa",
                    "version": 1,
                    "text": "NOP"
                }
            }
        }));
        client.send(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/documentSymbol",
            "params": { "textDocument": { "uri": uri } }
        }));

        let mut seen = Vec::new();
        let init_resp = client
            .wait_for(&mut seen, Duration::from_secs(60), |m| {
                m.get("id") == Some(&json!(1))
            })
            .unwrap_or_else(|| panic!("timed out waiting for initialize; seen={seen:?}"));
        assert!(init_resp["result"]["capabilities"]["documentSymbolProvider"].is_boolean());

        let bad_diag = client
            .wait_for(&mut seen, Duration::from_secs(60), |m| {
                m.get("method") == Some(&json!("textDocument/publishDiagnostics"))
                    && m["params"]["uri"] == json!(uri)
                    && m["params"]["diagnostics"]
                        .as_array()
                        .is_some_and(|ds| !ds.is_empty())
            })
            .unwrap_or_else(|| panic!("timed out waiting for wasm publishDiagnostics; seen={seen:?}"));
        assert!(
            bad_diag["params"]["diagnostics"][0]["message"]
                .as_str()
                .unwrap_or("")
                .contains("missing `ISA:` magic prefix"),
            "unexpected diagnostic payload: {bad_diag}"
        );

        let sym_resp = client
            .wait_for(&mut seen, Duration::from_secs(60), |m| {
                m.get("id") == Some(&json!(2))
            })
            .unwrap_or_else(|| panic!("timed out waiting for documentSymbol; seen={seen:?}"));
        let syms = sym_resp["result"].as_array().expect("symbols array");
        assert_eq!(syms.len(), 1, "expected 1 image symbol: {sym_resp}");
        assert_eq!(syms[0]["name"], uri);

        seen.clear();
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": "ISA:0102" }]
            }
        }));
        let clean_diag = client
            .wait_for(&mut seen, Duration::from_secs(60), |m| {
                m.get("method") == Some(&json!("textDocument/publishDiagnostics"))
                    && m["params"]["uri"] == json!(uri)
                    && m["params"]["diagnostics"]
                        .as_array()
                        .is_some_and(Vec::is_empty)
            })
            .unwrap_or_else(|| panic!("timed out waiting for clean publishDiagnostics; seen={seen:?}"));
        assert_eq!(clean_diag["params"]["diagnostics"], json!([]));

        client.shutdown_and_exit(3);
    }

    fn assert_inspect_fuel_exhaustion(manifest: &Path, target: &Path) {
        let inspect_out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "inspect",
                "--spec",
                manifest.to_str().expect("utf8 manifest"),
                "--sandbox",
                "wasm",
                "--wasm-fuel",
                "1",
                "--json",
                target.to_str().expect("utf8 target"),
            ])
            .timeout(Duration::from_secs(120))
            .run()
            .expect("run kayo inspect --wasm-fuel 1");
        assert!(
            inspect_out.success(),
            "inspect with exhausted fuel must exit cleanly with budget diagnostic; stderr={}",
            inspect_out.stderr_lossy()
        );
        let parsed: Value =
            serde_json::from_str(&inspect_out.stdout_lossy()).expect("valid JSON output");
        let diags = parsed["diagnostics"].as_array().expect("diagnostics array");
        assert!(
            diags.iter().any(|d| {
                d["code"].as_str() == Some("ide-budget-exceeded")
                    && d["message"]
                        .as_str()
                        .unwrap_or("")
                        .to_ascii_lowercase()
                        .contains("fuel")
            }),
            "expected ide-budget-exceeded fuel diagnostic, got: {parsed}"
        );

        let query_out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "inspect",
                "--spec",
                manifest.to_str().expect("utf8 manifest"),
                "--sandbox",
                "wasm",
                "--wasm-fuel",
                "1",
                "--query",
                "isa_diag",
                "--json",
                target.to_str().expect("utf8 target"),
            ])
            .timeout(Duration::from_secs(120))
            .run()
            .expect("run kayo inspect --query --wasm-fuel 1");
        assert!(
            !query_out.success(),
            "query with 1 fuel must fail cleanly with budget exhaustion"
        );
        let query_stderr = query_out.stderr_lossy();
        assert!(
            query_stderr.to_ascii_lowercase().contains("fuel")
                || query_stderr.to_ascii_lowercase().contains("budget"),
            "expected fuel/budget message on stderr, got: {query_stderr}"
        );
        assert!(
            !query_stderr.contains("panicked at"),
            "CLI must not panic on fuel exhaustion: {query_stderr}"
        );
    }

    fn assert_lsp_fuel_exhaustion(manifest: &Path) {
        let lsp_spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "serve",
                "lsp",
                "--stdio",
                "--spec",
                manifest.to_str().expect("utf8 manifest"),
                "--sandbox",
                "wasm",
                "--wasm-fuel",
                "1",
            ])
            .stderr_mode(StderrMode::default())
            .timeout(Duration::from_secs(120));
        let mut client = LspClient::spawn(&lsp_spec);
        let uri = "file:///fuel_exhausted.isa";
        client.send(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}));
        client.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "isa",
                    "version": 1,
                    "text": "ISA:0102"
                }
            }
        }));

        let mut seen = Vec::new();
        let fuel_diag = client
            .wait_for(&mut seen, Duration::from_secs(60), |m| {
                m.get("method") == Some(&json!("textDocument/publishDiagnostics"))
                    && m["params"]["uri"] == json!(uri)
            })
            .unwrap_or_else(|| {
                panic!("timed out waiting for fuel exhaustion publishDiagnostics; seen={seen:?}")
            });
        let lsp_diags = fuel_diag["params"]["diagnostics"]
            .as_array()
            .expect("lsp diagnostics array");
        assert!(
            lsp_diags.iter().any(|d| {
                d["code"].as_str() == Some("ide-budget-exceeded")
                    && d["message"]
                        .as_str()
                        .unwrap_or("")
                        .to_ascii_lowercase()
                        .contains("fuel")
            }),
            "expected ide-budget-exceeded fuel diagnostic in LSP, got: {fuel_diag}"
        );
        client.shutdown_and_exit(2);
    }

    #[test]
    fn wasm_sandbox_fuel_exhaustion_reports_cleanly_without_crashing() {
        let manifest = toy_isa_manifest();
        let tmp = tempfile::tempdir().expect("tempdir");
        let target = tmp.path().join("ok.isa");
        fs::write(&target, "ISA:0102").expect("write ok.isa");

        assert_inspect_fuel_exhaustion(&manifest, &target);
        assert_lsp_fuel_exhaustion(&manifest);
    }

    #[test]
    fn wasm_sandbox_fails_closed_for_host_cst_span_of_specs() {
        let toy_lang_manifest = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../kayo-lang-eval/tests/fixtures/ide/toy_lang/kayo.toml");
        let tmp = tempfile::tempdir().expect("tempdir");
        let target = tmp.path().join("sample.toy");
        fs::write(&target, "let x = 1;\neval x;\n").expect("write sample.toy");

        let out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "inspect",
                "--spec",
                toy_lang_manifest.to_str().expect("utf8 manifest"),
                "--sandbox",
                "wasm",
                "--json",
                target.to_str().expect("utf8 target"),
            ])
            .timeout(Duration::from_secs(60))
            .run()
            .expect("run kayo inspect --sandbox wasm on toy_lang");
        let stdout = out.stdout_lossy();
        let parsed: Value = serde_json::from_str(&stdout).unwrap_or_else(|e| {
            panic!("expected JSON diagnostics for strict-sandbox refusal: {e}\nstdout={stdout}\nstderr={}", out.stderr_lossy())
        });
        assert!(
            !out.success(),
            "strict --sandbox wasm on CST span_of spec must exit non-zero: {stdout}"
        );
        let diags = parsed["diagnostics"].as_array().expect("diagnostics array");
        assert!(
            diags.iter().any(|d| {
                d["code"].as_str() == Some("ide-spec-error")
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("wasm strict sandbox"))
            }),
            "strict --sandbox wasm must fail closed instead of silently running host CoreEval: {parsed}"
        );
    }
}

#[cfg(not(feature = "wasm-hooks"))]
mod wasm_disabled {
    use super::*;

    const EXPECTED_MSG: &str =
        "`--sandbox wasm` requires building `kayo-cli` with `--features wasm-hooks`";

    #[test]
    fn sandbox_wasm_fails_cleanly_without_wasm_hooks_feature() {
        let manifest = toy_isa_manifest();
        let tmp = tempfile::tempdir().expect("tempdir");
        let target = tmp.path().join("ok.isa");
        fs::write(&target, "ISA:0102").expect("write ok.isa");

        let inspect_out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "inspect",
                "--spec",
                manifest.to_str().expect("utf8 manifest"),
                "--sandbox",
                "wasm",
                "--json",
                target.to_str().expect("utf8 target"),
            ])
            .timeout(Duration::from_secs(30))
            .run()
            .expect("run kayo inspect --sandbox wasm");
        assert!(!inspect_out.success());
        let inspect_stderr = inspect_out.stderr_lossy();
        assert!(
            inspect_stderr.contains(EXPECTED_MSG),
            "expected `{EXPECTED_MSG}` in stderr, got: {inspect_stderr}"
        );

        let lsp_out = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "serve",
                "lsp",
                "--stdio",
                "--spec",
                manifest.to_str().expect("utf8 manifest"),
                "--sandbox",
                "wasm",
            ])
            .timeout(Duration::from_secs(30))
            .run()
            .expect("run kayo lsp --sandbox wasm");
        assert!(!lsp_out.success());
        let lsp_stderr = lsp_out.stderr_lossy();
        assert!(
            lsp_stderr.contains(EXPECTED_MSG),
            "expected `{EXPECTED_MSG}` in stderr, got: {lsp_stderr}"
        );
    }
}
