#![forbid(unsafe_code)]
//! End-to-end JSON-RPC framing and incremental-edit algebraic invariant tests for `kayo lsp`.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use kayo_process::{ProcessSpec, StderrMode, StreamingChild};
use serde_json::{Value, json};

fn fixture_manifest(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../kayo-lang-eval/tests/fixtures/ide")
        .join(name)
        .join("kayo.toml")
}

fn frame(v: &Value) -> Vec<u8> {
    let body = serde_json::to_vec(v).expect("encode json-rpc payload");
    let mut out = format!("Content-Length: {}\r\n\r\n", body.len()).into_bytes();
    out.extend_from_slice(&body);
    out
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

struct LspSession {
    child: StreamingChild,
    stdin: Option<std::process::ChildStdin>,
    rx: mpsc::Receiver<Value>,
    reader_handle: Option<JoinHandle<()>>,
    seen: Vec<Value>,
    next_id: u64,
}

impl LspSession {
    fn spawn_native() -> Self {
        let spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args(["serve", "lsp", "--stdio"])
            .stderr_mode(StderrMode::default())
            .timeout(Duration::from_secs(60));
        Self::spawn_process(&spec)
    }

    fn spawn_spec(spec_manifest: &Path) -> Self {
        let spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "serve",
                "lsp",
                "--stdio",
                "--spec",
                spec_manifest.to_str().expect("utf8 spec path"),
            ])
            .stderr_mode(StderrMode::default())
            .timeout(Duration::from_secs(60));
        Self::spawn_process(&spec)
    }

    fn spawn_spec_core(spec_manifest: &Path) -> Self {
        let spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "serve",
                "lsp",
                "--stdio",
                "--sandbox",
                "core",
                "--spec",
                spec_manifest.to_str().expect("utf8 spec path"),
            ])
            .stderr_mode(StderrMode::default())
            .timeout(Duration::from_secs(60));
        Self::spawn_process(&spec)
    }

    fn spawn_process(spec: &ProcessSpec) -> Self {
        let mut child = StreamingChild::spawn(spec).expect("spawn kayo lsp --stdio");
        let stdin = child.take_stdin().expect("lsp stdin");
        let stdout = child.take_stdout().expect("lsp stdout");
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
            seen: Vec::new(),
            next_id: 1,
        }
    }

    fn send(&mut self, msg: &Value) {
        let stdin = self.stdin.as_mut().expect("stdin open");
        stdin.write_all(&frame(msg)).expect("write lsp frame");
        stdin.flush().expect("flush lsp stdin");
    }

    fn send_batch(&mut self, msgs: &[Value]) {
        let stdin = self.stdin.as_mut().expect("stdin open");
        let mut buf = Vec::new();
        for msg in msgs {
            buf.extend_from_slice(&frame(msg));
        }
        stdin.write_all(&buf).expect("write batched lsp frames");
        stdin.flush().expect("flush batched lsp stdin");
    }

    fn recv_next_matching(
        &mut self,
        timeout: Duration,
        mut pred: impl FnMut(&Value) -> bool,
    ) -> Value {
        let deadline = Instant::now() + timeout;
        while let Some(rem) = deadline.checked_duration_since(Instant::now()) {
            match self.rx.recv_timeout(rem) {
                Ok(msg) => {
                    let matched = pred(&msg);
                    self.seen.push(msg.clone());
                    if matched {
                        return msg;
                    }
                }
                Err(mpsc::RecvTimeoutError::Timeout | mpsc::RecvTimeoutError::Disconnected) => {
                    break;
                }
            }
        }
        panic!(
            "timed out waiting for expected LSP message; stderr={}\nseen={:#?}",
            self.child.stderr_tail(),
            self.seen
        );
    }

    fn initialize(&mut self) -> Value {
        let id = self.alloc_id();
        self.send(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "initialize",
            "params": {}
        }));
        self.recv_next_matching(Duration::from_secs(20), |m| m.get("id") == Some(&json!(id)))
    }

    fn did_open(&mut self, uri: &str, language_id: &str, version: i64, text: &str) -> Value {
        self.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": language_id,
                    "version": version,
                    "text": text
                }
            }
        }));
        self.wait_diagnostics(uri)
    }

    fn did_change(&mut self, uri: &str, version: i64, text: &str) -> Value {
        self.send(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": version },
                "contentChanges": [{ "text": text }]
            }
        }));
        self.wait_diagnostics(uri)
    }

    fn wait_diagnostics(&mut self, uri: &str) -> Value {
        self.recv_next_matching(Duration::from_secs(20), |m| {
            m.get("method") == Some(&json!("textDocument/publishDiagnostics"))
                && m["params"]["uri"] == json!(uri)
        })
    }

    fn document_symbols(&mut self, uri: &str) -> Value {
        let id = self.alloc_id();
        self.send(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "textDocument/documentSymbol",
            "params": { "textDocument": { "uri": uri } }
        }));
        let resp =
            self.recv_next_matching(Duration::from_secs(20), |m| m.get("id") == Some(&json!(id)));
        resp["result"].clone()
    }

    fn definition(&mut self, uri: &str, line: u32, character: u32) -> Value {
        let id = self.alloc_id();
        self.send(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": character }
            }
        }));
        let resp =
            self.recv_next_matching(Duration::from_secs(20), |m| m.get("id") == Some(&json!(id)));
        resp["result"].clone()
    }

    fn hover(&mut self, uri: &str, line: u32, character: u32) -> Value {
        let id = self.alloc_id();
        self.send(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": character }
            }
        }));
        let resp =
            self.recv_next_matching(Duration::from_secs(20), |m| m.get("id") == Some(&json!(id)));
        resp["result"].clone()
    }

    fn completion(&mut self, uri: &str, line: u32, character: u32) -> Value {
        let id = self.alloc_id();
        self.send(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": character }
            }
        }));
        let resp =
            self.recv_next_matching(Duration::from_secs(20), |m| m.get("id") == Some(&json!(id)));
        resp["result"].clone()
    }

    fn alloc_id(&mut self) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn shutdown_and_exit(mut self) {
        let id = self.alloc_id();
        self.send_batch(&[
            json!({"jsonrpc": "2.0", "id": id, "method": "shutdown", "params": null}),
            json!({"jsonrpc": "2.0", "method": "exit", "params": null}),
        ]);
        self.stdin.take();
        let status = self.child.wait().expect("wait lsp child");
        if let Some(handle) = self.reader_handle.take() {
            let _ = handle.join();
        }
        assert!(
            status.success(),
            "expected clean LSP exit, got {status:?}; stderr={}",
            self.child.stderr_tail()
        );
    }
}

fn assert_did_change_sequence_matches_fresh_did_open(
    fixture: &str,
    uri: &str,
    language_id: &str,
    v1_open: &str,
    v2_change: &str,
    v3_final: &str,
    hover_pos: Option<(u32, u32)>,
) {
    let manifest = fixture_manifest(fixture);

    let mut inc = LspSession::spawn_spec(&manifest);
    let init_inc = inc.initialize();
    assert_eq!(
        init_inc["result"]["capabilities"]["documentSymbolProvider"],
        json!(true),
        "{fixture}: expected documentSymbolProvider capability: {init_inc}"
    );
    let _diag_v1 = inc.did_open(uri, language_id, 1, v1_open);
    let _diag_v2 = inc.did_change(uri, 2, v2_change);
    let inc_final_diag = inc.did_change(uri, 3, v3_final);
    let inc_symbols = inc.document_symbols(uri);
    let inc_hover = hover_pos.map(|(line, ch)| inc.hover(uri, line, ch));
    inc.shutdown_and_exit();

    let mut fresh = LspSession::spawn_spec(&manifest);
    let _ = fresh.initialize();
    let fresh_final_diag = fresh.did_open(uri, language_id, 1, v3_final);
    let fresh_symbols = fresh.document_symbols(uri);
    let fresh_hover = hover_pos.map(|(line, ch)| fresh.hover(uri, line, ch));
    fresh.shutdown_and_exit();

    assert_eq!(
        inc_final_diag["params"], fresh_final_diag["params"],
        "{fixture}: published diagnostics after didOpen -> didChange -> didChange diverged from fresh didOpen"
    );
    assert_eq!(
        inc_symbols, fresh_symbols,
        "{fixture}: documentSymbol after didOpen -> didChange -> didChange diverged from fresh didOpen"
    );
    assert_eq!(
        inc_hover, fresh_hover,
        "{fixture}: hover after didOpen -> didChange -> didChange diverged from fresh didOpen"
    );
    if let Some(ref hov) = inc_hover {
        assert!(
            hov.is_object() && hov.get("range").is_some_and(Value::is_object),
            "{fixture}: expected non-null hover with explicit range, got {hov}"
        );
    }
}

#[test]
fn lsp_invariants_utf16_same_line_emoji_before_probed_identifier() {
    let uri = "file:///utf16_emoji.kayo";
    let line0 = "pub fn greet(s: Str) -> Str { s }\n";
    let line1 = "pub fn main() -> Str { let _ = \"🦀🚀\"; greet(\"hi\") }\n";
    let src = format!("{line0}{line1}");

    // Exact UTF-16 code-unit columns of `greet("hi")` on line 1 (`🦀` and `🚀` are 2 UTF-16 units each,
    // 4 UTF-8 bytes each, so UTF-16 offset differs from both scalar offset and byte offset).
    let call_text = "greet(\"hi\")";
    let greet_byte = line1.find(call_text).expect("greet call in line1");
    let expected_start_utf16 =
        u32::try_from(line1[..greet_byte].encode_utf16().count()).expect("u32");
    let expected_end_utf16 =
        expected_start_utf16 + u32::try_from(call_text.encode_utf16().count()).expect("u32");
    assert_ne!(
        usize::try_from(expected_start_utf16).expect("usize"),
        greet_byte,
        "test must exercise non-trivial UTF-16 vs UTF-8 byte offset delta"
    );

    let mut session = LspSession::spawn_native();
    let _ = session.initialize();
    let diags = session.did_open(uri, "kayo", 1, &src);
    assert_eq!(diags["params"]["diagnostics"], json!([]), "{diags}");

    let hov = session.hover(uri, 1, expected_start_utf16);
    assert!(
        hov.is_object(),
        "hover at UTF-16 col {expected_start_utf16} must be non-null: {hov}"
    );
    assert!(
        hov["contents"]["value"]
            .as_str()
            .is_some_and(|v| v.contains("fn greet")),
        "expected hover for `fn greet`, got: {hov}"
    );
    assert_eq!(
        hov["range"],
        json!({
            "start": { "line": 1, "character": expected_start_utf16 },
            "end": { "line": 1, "character": expected_end_utf16 },
        }),
        "hover range must be in exact UTF-16 code units: {hov}"
    );

    let def = session.definition(uri, 1, expected_start_utf16);
    assert_eq!(def["uri"], json!(uri), "{def}");
    assert_eq!(def["range"]["start"]["line"], json!(0), "{def}");
    assert_eq!(def["range"]["start"]["character"], json!(7), "{def}");
    assert_eq!(def["range"]["end"]["character"], json!(12), "{def}");

    session.shutdown_and_exit();
}

#[test]
fn lsp_invariants_toy_lang_incremental_equals_fresh() {
    let v1 = "let x = 1;\neval x;\n";
    let v2 = "let x = 1;\nlet broken = ;\neval x + missing;\n";
    let v3 = "// λ🦀 UTF-8 framing check\nlet x = 1;\nlet x = 2;\neval x + y;\n";

    assert_did_change_sequence_matches_fresh_did_open(
        "toy_lang",
        "file:///invariants.toy",
        "toy",
        v1,
        v2,
        v3,
        Some((1, 4)),
    );
}

#[test]
fn lsp_invariants_toy_ir_incremental_equals_fresh() {
    let v1 = "block entry {\n  %a = const 1;\n  ret %a;\n}\n";
    let v2 = "block entry {\n  %a = const 1;\n  %b = add %a, ;\n  ret %a;\n}\n";
    let v3 = "// IR UTF-8 é\nblock entry {\n  %a = const 1;\n  %b = add %a, %missing;\n  ret %b;\n}\n";

    assert_did_change_sequence_matches_fresh_did_open(
        "toy_ir",
        "file:///invariants.tir",
        "tir",
        v1,
        v2,
        v3,
        Some((2, 2)),
    );
}

#[test]
fn lsp_invariants_toy_isa_incremental_equals_fresh() {
    let v1 = "ISA:0102";
    let v2 = "NOP-broken-λ🦀";
    let v3 = "ISA:DEAD-é";

    assert_did_change_sequence_matches_fresh_did_open(
        "toy_isa",
        "file:///invariants.isa",
        "isa",
        v1,
        v2,
        v3,
        None,
    );
}

#[test]
fn lsp_invariants_jsonrpc_pipelined_utf8_framing_and_restore() {
    let manifest = fixture_manifest("toy_lang");
    let uri = "file:///pipelined.toy";
    let initial = "// 日本語コメント 🦀\nlet alpha = 42;\neval alpha + undef;\n";
    let edited = "// 日本語コメント 🦀\nlet alpha = ;\neval alpha;\n";

    let mut session = LspSession::spawn_spec(&manifest);
    session.send_batch(&[
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "toy",
                    "version": 1,
                    "text": initial
                }
            }
        }),
    ]);
    session.next_id = 2;

    let init_resp =
        session.recv_next_matching(Duration::from_secs(20), |m| m.get("id") == Some(&json!(1)));
    assert_eq!(
        init_resp["result"]["serverInfo"]["name"],
        json!("kayo-lsp")
    );

    let open_diag = session.wait_diagnostics(uri);
    let open_syms = session.document_symbols(uri);

    let broken_diag = session.did_change(uri, 2, edited);
    let broken_list = broken_diag["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        broken_list
            .iter()
            .any(|d| d.get("code") == Some(&json!("cpct-recovery"))),
        "broken edit must publish cpct-recovery diagnostic: {broken_diag}"
    );

    let restored_diag = session.did_change(uri, 3, initial);
    let restored_syms = session.document_symbols(uri);
    session.shutdown_and_exit();

    assert_eq!(
        restored_diag["params"], open_diag["params"],
        "restoring original text must reproduce byte-identical diagnostics"
    );
    assert_eq!(
        restored_syms, open_syms,
        "restoring original text must reproduce byte-identical documentSymbol"
    );
}

struct KoreEdit {
    file: &'static str,
    probe: &'static str,
    broken: (&'static str, &'static str),
}

const KORE_EDITS: &[KoreEdit] = &[
    KoreEdit {
        file: "def-all-sentences.kore",
        probe: "\\equals{S{}, R}",
        broken: ("where a{}(X:S{}) :=", "where a{}(X:S{})"),
    },
    KoreEdit {
        file: "fmt-canonical-comments-and-layout.kore",
        probe: "#default",
        broken: ("\"p\" = \"r\"", "\"p\" \"r\""),
    },
    KoreEdit {
        file: "fmt-comments-and-layout.kore",
        probe: "symbol c{}()",
        broken: ("endmodule", ""),
    },
    KoreEdit {
        file: "lex-quoted-hyphenated-names.kore",
        probe: "x'{X'}",
        broken: ("a'-'{}", "a'-'"),
    },
    KoreEdit {
        file: "lex-escape-edges.kore",
        probe: "module M",
        broken: ("endmodule []", "endmodule"),
    },
    KoreEdit {
        file: "hook-string-chr-last-surrogate.kore",
        probe: "o{}(\\dv{N{}}",
        broken: ("\\dv{N{}}(\"57343\")", "\\dv{N{}}(57343)"),
    },
    KoreEdit {
        file: "malformed-n33-raw-non-ascii-literal.kore",
        probe: "symbol Lblb{}",
        broken: ("[label{}(\"é\")]", "[label{}(é)]"),
    },
];

const WIDE_COMMENT: &str = "/* λ🦀 \\dv{} \"é */ ";

fn utf16_position(text: &str, byte: usize) -> (u32, u32) {
    let before = &text[..byte];
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    let line = before.matches('\n').count();
    let character = before[line_start..].encode_utf16().count();
    (
        u32::try_from(line).expect("u32 line"),
        u32::try_from(character).expect("u32 character"),
    )
}

fn shift_positions(v: &mut Value, at: (u32, u32), width: u32) {
    match v {
        Value::Object(fields) => {
            if let (Some(line), Some(character)) = (
                fields.get("line").and_then(Value::as_u64),
                fields.get("character").and_then(Value::as_u64),
            ) {
                if line == u64::from(at.0) && character >= u64::from(at.1) {
                    fields.insert("character".to_owned(), json!(character + u64::from(width)));
                }
            } else {
                for field in fields.values_mut() {
                    shift_positions(field, at, width);
                }
            }
        }
        Value::Array(items) => {
            for item in items {
                shift_positions(item, at, width);
            }
        }
        _ => {}
    }
}

#[derive(Debug, PartialEq)]
struct KoreView {
    diagnostics: Value,
    symbols: Value,
    hovers: Vec<Value>,
    completions: Vec<Value>,
}

fn kore_view(
    session: &mut LspSession,
    uri: &str,
    published: &Value,
    probes: &[(u32, u32)],
) -> KoreView {
    KoreView {
        diagnostics: published["params"].clone(),
        symbols: session.document_symbols(uri),
        hovers: probes
            .iter()
            .map(|&(line, character)| session.hover(uri, line, character))
            .collect(),
        completions: probes
            .iter()
            .map(|&(line, character)| session.completion(uri, line, character))
            .collect(),
    }
}

#[test]
fn lsp_invariants_kore_in_kayo_incremental_equals_fresh() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore-in-kayo");
    let manifest = root.join("spec/kayo.toml");
    let mut inc = LspSession::spawn_spec_core(&manifest);
    let mut fresh = LspSession::spawn_spec_core(&manifest);
    let capabilities = inc.initialize()["result"]["capabilities"].clone();
    assert_eq!(capabilities["documentSymbolProvider"], json!(true));
    let _ = fresh.initialize();

    for edit in KORE_EDITS {
        let file = edit.file;
        let uri = format!("file:///{file}");
        let original = std::fs::read_to_string(root.join("corpus/smoke").join(file))
            .unwrap_or_else(|e| panic!("{file}: {e}"));
        let at = original
            .find(edit.probe)
            .unwrap_or_else(|| panic!("{file}: no probe `{}`", edit.probe));
        assert!(
            original.contains(edit.broken.0),
            "{file}: no text `{}` to break",
            edit.broken.0
        );
        let broken = original.replacen(edit.broken.0, edit.broken.1, 1);
        let widened = format!("{}{WIDE_COMMENT}{}", &original[..at], &original[at..]);

        let position = utf16_position(&original, at);
        let wide_position = utf16_position(&widened, at + WIDE_COMMENT.len());
        let width = wide_position.1 - position.1;
        assert_eq!(wide_position.0, position.0);
        assert_ne!(usize::try_from(width).expect("usize"), WIDE_COMMENT.len());
        let probes = [(0, 0), position];
        let wide_probes = [(0, 0), wide_position];

        let published = inc.did_open(&uri, "kore", 1, &original);
        let opened = kore_view(&mut inc, &uri, &published, &probes);
        assert_eq!(opened.diagnostics["diagnostics"], json!([]), "{file}");
        assert!(
            opened.symbols.as_array().is_some_and(|s| !s.is_empty()),
            "{file}: expected CST symbols"
        );
        assert!(
            opened.completions[1]
                .as_array()
                .is_some_and(|c| !c.is_empty()),
            "{file}: expected completions at {position:?}"
        );
        if capabilities["hoverProvider"] == json!(false) {
            assert!(opened.hovers.iter().all(Value::is_null), "{file}");
        }

        let published = inc.did_change(&uri, 2, &broken);
        let inc_broken = kore_view(&mut inc, &uri, &published, &probes);
        assert!(
            published["params"]["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == json!("cpct-recovery"))),
            "{file}: broken edit must publish cpct-recovery: {published}"
        );

        let published = inc.did_change(&uri, 3, &widened);
        let inc_widened = kore_view(&mut inc, &uri, &published, &wide_probes);
        let mut shifted = opened.symbols.clone();
        shift_positions(&mut shifted, position, width);
        assert_eq!(
            inc_widened.symbols, shifted,
            "{file}: a comment must shift symbols by its UTF-16 width"
        );

        let published = inc.did_change(&uri, 4, &original);
        let restored = kore_view(&mut inc, &uri, &published, &probes);
        assert_eq!(restored, opened, "{file}: restored text diverged");

        for (text, at_probes, expected) in [
            (&broken, &probes, &inc_broken),
            (&widened, &wide_probes, &inc_widened),
        ] {
            let published = fresh.did_open(&uri, "kore", 1, text);
            let view = kore_view(&mut fresh, &uri, &published, at_probes);
            assert_eq!(expected, &view, "{file}: incremental diverged from fresh");
            fresh.send(&json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didClose",
                "params": { "textDocument": { "uri": &uri } }
            }));
            let closed = fresh.wait_diagnostics(&uri);
            assert_eq!(closed["params"]["diagnostics"], json!([]), "{file}");
        }
    }
    inc.shutdown_and_exit();
    fresh.shutdown_and_exit();
}
