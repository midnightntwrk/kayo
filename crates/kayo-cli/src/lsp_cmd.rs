//! `kayo lsp` (LSP 3.17 JSON-RPC server over stdio) and `kayo inspect` (1-shot structured query
//! tool for humans and AI agents), sharing the exact same incremental [`WorkspaceEngine`] and
//! [`GenericDslEngine`].

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::PathBuf;

use clap::Args;
use kayo_dsl::lang::ide::{
    GenericDslEngine, IdeBlastRadius, IdeDiagnostic, IdeHover, IdeLocation, IdeRange, IdeSymbol,
    WorkspaceEngine,
};
use kayo_dsl::lang::load_and_elaborate_with_overrides;
use serde::Serialize;
use serde_json::{Value, json};

use crate::CliError;

/// Command-line arguments for `kayo lsp`.
#[derive(Debug, Args)]
pub struct LspArgs {
    /// Run LSP over standard input/output (default transport).
    #[arg(long, default_value_t = true)]
    pub stdio: bool,
    /// Optional `.kayo` specification defining a `grammar` to launch a generic DSL LSP.
    #[arg(long)]
    pub spec: Option<PathBuf>,
}

/// Command-line arguments for `kayo inspect` (dual human/agent query CLI).
#[derive(Debug, Args)]
pub struct InspectArgs {
    /// Target `.kayo` (or user-DSL with `--spec`) source file.
    pub file: PathBuf,
    /// Optional 1-based cursor position `LINE:COL` for hover and go-to-definition queries.
    #[arg(long)]
    pub at: Option<String>,
    /// Include CST outline symbols.
    #[arg(long)]
    pub symbols: bool,
    /// Include live diagnostics (`KY####` + `smashed-line` lints).
    #[arg(long)]
    pub diagnostics: bool,
    /// Compute `DefDigest { I, S, T }` + `reverse_cone` blast radius for a named declaration.
    #[arg(long)]
    pub blast_radius: Option<String>,
    /// Run cached Z3 law proofs and include proof status overlays.
    #[arg(long)]
    pub prove: bool,
    /// Optional `.kayo` specification defining a `grammar` to inspect a user DSL file.
    #[arg(long)]
    pub spec: Option<PathBuf>,
}

#[derive(Debug, Serialize)]
struct InspectReport {
    file: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    diagnostics: Option<Vec<IdeDiagnostic>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbols: Option<Vec<IdeSymbol>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    hover: Option<IdeHover>,
    #[serde(skip_serializing_if = "Option::is_none")]
    definition: Option<IdeLocation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    blast_radius: Option<IdeBlastRadius>,
    #[serde(skip_serializing_if = "Option::is_none")]
    laws: Option<Vec<kayo_dsl::lang::prove::LawProofEntry>>,
}

/// Runs `kayo lsp --stdio` until the client sends `exit` or closes stdin.
///
/// # Errors
/// Returns [`CliError`] on invalid `--spec` or fatal stdio errors.
pub fn run_lsp(args: &LspArgs) -> Result<(), CliError> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    let generic = load_generic_engine(args.spec.as_deref())?;
    serve_lsp_loop(&mut reader, &mut writer, generic)
}

fn load_generic_engine(spec: Option<&std::path::Path>) -> Result<Option<GenericDslEngine>, CliError> {
    let Some(spec_path) = spec else {
        return Ok(None);
    };
    let (_, core) = load_and_elaborate_with_overrides(spec_path, &BTreeMap::new())
        .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))?;
    let Some(grammar) = core.into_data().grammars.into_iter().next() else {
        return Err(CliError::InvalidArgument(format!(
            "spec `{}` defines no `grammar` declarations",
            spec_path.display()
        )));
    };
    Ok(Some(GenericDslEngine::new(grammar)))
}

/// Runs 1-shot `kayo inspect` over a single file and returns `(clean, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid arguments, I/O errors, or JSON serialization failure.
pub fn run_inspect(args: &InspectArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let src = fs::read_to_string(&args.file)?;
    let uri = format!("file://{}", args.file.display());
    let show_all = !args.symbols
        && !args.diagnostics
        && args.at.is_none()
        && args.blast_radius.is_none()
        && !args.prove;

    if let Some(mut generic) = load_generic_engine(args.spec.as_deref())? {
        let diags = generic.update_document(&uri, src);
        let syms = generic.document_symbols(&uri);
        let clean = diags.is_empty();
        let report = InspectReport {
            file: args.file.display().to_string(),
            diagnostics: (args.diagnostics || show_all).then_some(diags),
            symbols: (args.symbols || show_all).then_some(syms),
            hover: None,
            definition: None,
            blast_radius: None,
            laws: None,
        };
        return render_inspect_report(&report, clean, json_output);
    }

    let mut engine = WorkspaceEngine::new();
    let snap = engine.update_document(&uri, src);
    let diags = snap.diagnostics.clone();
    let syms = snap.symbols.clone();
    let clean = !diags
        .iter()
        .any(|d| d.severity == kayo_dsl::lang::ide::IdeSeverity::Error);

    let (hover, definition) = if let Some(at) = &args.at {
        let (line, col) = parse_line_col(at)?;
        (
            engine.hover(&uri, line, col, args.prove, None),
            engine.goto_definition(&uri, line, col),
        )
    } else {
        (None, None)
    };
    let blast_radius = args
        .blast_radius
        .as_deref()
        .and_then(|decl| engine.blast_radius_of(&uri, decl));
    let laws = args.prove.then(|| engine.prove_laws(&uri, None));

    let report = InspectReport {
        file: args.file.display().to_string(),
        diagnostics: (args.diagnostics || show_all).then_some(diags),
        symbols: (args.symbols || show_all).then_some(syms),
        hover,
        definition,
        blast_radius,
        laws,
    };
    render_inspect_report(&report, clean, json_output)
}

fn parse_line_col(spec: &str) -> Result<(u32, u32), CliError> {
    let Some((l, c)) = spec.split_once(':') else {
        return Err(CliError::InvalidArgument(format!(
            "`--at` must be `LINE:COL`, got `{spec}`"
        )));
    };
    let line = l
        .parse::<u32>()
        .map_err(|_| CliError::InvalidArgument(format!("invalid line `{l}` in `--at`")))?;
    let col = c
        .parse::<u32>()
        .map_err(|_| CliError::InvalidArgument(format!("invalid col `{c}` in `--at`")))?;
    Ok((line, col))
}

fn render_inspect_report(
    report: &InspectReport,
    clean: bool,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(report)
            .map_err(|e| CliError::InvalidArgument(format!("inspect JSON: {e}")))?;
        out.push('\n');
        return Ok((clean, out));
    }
    let mut out = String::new();
    let _ = writeln!(out, "inspect: {}", report.file);
    if let Some(diags) = &report.diagnostics {
        let _ = writeln!(out, "diagnostics ({}):", diags.len());
        for d in diags {
            let code = d.code.as_deref().unwrap_or("diag");
            let _ = writeln!(
                out,
                "  {}:{}: [{code}] {}",
                d.range.start_line, d.range.start_col, d.message
            );
        }
    }
    if let Some(syms) = &report.symbols {
        let _ = writeln!(out, "symbols ({}):", syms.len());
        for s in syms {
            let _ = writeln!(
                out,
                "  {} {} ({}:{})",
                s.kind, s.name, s.range.start_line, s.range.start_col
            );
        }
    }
    if let Some(hov) = &report.hover {
        let _ = writeln!(out, "hover:\n{}", hov.markdown);
    }
    if let Some(def) = &report.definition {
        let _ = writeln!(
            out,
            "definition: {} {} at {}:{}:{}",
            def.kind, def.name, def.uri, def.range.start_line, def.range.start_col
        );
    }
    if let Some(br) = &report.blast_radius {
        let _ = writeln!(
            out,
            "blast_radius({}): I={} S={} T={} reverse_cone=[{}]",
            br.decl,
            &br.interface_digest[..12.min(br.interface_digest.len())],
            &br.semantic_digest[..12.min(br.semantic_digest.len())],
            &br.transitive_digest[..12.min(br.transitive_digest.len())],
            br.reverse_cone.join(", ")
        );
    }
    if let Some(laws) = &report.laws {
        let _ = writeln!(out, "laws ({}):", laws.len());
        for l in laws {
            let _ = writeln!(out, "  {}: {:?}", l.name, l.status);
        }
    }
    Ok((clean, out))
}

/// Core JSON-RPC 2.0 / LSP 3.17 framing & dispatch loop (testable over in-memory buffers).
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "complete LSP 3.17 request/notification dispatcher"
)]
fn serve_lsp_loop<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
    mut generic: Option<GenericDslEngine>,
) -> Result<(), CliError> {
    let mut workspace = WorkspaceEngine::new();
    let mut shutdown_requested = false;

    while let Some(msg) = read_lsp_message(reader)? {
        let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
        let id = msg.get("id").cloned();
        let params = msg.get("params").cloned().unwrap_or(Value::Null);

        match method {
            "initialize" => {
                let result = json!({
                    "capabilities": {
                        "textDocumentSync": 1,
                        "hoverProvider": generic.is_none(),
                        "definitionProvider": generic.is_none(),
                        "documentSymbolProvider": true,
                        "documentFormattingProvider": true,
                        "documentRangeFormattingProvider": generic.is_none(),
                        "codeActionProvider": false,
                    },
                    "serverInfo": {
                        "name": "kayo-lsp",
                        "version": env!("CARGO_PKG_VERSION"),
                    }
                });
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": result }),
                    )?;
                }
            }
            "initialized" => {}
            "shutdown" => {
                shutdown_requested = true;
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": Value::Null }),
                    )?;
                }
            }
            "exit" => break,
            "textDocument/didOpen" => {
                if let (Some(uri), Some(text)) = (
                    params
                        .pointer("/textDocument/uri")
                        .and_then(Value::as_str),
                    params
                        .pointer("/textDocument/text")
                        .and_then(Value::as_str),
                ) {
                    let (src_text, diags) = if let Some(g) = &mut generic {
                        let d = g.update_document(uri, text.to_owned());
                        (g.source_text(uri).unwrap_or(text), d)
                    } else {
                        let snap = workspace.update_document(uri, text.to_owned());
                        (snap.text.as_str(), snap.diagnostics.clone())
                    };
                    publish_diagnostics(writer, uri, src_text, &diags)?;
                }
            }
            "textDocument/didChange" => {
                if let Some(uri) = params
                    .pointer("/textDocument/uri")
                    .and_then(Value::as_str)
                    && let Some(text) = params
                        .pointer("/contentChanges/0/text")
                        .and_then(Value::as_str)
                {
                    let (src_text, diags) = if let Some(g) = &mut generic {
                        let d = g.update_document(uri, text.to_owned());
                        (g.source_text(uri).unwrap_or(text), d)
                    } else {
                        let snap = workspace.update_document(uri, text.to_owned());
                        (snap.text.as_str(), snap.diagnostics.clone())
                    };
                    publish_diagnostics(writer, uri, src_text, &diags)?;
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = params
                    .pointer("/textDocument/uri")
                    .and_then(Value::as_str)
                {
                    if let Some(g) = &mut generic {
                        g.close_document(uri);
                    } else {
                        workspace.close_document(uri);
                    }
                    publish_diagnostics(writer, uri, "", &[])?;
                }
            }
            "textDocument/documentSymbol" => {
                let uri = params
                    .pointer("/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let (src_text, syms) = if let Some(g) = &generic {
                    (g.source_text(uri).unwrap_or(""), g.document_symbols(uri))
                } else {
                    workspace.snapshot(uri).map_or(("", Vec::new()), |s| {
                        (s.text.as_str(), s.symbols.clone())
                    })
                };
                let lsp_syms: Vec<Value> = syms.iter().map(|s| symbol_to_lsp(src_text, s)).collect();
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": lsp_syms }),
                    )?;
                }
            }
            "textDocument/hover" => {
                let uri = params
                    .pointer("/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let src_text = workspace.snapshot(uri).map_or("", |s| s.text.as_str());
                let (line, col) = lsp_position_1based(src_text, &params);
                let result = workspace
                    .hover(uri, line, col, false, None)
                    .map_or(Value::Null, |h| {
                        json!({
                            "contents": { "kind": "markdown", "value": h.markdown },
                            "range": range_to_lsp(src_text, h.range),
                        })
                    });
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": result }),
                    )?;
                }
            }
            "textDocument/definition" => {
                let uri = params
                    .pointer("/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let src_text = workspace.snapshot(uri).map_or("", |s| s.text.as_str());
                let (line, col) = lsp_position_1based(src_text, &params);
                let result = workspace
                    .goto_definition(uri, line, col)
                    .map_or(Value::Null, |loc| {
                        let target_src = workspace
                            .snapshot(&loc.uri)
                            .map_or(src_text, |s| s.text.as_str());
                        json!({ "uri": loc.uri, "range": range_to_lsp(target_src, loc.range) })
                    });
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": result }),
                    )?;
                }
            }
            "textDocument/formatting" => {
                let uri = params
                    .pointer("/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let formatted = if let Some(g) = &generic {
                    g.format_document(uri).ok()
                } else {
                    workspace.format_document(uri).ok()
                };
                let edits = match formatted {
                    Some(new_text) => {
                        let line_count = if let Some(g) = &generic {
                            g.source_text(uri).map_or(0, |s| s.lines().count() + 1)
                        } else {
                            workspace
                                .snapshot(uri)
                                .map_or(0, |s| s.text.lines().count() + 1)
                        };
                        json!([{
                            "range": {
                                "start": { "line": 0, "character": 0 },
                                "end": { "line": line_count, "character": 0 }
                            },
                            "newText": new_text
                        }])
                    }
                    None => json!([]),
                };
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": edits }),
                    )?;
                }
            }
            "textDocument/rangeFormatting" => {
                let uri = params
                    .pointer("/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let edits = if generic.is_none()
                    && let Some(snap) = workspace.snapshot(uri)
                {
                    let src_text = snap.text.as_str();
                    let sl = params
                        .pointer("/range/start/line")
                        .and_then(Value::as_u64)
                        .unwrap_or(0);
                    let sc = params
                        .pointer("/range/start/character")
                        .and_then(Value::as_u64)
                        .unwrap_or(0);
                    let el = params
                        .pointer("/range/end/line")
                        .and_then(Value::as_u64)
                        .unwrap_or(sl);
                    let ec = params
                        .pointer("/range/end/character")
                        .and_then(Value::as_u64)
                        .unwrap_or(sc);
                    let start_line = u32::try_from(sl).unwrap_or(0).saturating_add(1);
                    let start_col = u32::try_from(sc).unwrap_or(0).saturating_add(1);
                    let end_line = u32::try_from(el).unwrap_or(0).saturating_add(1);
                    let end_col = u32::try_from(ec).unwrap_or(0).saturating_add(1);
                    match workspace.format_range(uri, start_line, start_col, end_line, end_col) {
                        Ok(Some((range, new_text))) => json!([{
                            "range": range_to_lsp(src_text, range),
                            "newText": new_text,
                        }]),
                        _ => json!([]),
                    }
                } else {
                    json!([])
                };
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": edits }),
                    )?;
                }
            }
            "kayo/blastRadius" => {
                let uri = params.get("uri").and_then(Value::as_str).unwrap_or("");
                let decl = params.get("decl").and_then(Value::as_str).unwrap_or("");
                let result = workspace
                    .blast_radius_of(uri, decl)
                    .map_or(Value::Null, |br| serde_json::to_value(br).unwrap_or(Value::Null));
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": result }),
                    )?;
                }
            }
            _ => {
                if let Some(req_id) = id {
                    write_lsp_message(
                        writer,
                        &json!({ "jsonrpc": "2.0", "id": req_id, "result": Value::Null }),
                    )?;
                }
            }
        }
        if shutdown_requested && method == "exit" {
            break;
        }
    }
    Ok(())
}

fn lsp_position_1based(src: &str, params: &Value) -> (u32, u32) {
    let line0 = u32::try_from(
        params
            .pointer("/position/line")
            .and_then(Value::as_u64)
            .unwrap_or(0),
    )
    .unwrap_or(0);
    let col0_utf16 = u32::try_from(
        params
            .pointer("/position/character")
            .and_then(Value::as_u64)
            .unwrap_or(0),
    )
    .unwrap_or(0);
    kayo_dsl::lang::syntax_tree::utf16_pos_to_line_col(src, line0, col0_utf16)
}

fn range_to_lsp(src: &str, r: IdeRange) -> Value {
    let (sl, sc, el, ec) = r.to_lsp_utf16(src);
    json!({
        "start": { "line": sl, "character": sc },
        "end": { "line": el, "character": ec },
    })
}

fn symbol_to_lsp(src: &str, s: &IdeSymbol) -> Value {
    let lsp_kind = match s.kind.as_str() {
        "fn" | "query" => 12,
        "struct" | "tapes" => 23,
        "enum" => 10,
        "machine" | "grammar" | "mapping" => 5,
        "const" => 14,
        "effect" => 11,
        _ => 13,
    };
    json!({
        "name": s.name,
        "kind": lsp_kind,
        "range": range_to_lsp(src, s.range),
        "selectionRange": range_to_lsp(src, s.selection_range),
    })
}

fn publish_diagnostics<W: Write>(
    writer: &mut W,
    uri: &str,
    src: &str,
    diags: &[IdeDiagnostic],
) -> Result<(), CliError> {
    let lsp_diags: Vec<Value> = diags
        .iter()
        .map(|d| {
            let mut msg = d.message.clone();
            if let Some(hint) = &d.hint {
                let _ = write!(msg, "\nhint: {hint}");
            }
            json!({
                "range": range_to_lsp(src, d.range),
                "severity": d.severity.lsp_code(),
                "code": d.code,
                "source": "kayo",
                "message": msg,
            })
        })
        .collect();
    write_lsp_message(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": { "uri": uri, "diagnostics": lsp_diags }
        }),
    )
}

fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>, CliError> {
    let mut content_length: Option<usize> = None;
    let mut header = String::new();
    loop {
        header.clear();
        let n = reader.read_line(&mut header)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = header.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
            content_length = rest.trim().parse::<usize>().ok();
        }
    }
    let Some(len) = content_length else {
        return Ok(None);
    };
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf)?;
    let val: Value = serde_json::from_slice(&buf)
        .map_err(|e| CliError::InvalidArgument(format!("invalid LSP JSON: {e}")))?;
    Ok(Some(val))
}

fn write_lsp_message<W: Write>(writer: &mut W, msg: &Value) -> Result<(), CliError> {
    let payload = serde_json::to_vec(msg)
        .map_err(|e| CliError::InvalidArgument(format!("LSP JSON encode: {e}")))?;
    write!(writer, "Content-Length: {}\r\n\r\n", payload.len())?;
    writer.write_all(&payload)?;
    writer.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn frame(v: &Value) -> Vec<u8> {
        let b = serde_json::to_vec(v).expect("json");
        format!("Content-Length: {}\r\n\r\n{}", b.len(), String::from_utf8(b).expect("utf8"))
            .into_bytes()
    }

    #[test]
    fn lsp_stdio_roundtrip_initialize_diagnostics_hover_formatting_and_blast_radius() {
        let uri = "file:///test.kayo";
        let src = "pub   fn   inc(x:Int)->Int{x+1}\npub fn caller(y: Int) -> Int {\n    inc(y)\n}\n";
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"kayo","version":1,"text":src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/documentSymbol",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/hover",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":5}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":4,"method":"textDocument/formatting",
            "params":{"textDocument":{"uri":uri},"options":{"tabSize":4,"insertSpaces":true}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":5,"method":"kayo/blastRadius",
            "params":{"uri":uri,"decl":"inc"}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":6,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, None).expect("serve lsp");

        let mut out_reader = Cursor::new(out_buf);
        let mut msgs = Vec::new();
        while let Some(m) = read_lsp_message(&mut out_reader).expect("read out") {
            msgs.push(m);
        }
        assert!(msgs.len() >= 6, "expected >= 6 LSP messages, got {}", msgs.len());
        let resp_sym = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("sym");
        assert_eq!(resp_sym["result"].as_array().map(Vec::len), Some(2));
        let resp_hov = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("hov");
        assert!(resp_hov["result"]["contents"]["value"].as_str().unwrap_or("").contains("fn inc"));
        let resp_fmt = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).expect("fmt");
        assert!(resp_fmt["result"][0]["newText"].as_str().unwrap_or("").contains("pub fn inc(x: Int) -> Int"));
        let resp_br = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).expect("br");
        assert!(resp_br["result"]["reverse_cone"].to_string().contains("caller"));
    }
}
