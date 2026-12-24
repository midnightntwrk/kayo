#![forbid(unsafe_code)]
//! Slim synchronous, document-stateless JSON-RPC 2.0 `kayo mcp --stdio` server backed by
//! `kayo inspect`.

use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_lang_verify::lang::prove::{TRY_LAW_DEFAULT_RLIMIT, TRY_LAW_MAX_RLIMIT};
use serde_json::{Map as JsonMap, Value, json};

use crate::CliError;
use crate::inspect_cmd::{self, InspectArgs};

const MCP_PROTOCOL_VERSION: &str = "2024-11-05";
const JSONRPC_PARSE_ERROR: i64 = -32700;
const JSONRPC_INVALID_REQUEST: i64 = -32600;
const JSONRPC_METHOD_NOT_FOUND: i64 = -32601;
const JSONRPC_INVALID_PARAMS: i64 = -32602;
const JSONRPC_INTERNAL_ERROR: i64 = -32603;
const MCP_SPEC_DRIFT_ERROR: i64 = -32001;
const SPEC_DRIFT_MESSAGE: &str = "spec digest mismatch or drift detected";

/// Command-line arguments for `kayo mcp`.
#[derive(Debug, Clone, Default, Args)]
pub struct McpArgs {
    /// Run MCP over standard input/output (default transport).
    #[arg(long, default_value_t = true)]
    pub stdio: bool,
    /// Optional `.kayo` specification or `kayo.toml` for generic DSL inspection.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations.
    #[arg(long)]
    pub grammar: Option<String>,
}

/// Runs `kayo mcp --stdio` until stdin closes.
///
/// # Errors
/// Returns [`CliError`] when CLI arguments are invalid or stdio I/O fails.
pub fn run_mcp(args: &McpArgs) -> Result<(), CliError> {
    if !args.stdio {
        return Err(CliError::InvalidArgument(
            "`kayo mcp` only supports `--stdio` transport".to_owned(),
        ));
    }
    if args.spec.is_none() && args.grammar.is_some() {
        return Err(CliError::InvalidArgument(
            "`--grammar <Name>` requires `--spec <spec>`".to_owned(),
        ));
    }
    let stdout = io::stdout();
    let mut reader = BufReader::new(io::stdin());
    let mut writer = stdout.lock();
    serve_mcp_loop(&mut reader, &mut writer, args)
}

/// Runs the synchronous, document-stateless MCP JSON-RPC 2.0 loop over `reader` and `writer`.
///
/// Accepts both newline-delimited JSON and `Content-Length`-framed JSON-RPC messages and writes
/// newline-delimited JSON-RPC 2.0 responses.
///
/// # Errors
/// Returns [`CliError`] on underlying reader or writer I/O failures.
pub fn serve_mcp_loop<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
    args: &McpArgs,
) -> Result<(), CliError> {
    let mut session = McpSession {
        args,
        pinned_digest: None,
    };

    loop {
        match read_mcp_message(reader)? {
            ReadOutcome::Eof => break,
            ReadOutcome::ParseError(detail) => {
                let err = RpcError::new(JSONRPC_PARSE_ERROR, format!("parse error: {detail}"));
                write_mcp_message(writer, &err.into_response(&Value::Null))?;
            }
            ReadOutcome::Message(msg) => {
                if let Some(resp) = session.handle_message(&msg) {
                    write_mcp_message(writer, &resp)?;
                }
            }
        }
    }

    Ok(())
}

struct RpcError {
    code: i64,
    message: String,
    data: Option<Value>,
}

impl RpcError {
    fn new(code: i64, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            data: None,
        }
    }

    fn invalid_params(message: impl Into<String>) -> Self {
        Self::new(JSONRPC_INVALID_PARAMS, message)
    }

    fn spec_drift(data: Value) -> Self {
        Self {
            code: MCP_SPEC_DRIFT_ERROR,
            message: SPEC_DRIFT_MESSAGE.to_owned(),
            data: Some(data),
        }
    }

    fn into_response(self, id: &Value) -> Value {
        let mut err_obj = JsonMap::new();
        err_obj.insert("code".to_owned(), Value::from(self.code));
        err_obj.insert("message".to_owned(), Value::String(self.message));
        if let Some(data) = self.data {
            err_obj.insert("data".to_owned(), data);
        }
        json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": Value::Object(err_obj),
        })
    }
}

struct McpSession<'a> {
    args: &'a McpArgs,
    pinned_digest: Option<String>,
}

impl McpSession<'_> {
    fn handle_message(&mut self, msg: &Value) -> Option<Value> {
        let id = msg.get("id").cloned();
        let Some(method) = msg.get("method").and_then(Value::as_str) else {
            return Some(
                RpcError::new(JSONRPC_INVALID_REQUEST, "missing JSON-RPC `method`")
                    .into_response(id.as_ref().unwrap_or(&Value::Null)),
            );
        };

        let req_id = id?;

        let params = msg.get("params");
        let outcome = match method {
            "initialize" => self.handle_initialize(params),
            "ping" => Ok(json!({})),
            "tools/list" => Ok(json!({ "tools": tool_schemas() })),
            "tools/call" => self.handle_tools_call(params),
            "shutdown" => Ok(Value::Null),
            _ => Err(RpcError::new(
                JSONRPC_METHOD_NOT_FOUND,
                format!("method not found: {method}"),
            )),
        };

        Some(match outcome {
            Ok(result) => json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": result,
            }),
            Err(err) => err.into_response(&req_id),
        })
    }

    fn handle_initialize(&mut self, params: Option<&Value>) -> Result<Value, RpcError> {
        let protocol_version = params
            .and_then(|p| p.get("protocolVersion"))
            .and_then(Value::as_str)
            .unwrap_or(MCP_PROTOCOL_VERSION);

        let mut server_info = json!({
            "name": "kayo-mcp",
            "version": env!("CARGO_PKG_VERSION"),
        });
        let mut meta = JsonMap::new();

        if let Some(spec_path) = self.args.spec.as_deref() {
            let digest = compute_spec_world1_digest(spec_path, self.args.grammar.as_deref())
                .map_err(|e| RpcError::new(JSONRPC_INTERNAL_ERROR, e.to_string()))?;
            if let Some(obj) = server_info.as_object_mut() {
                obj.insert("world1_digest".to_owned(), Value::String(digest.clone()));
            }
            meta.insert("world1_digest".to_owned(), Value::String(digest.clone()));
            self.pinned_digest = Some(digest);
        } else {
            self.pinned_digest = None;
        }

        Ok(json!({
            "protocolVersion": protocol_version,
            "capabilities": {
                "tools": { "listChanged": false }
            },
            "serverInfo": server_info,
            "_meta": Value::Object(meta),
        }))
    }

    fn handle_tools_call(&mut self, params: Option<&Value>) -> Result<Value, RpcError> {
        let params_obj = params
            .and_then(Value::as_object)
            .ok_or_else(|| RpcError::invalid_params("`tools/call` params must be a JSON object"))?;
        let name = params_obj
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| RpcError::invalid_params("`tools/call` requires string `name`"))?;
        let empty = JsonMap::new();
        let arguments = match params_obj.get("arguments") {
            None | Some(Value::Null) => &empty,
            Some(Value::Object(map)) => map,
            Some(_) => {
                return Err(RpcError::invalid_params(
                    "`tools/call` `arguments` must be a JSON object",
                ));
            }
        };

        self.verify_spec_pin(arguments)?;
        let inspect_args = self.build_inspect_args(name, arguments)?;

        match inspect_cmd::inspect_report_json(&inspect_args) {
            Ok((_clean, payload)) => {
                let text = serde_json::to_string(&payload)
                    .map_err(|e| RpcError::new(JSONRPC_INTERNAL_ERROR, e.to_string()))?;
                Ok(json!({
                    "content": [{ "type": "text", "text": text }],
                    "structuredContent": payload,
                    "isError": false,
                }))
            }
            Err(err) => Ok(json!({
                "content": [{ "type": "text", "text": err.to_string() }],
                "isError": true,
            })),
        }
    }

    fn verify_spec_pin(&mut self, arguments: &JsonMap<String, Value>) -> Result<(), RpcError> {
        let expected = opt_str(arguments, "expected_spec_digest")?;
        let allow_reload = opt_bool(arguments, "allow_reload")?.unwrap_or(false);

        let Some(spec_path) = self.args.spec.as_deref() else {
            if let Some(exp) = expected {
                return Err(RpcError::spec_drift(json!({
                    "pinned_digest": Value::Null,
                    "expected_spec_digest": exp,
                })));
            }
            return Ok(());
        };

        let current_digest = compute_spec_world1_digest(spec_path, self.args.grammar.as_deref())
            .map_err(|e| {
                RpcError::spec_drift(json!({
                    "pinned_digest": self.pinned_digest,
                    "error": e.to_string(),
                }))
            })?;

        let pinned = self
            .pinned_digest
            .get_or_insert_with(|| current_digest.clone())
            .clone();

        let drifted = current_digest != pinned;
        if drifted && !allow_reload {
            return Err(RpcError::spec_drift(json!({
                "pinned_digest": pinned,
                "current_digest": current_digest,
            })));
        }

        let effective = if drifted { &current_digest } else { &pinned };
        if let Some(exp) = expected
            && exp != effective
        {
            return Err(RpcError::spec_drift(json!({
                "pinned_digest": effective,
                "expected_spec_digest": exp,
            })));
        }

        if drifted && allow_reload {
            self.pinned_digest = Some(current_digest);
        }
        Ok(())
    }

    fn build_inspect_args(
        &self,
        tool: &str,
        arguments: &JsonMap<String, Value>,
    ) -> Result<InspectArgs, RpcError> {
        let spec = self.args.spec.clone();
        let grammar = self.args.grammar.clone();
        match tool {
            "kayo_capabilities" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?,
                capabilities: true,
                spec,
                grammar,
                ..InspectArgs::default()
            }),
            "kayo_inspect" => {
                let prove = opt_bool(arguments, "prove")?.unwrap_or(false);
                let bounded_rlimit = if prove {
                    Some(parse_bounded_rlimit(arguments)?)
                } else {
                    if arguments.contains_key("rlimit") {
                        let _ = parse_bounded_rlimit(arguments)?;
                    }
                    None
                };
                Ok(InspectArgs {
                    file: Some(req_path(arguments, "file")?),
                    diagnostics: opt_bool(arguments, "diagnostics")?.unwrap_or(false),
                    symbols: opt_bool(arguments, "symbols")?.unwrap_or(false),
                    at: opt_str(arguments, "at")?.map(str::to_owned),
                    blast_radius: opt_str(arguments, "blast_radius")?.map(str::to_owned),
                    prove,
                    rlimit: bounded_rlimit,
                    spec,
                    grammar,
                    ..InspectArgs::default()
                })
            }
            "kayo_symbol" => Ok(InspectArgs {
                file: Some(req_path(arguments, "file")?),
                symbol: Some(req_str(arguments, "symbol")?.to_owned()),
                spec,
                grammar,
                ..InspectArgs::default()
            }),
            "kayo_query" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?,
                query: Some(req_str(arguments, "query")?.to_owned()),
                spec,
                grammar,
                ..InspectArgs::default()
            }),
            "kayo_try_law" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?,
                try_law: Some(req_str(arguments, "law_expr")?.to_owned()),
                rlimit: Some(parse_bounded_rlimit(arguments)?),
                spec,
                grammar,
                ..InspectArgs::default()
            }),
            "kayo_diff_spec" => {
                let effective_spec = match (spec, opt_path(arguments, "new_spec")?) {
                    (Some(pinned), _) => Some(pinned),
                    (None, Some(candidate)) => Some(candidate),
                    (None, None) => None,
                };
                Ok(InspectArgs {
                    diff_spec: Some(req_path(arguments, "old_spec")?),
                    corpus: Some(req_path(arguments, "corpus")?),
                    spec: effective_spec,
                    grammar,
                    ..InspectArgs::default()
                })
            }
            _ => Err(RpcError::invalid_params(format!("unknown tool `{tool}`"))),
        }
    }
}

fn compute_spec_world1_digest(spec: &Path, grammar: Option<&str>) -> Result<String, CliError> {
    let loaded = inspect_cmd::load_spec_engine(spec, grammar)?;
    Ok(loaded.core.compute_world1_digest())
}

enum ReadOutcome {
    Eof,
    Message(Value),
    ParseError(String),
}

fn read_mcp_message<R: BufRead>(reader: &mut R) -> Result<ReadOutcome, CliError> {
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            return Ok(ReadOutcome::Eof);
        }
        if !line.trim().is_empty() {
            break;
        }
    }

    let trimmed = line.trim();
    if trimmed.starts_with('{') || trimmed.starts_with('[') {
        return Ok(match serde_json::from_str::<Value>(trimmed) {
            Ok(val) => ReadOutcome::Message(val),
            Err(err) => ReadOutcome::ParseError(err.to_string()),
        });
    }

    let mut content_length = match parse_header_line(trimmed) {
        HeaderLine::ContentLength(len) => Some(len),
        HeaderLine::Other => None,
        HeaderLine::Invalid => {
            return Ok(ReadOutcome::ParseError(
                "expected JSON object or Content-Length header".to_owned(),
            ));
        }
    };

    loop {
        line.clear();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            return Ok(ReadOutcome::Eof);
        }
        let hdr = line.trim();
        if hdr.is_empty() {
            break;
        }
        if let HeaderLine::ContentLength(len) = parse_header_line(hdr) {
            content_length = Some(len);
        }
    }

    let Some(len) = content_length else {
        return Ok(ReadOutcome::ParseError(
            "missing Content-Length header".to_owned(),
        ));
    };

    let mut body = vec![0_u8; len];
    reader.read_exact(&mut body)?;
    Ok(match serde_json::from_slice::<Value>(&body) {
        Ok(val) => ReadOutcome::Message(val),
        Err(err) => ReadOutcome::ParseError(err.to_string()),
    })
}

enum HeaderLine {
    ContentLength(usize),
    Other,
    Invalid,
}

fn parse_header_line(line: &str) -> HeaderLine {
    let Some((name, val)) = line.split_once(':') else {
        return HeaderLine::Invalid;
    };
    if name.trim().eq_ignore_ascii_case("content-length") {
        val.trim()
            .parse::<usize>()
            .map_or(HeaderLine::Invalid, HeaderLine::ContentLength)
    } else {
        HeaderLine::Other
    }
}

fn write_mcp_message<W: Write>(writer: &mut W, msg: &Value) -> Result<(), CliError> {
    let encoded = serde_json::to_string(msg)?;
    writer.write_all(encoded.as_bytes())?;
    writer.write_all(b"\n")?;
    writer.flush()?;
    Ok(())
}

fn req_str<'a>(map: &'a JsonMap<String, Value>, key: &str) -> Result<&'a str, RpcError> {
    map.get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| RpcError::invalid_params(format!("missing required string argument `{key}`")))
}

fn opt_str<'a>(map: &'a JsonMap<String, Value>, key: &str) -> Result<Option<&'a str>, RpcError> {
    match map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => Ok(Some(s.as_str())),
        Some(_) => Err(RpcError::invalid_params(format!(
            "argument `{key}` must be a string"
        ))),
    }
}

fn opt_bool(map: &JsonMap<String, Value>, key: &str) -> Result<Option<bool>, RpcError> {
    match map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Bool(b)) => Ok(Some(*b)),
        Some(_) => Err(RpcError::invalid_params(format!(
            "argument `{key}` must be a boolean"
        ))),
    }
}

fn req_path(map: &JsonMap<String, Value>, key: &str) -> Result<PathBuf, RpcError> {
    Ok(PathBuf::from(req_str(map, key)?))
}

fn opt_path(map: &JsonMap<String, Value>, key: &str) -> Result<Option<PathBuf>, RpcError> {
    Ok(opt_str(map, key)?.map(PathBuf::from))
}

fn parse_bounded_rlimit(map: &JsonMap<String, Value>) -> Result<u32, RpcError> {
    match map.get("rlimit") {
        None | Some(Value::Null) => Ok(TRY_LAW_DEFAULT_RLIMIT),
        Some(Value::Number(n)) => {
            let raw = n
                .as_u64()
                .ok_or_else(|| RpcError::invalid_params("`rlimit` must be a positive integer"))?;
            if raw == 0 {
                return Err(RpcError::invalid_params("`rlimit` must be >= 1"));
            }
            let capped = raw.min(u64::from(TRY_LAW_MAX_RLIMIT));
            Ok(u32::try_from(capped).unwrap_or(TRY_LAW_MAX_RLIMIT))
        }
        Some(_) => Err(RpcError::invalid_params(
            "`rlimit` must be a positive integer",
        )),
    }
}

fn tool_def(name: &str, description: &str, props: &[(&str, Value)], required: &[&str]) -> Value {
    let mut properties = JsonMap::new();
    for (k, v) in props {
        properties.insert((*k).to_owned(), v.clone());
    }
    properties.insert(
        "expected_spec_digest".to_owned(),
        json!({
            "type": "string",
            "description": "Optional expected BLAKE3 world1_digest for --spec; rejects with -32001 on mismatch."
        }),
    );
    properties.insert(
        "allow_reload".to_owned(),
        json!({
            "type": "boolean",
            "description": "Set true to acknowledge on-disk --spec drift and re-pin the new world1_digest."
        }),
    );

    let mut schema = JsonMap::new();
    schema.insert("type".to_owned(), json!("object"));
    schema.insert("properties".to_owned(), Value::Object(properties));
    if !required.is_empty() {
        schema.insert("required".to_owned(), json!(required));
    }
    schema.insert("additionalProperties".to_owned(), json!(false));

    json!({
        "name": name,
        "description": description,
        "inputSchema": Value::Object(schema),
    })
}

fn rlimit_schema() -> Value {
    json!({
        "type": "integer",
        "minimum": 1,
        "maximum": TRY_LAW_MAX_RLIMIT,
        "description": "Bounded Z3 solver resource limit (default 500000, max 5000000)."
    })
}

fn str_prop(description: &str) -> Value {
    json!({ "type": "string", "description": description })
}

fn bool_prop(description: &str) -> Value {
    json!({ "type": "boolean", "description": description })
}

fn tool_schemas() -> Value {
    Value::Array(vec![
        tool_def(
            "kayo_capabilities",
            "Return static IdeCapabilities JSON for the configured --spec or built-in .kayo engine.",
            &[("file", str_prop("Optional .kayo file when --spec is not configured."))],
            &[],
        ),
        tool_def(
            "kayo_inspect",
            "Inspect a source file for diagnostics, symbols, cursor hover/definition, blast radius, or bounded Z3 law proofs.",
            &[
                ("file", str_prop("Target .kayo or user-DSL source file path.")),
                ("diagnostics", bool_prop("Include live diagnostics.")),
                ("symbols", bool_prop("Include outline symbols.")),
                ("at", str_prop("Optional 1-based cursor position LINE:COL for hover and go-to-definition.")),
                ("blast_radius", str_prop("Declaration name for DefDigest {I, S, T} and reverse_cone blast radius.")),
                ("prove", bool_prop("Run Z3 law proofs under a bounded rlimit.")),
                ("rlimit", rlimit_schema()),
            ],
            &["file"],
        ),
        tool_def(
            "kayo_symbol",
            "Resolve a symbol by name to matching declarations, definition, references, and hover without LINE:COL.",
            &[
                ("file", str_prop("Target .kayo or user-DSL source file path.")),
                ("symbol", str_prop("Symbol name to inspect.")),
            ],
            &["file", "symbol"],
        ),
        tool_def(
            "kayo_query",
            "Evaluate a 1-shot World-2 query or pure function expression and return structured JSON.",
            &[
                ("file", str_prop("Optional target .kayo or user-DSL source file providing implicit query input.")),
                ("query", str_prop("World-2 query expression or callable name to evaluate.")),
            ],
            &["query"],
        ),
        tool_def(
            "kayo_try_law",
            "Probe an ad-hoc law expression or declaration via bounded-rlimit Z3 SMT against a file or pinned --spec.",
            &[
                ("file", str_prop("Optional .kayo or user-DSL source file (required when --spec is not configured).")),
                ("law_expr", str_prop("Ad-hoc law expression or declaration to discharge via Z3.")),
                ("rlimit", rlimit_schema()),
            ],
            &["law_expr"],
        ),
        tool_def(
            "kayo_diff_spec",
            "Diff an older baseline specification against the pinned --spec across every file in a corpus.",
            &[
                ("old_spec", str_prop("Baseline .kayo specification or kayo.toml path.")),
                ("corpus", str_prop("Corpus file or directory path to inspect.")),
                ("new_spec", str_prop("Candidate specification path (used only when server --spec is not set).")),
            ],
            &["old_spec", "corpus"],
        ),
    ])
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use super::*;

    fn run_session(input: &str, args: &McpArgs) -> Vec<Value> {
        let mut reader = Cursor::new(input.as_bytes());
        let mut out = Vec::new();
        serve_mcp_loop(&mut reader, &mut out, args).expect("serve_mcp_loop");
        String::from_utf8(out)
            .expect("utf8 output")
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).expect("valid json response"))
            .collect()
    }

    #[test]
    fn accepts_newline_and_content_length_framing_and_ignores_notifications() {
        let init = json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}});
        let notif = json!({"jsonrpc": "2.0", "method": "notifications/initialized"});
        let ping_body =
            serde_json::to_string(&json!({"jsonrpc": "2.0", "id": 2, "method": "ping"}))
                .expect("encode ping");
        let list = json!({"jsonrpc": "2.0", "id": 3, "method": "tools/list"});

        let wire = format!(
            "{init}\n{notif}\nContent-Length: {}\r\n\r\n{ping_body}{list}\n",
            ping_body.len()
        );
        let responses = run_session(&wire, &McpArgs::default());
        assert_eq!(responses.len(), 3, "{responses:?}");
        assert_eq!(responses[0]["id"], 1);
        assert_eq!(responses[0]["result"]["serverInfo"]["name"], "kayo-mcp");
        assert_eq!(responses[1]["id"], 2);
        assert_eq!(responses[1]["result"], json!({}));
        assert_eq!(responses[2]["id"], 3);
        let names: Vec<&str> = responses[2]["result"]["tools"]
            .as_array()
            .expect("tools array")
            .iter()
            .map(|t| t["name"].as_str().expect("tool name"))
            .collect();
        assert_eq!(
            names,
            vec![
                "kayo_capabilities",
                "kayo_inspect",
                "kayo_symbol",
                "kayo_query",
                "kayo_try_law",
                "kayo_diff_spec",
            ]
        );
    }

    #[test]
    fn enforces_bounded_rlimit_and_rejects_unknown_methods_and_invalid_rlimit() {
        let mut args = JsonMap::new();
        assert_eq!(parse_bounded_rlimit(&args).ok(), Some(TRY_LAW_DEFAULT_RLIMIT));

        args.insert("rlimit".to_owned(), json!(999_999_999));
        assert_eq!(parse_bounded_rlimit(&args).ok(), Some(TRY_LAW_MAX_RLIMIT));

        args.insert("rlimit".to_owned(), json!(0));
        assert!(parse_bounded_rlimit(&args).is_err());

        args.insert("rlimit".to_owned(), json!(-5));
        assert!(parse_bounded_rlimit(&args).is_err());

        let wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "resources/list"}),
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {"name": "kayo_try_law", "arguments": {"law_expr": "true", "rlimit": 0}}
            }),
        );
        let responses = run_session(&wire, &McpArgs::default());
        assert_eq!(responses.len(), 2);
        assert_eq!(responses[0]["error"]["code"], JSONRPC_METHOD_NOT_FOUND);
        assert_eq!(responses[1]["error"]["code"], JSONRPC_INVALID_PARAMS);
    }
}
