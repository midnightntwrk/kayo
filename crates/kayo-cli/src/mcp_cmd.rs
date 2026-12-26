#![forbid(unsafe_code)]
//! Slim synchronous, document-stateless JSON-RPC 2.0 `kayo mcp --stdio` server backed by
//! `kayo inspect`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use clap::Args;
use kayo_dsl::lang::core_eval::NormativeLimits;
use kayo_dsl::lang::core_ir::{CoreProgram, IfaceKind, TypeExpr};
use kayo_dsl::lang::manifest::KayoManifest;
use kayo_dsl::lang::tool_contract::{EffectContractId, ToolRuleInfo, extract_tool_handlers};
use kayo_dsl::lang::{LoadMode, load_and_elaborate_with_mode_confined};
use kayo_lang_verify::lang::prove::{TRY_LAW_DEFAULT_RLIMIT, TRY_LAW_MAX_RLIMIT};
use kayo_lang_verify::lang::tool_provider::{
    ToolSandbox, WasmToolLimits, call_tool_rule_with_wasm_limits,
};
use kayo_lang_verify::lang::tool_registry::DiscoveredToolHandler;
use serde_json::{Map as JsonMap, Value, json};

use crate::CliError;
use crate::inspect_cmd::{
    self, InspectArgs, LoadedSpecEngine, check_path_confined, collect_dep_manifest_bytes_confined,
    collect_tool_sources_confined, load_spec_engine_with_options_confined, read_bounded_bytes,
};
use crate::lsp_cmd::{IdeSandbox, read_bounded_line, validate_ide_sandbox};

const BUILTIN_IDE_EFFECTS: &[&str] = &[
    "IdeCore",
    "IdeHoverProvider",
    "IdeFormatProvider",
    "DebugView",
    "DebugResugar",
    "DebugMoldableView",
    "DebugMultiverse",
];
const MAX_MCP_TOOL_NAME_LEN: usize = 64;

const SUPPORTED_MCP_PROTOCOL_VERSIONS: &[&str] = &[
    "2025-11-25",
    "2025-06-18",
    "2025-03-26",
    "2024-11-05",
];
const DEFAULT_MCP_PROTOCOL_VERSION: &str = "2025-11-25";
const STRUCTURED_CONTENT_MIN_VERSION: &str = "2025-06-18";

const JSONRPC_PARSE_ERROR: i64 = -32700;
const JSONRPC_INVALID_REQUEST: i64 = -32600;
const JSONRPC_METHOD_NOT_FOUND: i64 = -32601;
const JSONRPC_INVALID_PARAMS: i64 = -32602;
const JSONRPC_INTERNAL_ERROR: i64 = -32603;
const MCP_SPEC_DRIFT_ERROR: i64 = -32001;
const MCP_SERVER_NOT_INITIALIZED: i64 = -32002;
const SPEC_DRIFT_MESSAGE: &str = "spec digest mismatch or drift detected";
/// Maximum MCP wire frame body or line length (64 MiB).
const MAX_MCP_FRAME_BYTES: usize = 64 * 1024 * 1024;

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
    /// Explicit `[tools]` `IdeCore` handler name (`<Handler>` or `<tool>::<Handler>`) when `--spec` exports multiple `IdeCore` handlers.
    #[arg(long)]
    pub handler: Option<String>,
    /// Semantic provider sandbox backend (`native`, `core`, or `wasm`).
    #[arg(long, value_enum, default_value_t = IdeSandbox::Native)]
    pub sandbox: IdeSandbox,
    /// Optional per-call Wasmtime fuel ceiling when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_fuel: Option<u64>,
    /// Optional per-call Wasmtime linear-memory cap in bytes when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_max_memory_bytes: Option<usize>,
    /// Optional canonicalized workspace root confining all `file`, `corpus`, and spec paths.
    #[arg(long)]
    pub workspace_root: Option<PathBuf>,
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
    if args.spec.is_none() && args.handler.is_some() {
        return Err(CliError::InvalidArgument(
            "`--handler <Name>` requires `--spec <spec>`".to_owned(),
        ));
    }
    validate_ide_sandbox(args.sandbox)?;
    if let Some(root) = args.workspace_root.as_deref()
        && !root.is_dir()
    {
        return Err(CliError::InvalidArgument(format!(
            "`--workspace-root` `{}` is not an existing directory",
            root.display()
        )));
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
    let workspace_root = args
        .workspace_root
        .as_deref()
        .map(|root| fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf()));
    let pinned_spec_confined_root = workspace_root.as_ref().and_then(|canon_root| {
        let spec = args.spec.as_deref()?;
        let norm_abs_spec = std::path::absolute(spec).ok().map(|p| normalize_lexical(&p));
        let norm_abs_raw_root = args
            .workspace_root
            .as_deref()
            .and_then(|r| std::path::absolute(r).ok())
            .map(|p| normalize_lexical(&p));
        let canon_spec = fs::canonicalize(spec).ok();
        let canon_parent = spec.parent().and_then(|p| fs::canonicalize(p).ok());
        let inside = norm_abs_spec
            .as_deref()
            .is_some_and(|p| p.starts_with(canon_root))
            || norm_abs_spec
                .as_deref()
                .zip(norm_abs_raw_root.as_deref())
                .is_some_and(|(p, r)| p.starts_with(r))
            || canon_spec
                .as_deref()
                .is_some_and(|c| c.starts_with(canon_root))
            || canon_parent
                .as_deref()
                .is_some_and(|p| p.starts_with(canon_root));
        inside.then(|| canon_root.clone())
    });

    let mut session = McpSession {
        args,
        workspace_root,
        pinned_spec_confined_root,
        initialized: false,
        protocol_version: DEFAULT_MCP_PROTOCOL_VERSION,
        pinned_digest: None,
        loaded_spec: None,
        custom_tools: Vec::new(),
        custom_tool_files: WatchedToolFiles::default(),
        pending_notifications: Vec::new(),
    };

    loop {
        match read_mcp_message(reader)? {
            ReadOutcome::Eof => break,
            ReadOutcome::ParseError(detail) => {
                let err = RpcError::new(JSONRPC_PARSE_ERROR, format!("parse error: {detail}"));
                write_mcp_message(writer, &err.into_response(&Value::Null))?;
            }
            ReadOutcome::OversizedFrame(detail) => {
                let err = RpcError::new(JSONRPC_INVALID_REQUEST, detail);
                write_mcp_message(writer, &err.into_response(&Value::Null))?;
                break;
            }
            ReadOutcome::Message(msg) => {
                if let Some(resp) = session.handle_message(&msg) {
                    write_mcp_message(writer, &resp)?;
                }
                for notif in session.drain_notifications() {
                    write_mcp_message(writer, &notif)?;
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

#[derive(Default)]
struct WatchedToolFiles {
    files: BTreeMap<PathBuf, [u8; 32]>,
    absent_manifests: BTreeSet<PathBuf>,
}

impl WatchedToolFiles {
    fn clear(&mut self) {
        self.files.clear();
        self.absent_manifests.clear();
    }
}

struct PinnedSpecBundle {
    loaded: LoadedSpecEngine,
    custom_tools: Vec<DynamicMcpTool>,
    custom_tool_files: WatchedToolFiles,
    spec_digest: String,
}

struct DynamicMcpTool {
    mcp_name: String,
    schema: Value,
    handler: DiscoveredToolHandler,
    rule_name: String,
    params: Vec<(String, bool)>,
    stateless: bool,
}

struct McpSession<'a> {
    args: &'a McpArgs,
    workspace_root: Option<PathBuf>,
    pinned_spec_confined_root: Option<PathBuf>,
    initialized: bool,
    protocol_version: &'static str,
    pinned_digest: Option<String>,
    loaded_spec: Option<LoadedSpecEngine>,
    custom_tools: Vec<DynamicMcpTool>,
    custom_tool_files: WatchedToolFiles,
    pending_notifications: Vec<Value>,
}

impl McpSession<'_> {
    fn drain_notifications(&mut self) -> Vec<Value> {
        std::mem::take(&mut self.pending_notifications)
    }
    fn handle_message(&mut self, msg: &Value) -> Option<Value> {
        if let Value::Array(items) = msg {
            if self.initialized && self.protocol_version >= STRUCTURED_CONTENT_MIN_VERSION {
                return Some(
                    RpcError::new(
                        JSONRPC_INVALID_REQUEST,
                        format!(
                            "JSON-RPC batch requests are not supported in MCP {}",
                            self.protocol_version
                        ),
                    )
                    .into_response(&Value::Null),
                );
            }
            if items.is_empty() {
                return Some(
                    RpcError::new(JSONRPC_INVALID_REQUEST, "empty JSON-RPC batch")
                        .into_response(&Value::Null),
                );
            }
            let responses: Vec<Value> = items
                .iter()
                .filter_map(|item| self.handle_single_message(item))
                .collect();
            return (!responses.is_empty()).then_some(Value::Array(responses));
        }
        self.handle_single_message(msg)
    }

    fn handle_single_message(&mut self, msg: &Value) -> Option<Value> {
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
            "tools/list" => Ok(json!({ "tools": self.list_tool_schemas() })),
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

    fn list_tool_schemas(&self) -> Value {
        let mut tools = match tool_schemas() {
            Value::Array(items) => items,
            _ => Vec::new(),
        };
        for dyn_tool in &self.custom_tools {
            tools.push(dyn_tool.schema.clone());
        }
        Value::Array(tools)
    }

    fn load_pinned_spec_bundle(
        &self,
        spec_path: &Path,
        is_reload: bool,
    ) -> Result<PinnedSpecBundle, RpcError> {
        let map_err = |e: CliError| {
            let msg = e.to_string();
            if msg.contains("escapes configured `--workspace-root`") {
                RpcError::invalid_params(msg)
            } else if is_reload {
                RpcError::spec_drift(json!({
                    "pinned_digest": self.pinned_digest,
                    "error": msg,
                }))
            } else {
                RpcError::new(JSONRPC_INTERNAL_ERROR, msg)
            }
        };
        let loaded = load_spec_engine_with_options_confined(
            spec_path,
            self.args.grammar.as_deref(),
            self.args.handler.as_deref(),
            self.args.sandbox,
            self.args.wasm_fuel,
            self.args.wasm_max_memory_bytes,
            self.pinned_spec_confined_root.as_deref(),
        )
        .map_err(map_err)?;
        let (custom_tools, custom_tool_files) =
            discover_custom_mcp_tools_confined(spec_path, self.pinned_spec_confined_root.as_deref())
                .map_err(map_err)?;
        let spec_digest = compute_effective_spec_digest(
            &loaded.fingerprint.spec_digest,
            &custom_tools,
            &custom_tool_files,
        );
        Ok(PinnedSpecBundle {
            loaded,
            custom_tools,
            custom_tool_files,
            spec_digest,
        })
    }

    fn handle_initialize(&mut self, params: Option<&Value>) -> Result<Value, RpcError> {
        let requested_version = params
            .and_then(|p| p.get("protocolVersion"))
            .and_then(Value::as_str);

        let mut meta = JsonMap::new();

        if let Some(spec_path) = self.args.spec.as_deref() {
            let bundle = self.load_pinned_spec_bundle(spec_path, false)?;
            let world1_digest = bundle.loaded.fingerprint.world1_digest.clone();
            meta.insert(
                "spec_digest".to_owned(),
                Value::String(bundle.spec_digest.clone()),
            );
            meta.insert("world1_digest".to_owned(), Value::String(world1_digest));
            self.pinned_digest = Some(bundle.spec_digest);
            self.loaded_spec = Some(bundle.loaded);
            self.custom_tools = bundle.custom_tools;
            self.custom_tool_files = bundle.custom_tool_files;
        } else {
            self.pinned_digest = None;
            self.loaded_spec = None;
            self.custom_tools.clear();
            self.custom_tool_files.clear();
        }

        self.protocol_version = negotiate_protocol_version(requested_version);
        self.initialized = true;

        Ok(json!({
            "protocolVersion": self.protocol_version,
            "capabilities": {
                "tools": { "listChanged": true }
            },
            "serverInfo": {
                "name": "kayo-mcp",
                "version": env!("CARGO_PKG_VERSION"),
            },
            "_meta": Value::Object(meta),
        }))
    }

    fn format_tool_ok(&self, payload: Value) -> Result<Value, RpcError> {
        let text = serde_json::to_string(&payload)
            .map_err(|e| RpcError::new(JSONRPC_INTERNAL_ERROR, e.to_string()))?;
        let mut result = JsonMap::new();
        result.insert(
            "content".to_owned(),
            json!([{ "type": "text", "text": text }]),
        );
        if self.protocol_version >= STRUCTURED_CONTENT_MIN_VERSION {
            result.insert("structuredContent".to_owned(), payload);
        }
        result.insert("isError".to_owned(), Value::Bool(false));
        if let Some(digest) = &self.pinned_digest {
            result.insert("_meta".to_owned(), json!({ "spec_digest": digest }));
        }
        Ok(Value::Object(result))
    }

    fn handle_tools_call(&mut self, params: Option<&Value>) -> Result<Value, RpcError> {
        if !self.initialized {
            return Err(RpcError::new(
                MCP_SERVER_NOT_INITIALIZED,
                "server not initialized: call `initialize` before `tools/call`",
            ));
        }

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

        if is_builtin_mcp_tool(name) {
            validate_tool_arguments(name, arguments)?;
            self.verify_spec_pin(arguments)?;
            let inspect_args = self.build_inspect_args(name, arguments)?;
            if let Some(loaded) = self.loaded_spec.as_mut() {
                loaded
                    .reset_stateful_engine()
                    .map_err(|e| RpcError::new(JSONRPC_INTERNAL_ERROR, e.to_string()))?;
            }

            return match inspect_cmd::inspect_report_json_with_loaded(
                &inspect_args,
                self.loaded_spec.as_mut(),
            ) {
                Ok((_clean, payload)) => self.format_tool_ok(payload),
                Err(err) => {
                    let text = err.to_string();
                    if text.contains("escapes configured `--workspace-root`") {
                        return Err(RpcError::invalid_params(text));
                    }
                    Ok(json!({
                        "content": [{ "type": "text", "text": text }],
                        "isError": true,
                    }))
                }
            };
        }

        self.verify_spec_pin(arguments)?;
        self.call_dynamic_tool(name, arguments)
    }

    fn call_dynamic_tool(
        &self,
        name: &str,
        arguments: &JsonMap<String, Value>,
    ) -> Result<Value, RpcError> {
        let Some(dyn_tool) = self.custom_tools.iter().find(|t| t.mcp_name == name) else {
            return Err(RpcError::invalid_params(format!("unknown tool `{name}`")));
        };

        for key in arguments.keys() {
            let k = key.as_str();
            if k == "expected_spec_digest" || k == "allow_reload" {
                continue;
            }
            if k == "tapes" && !dyn_tool.stateless {
                continue;
            }
            if !dyn_tool.params.iter().any(|(pname, _)| pname == k) {
                return Err(RpcError::invalid_params(format!(
                    "unknown argument `{key}` for tool `{name}`"
                )));
            }
        }

        let mut positional = Vec::with_capacity(dyn_tool.params.len());
        for (pname, is_optional) in &dyn_tool.params {
            if let Some(val) = arguments.get(pname) {
                positional.push(val.clone());
            } else if *is_optional {
                positional.push(Value::Null);
            } else {
                return Err(RpcError::invalid_params(format!(
                    "missing required argument `{pname}` for tool `{name}`"
                )));
            }
        }

        let tapes_val = if dyn_tool.stateless {
            None
        } else {
            match arguments.get("tapes") {
                None | Some(Value::Null) => None,
                Some(v @ Value::Object(_)) => Some(v),
                Some(_) => {
                    return Err(RpcError::invalid_params(
                        "argument `tapes` must be a JSON object",
                    ));
                }
            }
        };

        let tool_sandbox = match self.args.sandbox {
            IdeSandbox::Core => ToolSandbox::Core,
            IdeSandbox::Wasm => ToolSandbox::Wasm,
            IdeSandbox::Native => ToolSandbox::Auto,
        };

        let wasm_limits = (self.args.wasm_fuel.is_some()
            || self.args.wasm_max_memory_bytes.is_some())
        .then_some(WasmToolLimits {
            fuel: self.args.wasm_fuel,
            max_memory_bytes: self.args.wasm_max_memory_bytes,
        });

        match call_tool_rule_with_wasm_limits(
            &dyn_tool.handler,
            &dyn_tool.rule_name,
            &Value::Array(positional),
            tapes_val,
            tool_sandbox,
            NormativeLimits::DEFAULT,
            wasm_limits,
        ) {
            Ok(outcome) => {
                let mut payload = JsonMap::new();
                payload.insert(
                    "tool".to_owned(),
                    Value::String(dyn_tool.handler.info.tool.clone()),
                );
                payload.insert(
                    "handler".to_owned(),
                    Value::String(dyn_tool.handler.info.handler.clone()),
                );
                payload.insert("rule".to_owned(), Value::String(dyn_tool.rule_name.clone()));
                payload.insert("backend".to_owned(), Value::String(outcome.backend));
                payload.insert("result".to_owned(), outcome.result);
                if let Some(next_tapes) = outcome.next_tapes {
                    payload.insert("next_tapes".to_owned(), next_tapes);
                }
                self.format_tool_ok(Value::Object(payload))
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

        // Fast single-pass on-disk hash check against the cached LoadedSpecEngine fingerprint
        // and any discovered custom [tools] files.
        if let (Some(loaded), Some(pinned)) = (self.loaded_spec.as_ref(), self.pinned_digest.as_ref())
            && loaded.fingerprint.is_unchanged_on_disk()
            && custom_tool_files_unchanged(&self.custom_tool_files)
        {
            if let Some(exp) = expected
                && exp != pinned.as_str()
            {
                return Err(RpcError::spec_drift(json!({
                    "pinned_digest": pinned,
                    "expected_spec_digest": exp,
                })));
            }
            return Ok(());
        }

        // On-disk files changed (or engine not yet cached): reject unless allow_reload is true.
        if !allow_reload
            && let Some(pinned) = self.pinned_digest.as_deref()
        {
            return Err(RpcError::spec_drift(json!({
                "pinned_digest": pinned,
                "reason": "on-disk specification files changed since session pin",
            })));
        }

        let bundle = self.load_pinned_spec_bundle(spec_path, true)?;

        if let Some(exp) = expected
            && exp != bundle.spec_digest.as_str()
        {
            return Err(RpcError::spec_drift(json!({
                "pinned_digest": bundle.spec_digest,
                "expected_spec_digest": exp,
            })));
        }

        let tools_changed = self.custom_tools.len() != bundle.custom_tools.len()
            || self
                .custom_tools
                .iter()
                .zip(&bundle.custom_tools)
                .any(|(old, new)| old.mcp_name != new.mcp_name || old.schema != new.schema);

        self.pinned_digest = Some(bundle.spec_digest);
        self.loaded_spec = Some(bundle.loaded);
        self.custom_tools = bundle.custom_tools;
        self.custom_tool_files = bundle.custom_tool_files;
        if tools_changed {
            self.pending_notifications.push(json!({
                "jsonrpc": "2.0",
                "method": "notifications/tools/list_changed",
            }));
        }
        Ok(())
    }

    fn confine_path(&self, raw: PathBuf) -> Result<PathBuf, RpcError> {
        let Some(root) = self.workspace_root.as_deref() else {
            return Ok(raw);
        };
        let joined = if raw.is_absolute() {
            raw
        } else {
            root.join(&raw)
        };

        if let Ok(canon) = fs::canonicalize(&joined) {
            if canon.starts_with(root) {
                return Ok(canon);
            }
            return Err(RpcError::invalid_params(format!(
                "path `{}` escapes configured `--workspace-root`",
                joined.display()
            )));
        }

        // Target does not exist yet: normalize lexically and check nearest existing ancestor.
        let normalized = normalize_lexical(&joined);
        if !normalized.starts_with(root) {
            return Err(RpcError::invalid_params(format!(
                "path `{}` escapes configured `--workspace-root`",
                joined.display()
            )));
        }
        let mut cursor = normalized.as_path();
        while !cursor.exists() {
            let Some(parent) = cursor.parent() else {
                break;
            };
            cursor = parent;
        }
        if let Ok(canon_ancestor) = fs::canonicalize(cursor)
            && !canon_ancestor.starts_with(root)
        {
            return Err(RpcError::invalid_params(format!(
                "path `{}` escapes configured `--workspace-root` via symlink",
                joined.display()
            )));
        }
        Ok(normalized)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "maps all 6 MCP tools to confined InspectArgs with sandbox forwarding"
    )]
    fn build_inspect_args(
        &self,
        tool: &str,
        arguments: &JsonMap<String, Value>,
    ) -> Result<InspectArgs, RpcError> {
        let spec = self.args.spec.clone();
        let grammar = self.args.grammar.clone();
        let handler = self.args.handler.clone();
        let sandbox = self.args.sandbox;
        let wasm_fuel = self.args.wasm_fuel;
        let wasm_max_memory_bytes = self.args.wasm_max_memory_bytes;
        let workspace_root = self.workspace_root.clone();

        match tool {
            "kayo_capabilities" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?
                    .map(|p| self.confine_path(p))
                    .transpose()?,
                capabilities: true,
                spec,
                grammar,
                handler,
                sandbox,
                wasm_fuel,
                wasm_max_memory_bytes,
                workspace_root,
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
                    file: Some(self.confine_path(req_path(arguments, "file")?)?),
                    diagnostics: opt_bool(arguments, "diagnostics")?.unwrap_or(false),
                    symbols: opt_bool(arguments, "symbols")?.unwrap_or(false),
                    at: opt_str(arguments, "at")?.map(str::to_owned),
                    blast_radius: opt_str(arguments, "blast_radius")?.map(str::to_owned),
                    prove,
                    rlimit: bounded_rlimit,
                    spec,
                    grammar,
                    handler,
                    sandbox,
                    wasm_fuel,
                    wasm_max_memory_bytes,
                    workspace_root,
                    ..InspectArgs::default()
                })
            }
            "kayo_symbol" => Ok(InspectArgs {
                file: Some(self.confine_path(req_path(arguments, "file")?)?),
                symbol: Some(req_str(arguments, "symbol")?.to_owned()),
                spec,
                grammar,
                handler,
                sandbox,
                wasm_fuel,
                wasm_max_memory_bytes,
                workspace_root,
                ..InspectArgs::default()
            }),
            "kayo_query" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?
                    .map(|p| self.confine_path(p))
                    .transpose()?,
                query: Some(req_str(arguments, "query")?.to_owned()),
                spec,
                grammar,
                handler,
                sandbox,
                wasm_fuel,
                wasm_max_memory_bytes,
                workspace_root,
                ..InspectArgs::default()
            }),
            "kayo_try_law" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?
                    .map(|p| self.confine_path(p))
                    .transpose()?,
                try_law: Some(req_str(arguments, "law_expr")?.to_owned()),
                rlimit: Some(parse_bounded_rlimit(arguments)?),
                spec,
                grammar,
                handler,
                sandbox,
                wasm_fuel,
                wasm_max_memory_bytes,
                workspace_root,
                ..InspectArgs::default()
            }),
            "kayo_diff_spec" => {
                let candidate_new = opt_path(arguments, "new_spec")?
                    .map(|p| self.confine_path(p))
                    .transpose()?;
                let effective_spec = match (spec, candidate_new) {
                    (Some(pinned), Some(candidate)) => {
                        if !paths_refer_to_same_spec(&pinned, &candidate) {
                            return Err(RpcError::invalid_params(
                                "`new_spec` conflicts with server-pinned `--spec`",
                            ));
                        }
                        Some(pinned)
                    }
                    (Some(pinned), None) => Some(pinned),
                    (None, Some(candidate)) => Some(candidate),
                    (None, None) => None,
                };
                Ok(InspectArgs {
                    diff_spec: Some(self.confine_path(req_path(arguments, "old_spec")?)?),
                    corpus: Some(self.confine_path(req_path(arguments, "corpus")?)?),
                    spec: effective_spec,
                    grammar,
                    handler,
                    sandbox,
                    wasm_fuel,
                    wasm_max_memory_bytes,
                    workspace_root,
                    ..InspectArgs::default()
                })
            }
            _ => Err(RpcError::invalid_params(format!("unknown tool `{tool}`"))),
        }
    }
}

fn is_builtin_mcp_tool(tool: &str) -> bool {
    matches!(
        tool,
        "kayo_capabilities"
            | "kayo_inspect"
            | "kayo_symbol"
            | "kayo_query"
            | "kayo_try_law"
            | "kayo_diff_spec"
    )
}

fn sanitize_mcp_tool_name(raw: &str) -> String {
    raw.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn custom_tool_files_unchanged(watched: &WatchedToolFiles) -> bool {
    for (path, expected) in &watched.files {
        let Ok(bytes) = fs::read(path) else {
            return false;
        };
        if blake3::hash(&bytes).as_bytes() != expected {
            return false;
        }
    }
    for path in &watched.absent_manifests {
        if path.exists() {
            return false;
        }
    }
    true
}

fn compute_effective_spec_digest(
    base_digest: &str,
    custom_tools: &[DynamicMcpTool],
    custom_tool_files: &WatchedToolFiles,
) -> String {
    if custom_tools.is_empty() && custom_tool_files.files.is_empty() {
        return base_digest.to_owned();
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-mcp:spec-with-custom-tools:v1\0");
    hasher.update(base_digest.as_bytes());
    hasher.update(&(custom_tool_files.files.len() as u64).to_le_bytes());
    for hash in custom_tool_files.files.values() {
        hasher.update(hash);
    }
    for t in custom_tools {
        hasher.update(b"\0");
        hasher.update(t.mcp_name.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

fn cap_mcp_tool_name(
    cand: &str,
    force_suffix: bool,
    tool: &str,
    handler: &str,
    rule: &str,
) -> String {
    if !force_suffix && cand.len() <= MAX_MCP_TOOL_NAME_LEN {
        return cand.to_owned();
    }
    let suffix = disambiguation_suffix(tool, handler, rule);
    let max_prefix = MAX_MCP_TOOL_NAME_LEN - 2 - suffix.len();
    let raw_prefix = if cand.len() > max_prefix {
        cand[..max_prefix].trim_end_matches('_')
    } else {
        cand
    };
    let prefix = if raw_prefix.is_empty() {
        "tool"
    } else {
        raw_prefix
    };
    format!("{prefix}__{suffix}")
}

fn disambiguation_suffix(tool: &str, handler: &str, rule: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-mcp:tool-disambig:v1\0");
    hasher.update(tool.as_bytes());
    hasher.update(b"\0");
    hasher.update(handler.as_bytes());
    hasher.update(b"\0");
    hasher.update(rule.as_bytes());
    let hex = hasher.finalize().to_hex();
    hex[..8].to_owned()
}

fn type_expr_to_json_schema(
    core: &CoreProgram,
    ty: &TypeExpr,
    type_label: Option<&str>,
    visiting: &mut BTreeSet<String>,
) -> Value {
    let mut schema = match ty {
        TypeExpr::Unit => json!({ "type": "null" }),
        TypeExpr::Bool => json!({ "type": "boolean" }),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 => {
            json!({ "type": "integer", "minimum": 0 })
        }
        TypeExpr::I64 | TypeExpr::Int => json!({ "type": "integer" }),
        TypeExpr::U256 => json!({ "type": ["integer", "string"] }),
        TypeExpr::F32 | TypeExpr::F64 => json!({ "type": "number" }),
        TypeExpr::Str => json!({ "type": "string" }),
        TypeExpr::Bytes => json!({
            "type": "array",
            "items": { "type": "integer", "minimum": 0, "maximum": 255 }
        }),
        TypeExpr::Option(inner) => {
            let inner_schema = type_expr_to_json_schema(core, inner, None, visiting);
            json!({ "anyOf": [inner_schema, { "type": "null" }] })
        }
        TypeExpr::List(inner) | TypeExpr::Set(inner) | TypeExpr::Trace(inner) => {
            let item_schema = type_expr_to_json_schema(core, inner, None, visiting);
            json!({ "type": "array", "items": item_schema })
        }
        TypeExpr::Tuple(_, _, _) => json!({ "type": "array" }),
        TypeExpr::Map(k, v) => {
            let val_schema = type_expr_to_json_schema(core, v, None, visiting);
            if matches!(k.as_ref(), TypeExpr::Str) {
                json!({ "type": "object", "additionalProperties": val_schema })
            } else {
                json!({ "type": "array" })
            }
        }
        TypeExpr::Named(name, _) => {
            if let Some(st) = core.structs.iter().find(|s| s.name == *name)
                && visiting.insert(st.name.clone())
            {
                let mut props = JsonMap::new();
                for f in &st.fields {
                    props.insert(
                        f.name.clone(),
                        type_expr_to_json_schema(core, &f.ty, None, visiting),
                    );
                }
                visiting.remove(&st.name);
                json!({ "type": "object", "properties": Value::Object(props) })
            } else {
                json!({})
            }
        }
        TypeExpr::Result(_, _)
        | TypeExpr::Pool(_)
        | TypeExpr::ConstNat(_)
        | TypeExpr::MachineStates(_, _) => json!({}),
    };
    if let Some(label) = type_label
        && let Some(obj) = schema.as_object_mut()
    {
        obj.insert(
            "description".to_owned(),
            Value::String(format!("Kayo parameter of type `{label}`.")),
        );
    }
    schema
}

fn build_dynamic_tool_schema(
    mcp_name: &str,
    source_handler_name: &str,
    core: &CoreProgram,
    rule: &ToolRuleInfo,
    custom_effects: &[&EffectContractId],
    stateless: bool,
    handler_name: &str,
) -> (Value, Vec<(String, bool)>) {
    let rule_decl = core
        .machines
        .iter()
        .find(|m| m.name == handler_name)
        .and_then(|m| {
            m.rules
                .iter()
                .find(|r| r.name == rule.name && r.else_of.is_none() && !r.is_autonomous())
        });
    let typed_params: Vec<(&str, &TypeExpr)> = rule_decl.map_or_else(Vec::new, |rd| {
        rd.input
            .iter()
            .chain(&rd.extra_inputs)
            .map(|(n, t)| (n.as_str(), t))
            .collect()
    });

    let mut prop_entries: Vec<(String, Value)> = Vec::with_capacity(rule.params.len() + 1);
    let mut required_names: Vec<String> = Vec::new();
    let mut param_meta: Vec<(String, bool)> = Vec::with_capacity(rule.params.len());

    for (idx, (pname, pty_str)) in rule.params.iter().enumerate() {
        let mut visiting = BTreeSet::new();
        let (schema, is_optional) = if let Some((_, ty)) = typed_params.get(idx) {
            (
                type_expr_to_json_schema(core, ty, Some(pty_str), &mut visiting),
                matches!(ty, TypeExpr::Option(_)),
            )
        } else {
            (
                json!({ "description": format!("Kayo parameter of type `{pty_str}`.") }),
                pty_str.starts_with("Option<"),
            )
        };
        if !is_optional {
            required_names.push(pname.clone());
        }
        param_meta.push((pname.clone(), is_optional));
        prop_entries.push((pname.clone(), schema));
    }

    if !stateless {
        prop_entries.push((
            "tapes".to_owned(),
            json!({
                "type": "object",
                "description": "Optional initial tape values for stateful handler execution."
            }),
        ));
    }

    let eff_desc = custom_effects
        .iter()
        .map(|e| {
            format!(
                "{}::{} (contract_digest: {})",
                e.package, e.effect, e.contract_digest
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let description = format!(
        "Invoke [tools] handler `{source_handler_name}::{}` -> `{}` implementing {eff_desc}.",
        rule.name, rule.ret_ty
    );

    let prop_refs: Vec<(&str, Value)> = prop_entries
        .iter()
        .map(|(k, v)| (k.as_str(), v.clone()))
        .collect();
    let req_refs: Vec<&str> = required_names.iter().map(String::as_str).collect();
    let schema = tool_def(mcp_name, &description, &prop_refs, &req_refs);
    (schema, param_meta)
}

#[expect(
    clippy::large_stack_frames,
    clippy::too_many_lines,
    reason = "discovers confined custom [tools] handlers, tracks watched module files, and builds dynamic MCP schemas"
)]
fn discover_custom_mcp_tools_confined(
    spec_path: &Path,
    confined_root: Option<&Path>,
) -> Result<(Vec<DynamicMcpTool>, WatchedToolFiles), CliError> {
    let is_manifest = spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"));
    if !is_manifest {
        return Ok((Vec::new(), WatchedToolFiles::default()));
    }
    let manifest_path = if spec_path.is_dir() {
        spec_path.join("kayo.toml")
    } else {
        spec_path.to_path_buf()
    };
    check_path_confined(&manifest_path, confined_root)?;
    let manifest_bytes = read_bounded_bytes(&manifest_path).map_err(|e| {
        CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
    })?;
    let manifest_str = String::from_utf8(manifest_bytes).map_err(|e| {
        CliError::InvalidArgument(format!(
            "spec `{}`: kayo.toml is not valid UTF-8: {e}",
            spec_path.display()
        ))
    })?;
    let root_dir = manifest_path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let manifest = KayoManifest::parse(&manifest_str, root_dir)
        .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))?;
    if manifest.tools.is_empty() {
        return Ok((Vec::new(), WatchedToolFiles::default()));
    }

    let dep_manifests = collect_dep_manifest_bytes_confined(&manifest, confined_root, true)?;
    let mut watched_files = WatchedToolFiles::default();
    for (dep_path, bytes) in &dep_manifests {
        watched_files
            .files
            .insert(dep_path.clone(), *blake3::hash(bytes).as_bytes());
    }

    let mut raw_entries: Vec<(String, DiscoveredToolHandler, Vec<EffectContractId>, ToolRuleInfo)> =
        Vec::new();

    for (tool_name, tool_entry_path) in manifest.tool_entries() {
        check_path_confined(&tool_entry_path, confined_root)?;
        let sources = collect_tool_sources_confined(&tool_entry_path, confined_root)?;
        watched_files.files.extend(sources.module_files.clone());
        watched_files
            .absent_manifests
            .extend(sources.absent_manifests.iter().cloned());
        for (dep_path, bytes) in &sources.dep_manifests {
            watched_files
                .files
                .insert(dep_path.clone(), *blake3::hash(bytes).as_bytes());
        }
        let (program, core) = load_and_elaborate_with_mode_confined(
            &tool_entry_path,
            &sources.pinned,
            confined_root,
            LoadMode::Tool,
        )
        .map_err(|e| {
            CliError::InvalidArgument(format!(
                "spec `{}` (tool `{tool_name}`): {e}",
                spec_path.display()
            ))
        })?;
        let core = Arc::new(core);
        let handlers = extract_tool_handlers(&tool_name, &program, &core);

        for info in handlers {
            let custom_effects: Vec<EffectContractId> = info
                .effects
                .iter()
                .filter(|eff| !BUILTIN_IDE_EFFECTS.contains(&eff.effect.as_str()))
                .cloned()
                .collect();
            if custom_effects.is_empty() {
                continue;
            }

            let custom_eff_names: BTreeSet<&str> =
                custom_effects.iter().map(|e| e.effect.as_str()).collect();
            let mut custom_rule_names: BTreeSet<&str> = BTreeSet::new();
            for hook in &core.hooks {
                if hook.kind == IfaceKind::Effect {
                    let eff_src = core.decl_modules.source_name(&hook.name);
                    if custom_eff_names.contains(eff_src.as_ref()) {
                        for sig in &hook.fns {
                            custom_rule_names.insert(sig.name.as_str());
                        }
                    }
                }
            }

            let source_handler_name = core.decl_modules.source_name(&info.handler).into_owned();
            let rules_to_expose: Vec<ToolRuleInfo> = info
                .rules
                .iter()
                .filter(|r| custom_rule_names.is_empty() || custom_rule_names.contains(r.name.as_str()))
                .cloned()
                .collect();
            let discovered = DiscoveredToolHandler {
                info,
                core: Arc::clone(&core),
            };
            for rule in rules_to_expose {
                raw_entries.push((
                    source_handler_name.clone(),
                    discovered.clone(),
                    custom_effects.clone(),
                    rule,
                ));
            }
        }
    }

    if raw_entries.is_empty() {
        return Ok((Vec::new(), watched_files));
    }

    let mut base_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (src_h, _, _, rule) in &raw_entries {
        let base = sanitize_mcp_tool_name(&format!("tool__{src_h}__{}", rule.name));
        *base_name_counts.entry(base).or_insert(0) += 1;
    }

    let candidates: Vec<String> = raw_entries
        .iter()
        .map(|(src_h, discovered, _, rule)| {
            let base = sanitize_mcp_tool_name(&format!("tool__{src_h}__{}", rule.name));
            if base_name_counts.get(&base).copied().unwrap_or(0) > 1 {
                sanitize_mcp_tool_name(&format!(
                    "tool__{}__{src_h}__{}",
                    discovered.info.tool, rule.name
                ))
            } else {
                base
            }
        })
        .collect();
    let mut candidate_counts: BTreeMap<String, usize> = BTreeMap::new();
    for cand in &candidates {
        *candidate_counts.entry(cand.clone()).or_insert(0) += 1;
    }

    let mut tools = Vec::with_capacity(raw_entries.len());
    for ((src_h, discovered, custom_effects, rule), cand) in raw_entries.into_iter().zip(candidates)
    {
        let force_suffix = candidate_counts.get(cand.as_str()).copied().unwrap_or(0) > 1;
        let mcp_name = cap_mcp_tool_name(
            &cand,
            force_suffix,
            &discovered.info.tool,
            &discovered.info.handler,
            &rule.name,
        );
        let stateless = discovered.info.stateless;
        for (pname, _) in &rule.params {
            let is_reserved = pname == "expected_spec_digest"
                || pname == "allow_reload"
                || (!stateless && pname == "tapes");
            if is_reserved {
                return Err(CliError::InvalidArgument(format!(
                    "spec `{}`: dynamic MCP tool `{mcp_name}` (`{}::{}`) has parameter `{pname}` which collides with reserved MCP meta-parameter `{pname}`; rename the rule parameter",
                    spec_path.display(),
                    discovered.info.handler,
                    rule.name,
                )));
            }
        }
        let eff_refs: Vec<&EffectContractId> = custom_effects.iter().collect();
        let (schema, params) = build_dynamic_tool_schema(
            &mcp_name,
            &src_h,
            &discovered.core,
            &rule,
            &eff_refs,
            stateless,
            &discovered.info.handler,
        );
        tools.push(DynamicMcpTool {
            mcp_name,
            schema,
            handler: discovered,
            rule_name: rule.name,
            params,
            stateless,
        });
    }

    Ok((tools, watched_files))
}

fn negotiate_protocol_version(requested: Option<&str>) -> &'static str {
    if let Some(req) = requested
        && let Some(&matched) = SUPPORTED_MCP_PROTOCOL_VERSIONS
            .iter()
            .find(|&&supported| supported == req)
    {
        return matched;
    }
    DEFAULT_MCP_PROTOCOL_VERSION
}

fn validate_tool_arguments(
    tool: &str,
    arguments: &JsonMap<String, Value>,
) -> Result<(), RpcError> {
    let allowed: &[&str] = match tool {
        "kayo_capabilities" => &["file"],
        "kayo_inspect" => &[
            "file",
            "diagnostics",
            "symbols",
            "at",
            "blast_radius",
            "prove",
            "rlimit",
        ],
        "kayo_symbol" => &["file", "symbol"],
        "kayo_query" => &["file", "query"],
        "kayo_try_law" => &["file", "law_expr", "rlimit"],
        "kayo_diff_spec" => &["old_spec", "corpus", "new_spec"],
        _ => return Err(RpcError::invalid_params(format!("unknown tool `{tool}`"))),
    };

    for key in arguments.keys() {
        let k = key.as_str();
        if k != "expected_spec_digest" && k != "allow_reload" && !allowed.contains(&k) {
            return Err(RpcError::invalid_params(format!(
                "unknown argument `{key}` for tool `{tool}`"
            )));
        }
    }
    Ok(())
}

fn paths_refer_to_same_spec(a: &Path, b: &Path) -> bool {
    let ca = fs::canonicalize(a).unwrap_or_else(|_| normalize_lexical(a));
    let cb = fs::canonicalize(b).unwrap_or_else(|_| normalize_lexical(b));
    ca == cb
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

enum ReadOutcome {
    Eof,
    Message(Value),
    ParseError(String),
    OversizedFrame(String),
}

fn read_mcp_message<R: BufRead>(reader: &mut R) -> Result<ReadOutcome, CliError> {
    let mut line_bytes = Vec::new();
    let line = loop {
        match read_bounded_line(reader, &mut line_bytes, MAX_MCP_FRAME_BYTES)? {
            None => return Ok(ReadOutcome::Eof),
            Some(false) => {
                return Ok(ReadOutcome::OversizedFrame(format!(
                    "MCP line exceeds maximum {MAX_MCP_FRAME_BYTES} bytes"
                )));
            }
            Some(true) => {}
        }
        let Ok(s) = std::str::from_utf8(&line_bytes) else {
            return Ok(ReadOutcome::ParseError("non-UTF-8 MCP input".to_owned()));
        };
        if !s.trim().is_empty() {
            break s.trim().to_owned();
        }
    };

    if line.starts_with('{') || line.starts_with('[') {
        return Ok(match serde_json::from_str::<Value>(&line) {
            Ok(val) => ReadOutcome::Message(val),
            Err(err) => ReadOutcome::ParseError(err.to_string()),
        });
    }

    let mut content_length = match parse_header_line(&line) {
        HeaderLine::ContentLength(len) => Some(len),
        HeaderLine::Oversized(len) => {
            return Ok(ReadOutcome::OversizedFrame(format!(
                "Content-Length {len} exceeds maximum {MAX_MCP_FRAME_BYTES} bytes"
            )));
        }
        HeaderLine::Other => None,
        HeaderLine::Invalid => {
            return Ok(ReadOutcome::ParseError(
                "expected JSON object or Content-Length header".to_owned(),
            ));
        }
    };

    loop {
        match read_bounded_line(reader, &mut line_bytes, MAX_MCP_FRAME_BYTES)? {
            None => return Ok(ReadOutcome::Eof),
            Some(false) => {
                return Ok(ReadOutcome::OversizedFrame(format!(
                    "MCP header line exceeds maximum {MAX_MCP_FRAME_BYTES} bytes"
                )));
            }
            Some(true) => {}
        }
        let Ok(s) = std::str::from_utf8(&line_bytes) else {
            return Ok(ReadOutcome::ParseError("non-UTF-8 MCP header".to_owned()));
        };
        let hdr = s.trim();
        if hdr.is_empty() {
            break;
        }
        match parse_header_line(hdr) {
            HeaderLine::ContentLength(len) => content_length = Some(len),
            HeaderLine::Oversized(len) => {
                return Ok(ReadOutcome::OversizedFrame(format!(
                    "Content-Length {len} exceeds maximum {MAX_MCP_FRAME_BYTES} bytes"
                )));
            }
            HeaderLine::Other => {}
            HeaderLine::Invalid => {
                return Ok(ReadOutcome::ParseError(
                    "malformed MCP header line".to_owned(),
                ));
            }
        }
    }

    let Some(len) = content_length else {
        return Ok(ReadOutcome::ParseError(
            "missing Content-Length header".to_owned(),
        ));
    };

    let mut body = vec![0_u8; len];
    if let Err(err) = reader.read_exact(&mut body) {
        if err.kind() == io::ErrorKind::UnexpectedEof {
            return Ok(ReadOutcome::Eof);
        }
        return Err(CliError::Io(err));
    }
    Ok(match serde_json::from_slice::<Value>(&body) {
        Ok(val) => ReadOutcome::Message(val),
        Err(err) => ReadOutcome::ParseError(err.to_string()),
    })
}

enum HeaderLine {
    ContentLength(usize),
    Oversized(usize),
    Other,
    Invalid,
}

fn parse_header_line(line: &str) -> HeaderLine {
    let Some((name, val)) = line.split_once(':') else {
        return HeaderLine::Invalid;
    };
    if name.trim().eq_ignore_ascii_case("content-length") {
        match val.trim().parse::<usize>() {
            Ok(len) if len <= MAX_MCP_FRAME_BYTES => HeaderLine::ContentLength(len),
            Ok(len) => HeaderLine::Oversized(len),
            Err(_) => HeaderLine::Invalid,
        }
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
            "description": "Optional expected composite BLAKE3 spec_digest for --spec; rejects with -32001 on mismatch."
        }),
    );
    properties.insert(
        "allow_reload".to_owned(),
        json!({
            "type": "boolean",
            "description": "Set true to acknowledge on-disk --spec drift and re-pin the new composite spec_digest."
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
                ("new_spec", str_prop("Candidate specification path (must match or be omitted when server --spec is pinned).")),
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
        let init = json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25"}});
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
        assert_eq!(responses[0]["result"]["protocolVersion"], "2025-11-25");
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
    fn enforces_pre_init_guard_bounded_rlimit_unknown_keys_and_oversized_frame() {
        let mut args = JsonMap::new();
        assert_eq!(parse_bounded_rlimit(&args).ok(), Some(TRY_LAW_DEFAULT_RLIMIT));

        args.insert("rlimit".to_owned(), json!(999_999_999));
        assert_eq!(parse_bounded_rlimit(&args).ok(), Some(TRY_LAW_MAX_RLIMIT));

        args.insert("rlimit".to_owned(), json!(0));
        assert!(parse_bounded_rlimit(&args).is_err());

        args.insert("rlimit".to_owned(), json!(-5));
        assert!(parse_bounded_rlimit(&args).is_err());

        let wire = format!(
            "{}\n{}\n{}\n{}\n{}\n{}\n",
            // Pre-initialize tools/call -> -32002
            json!({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "kayo_capabilities", "arguments": {}}}),
            // Initialize with unsupported protocol version -> defaults to 2025-11-25
            json!({"jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {"protocolVersion": "1999-01-01"}}),
            // Unknown method -> -32601
            json!({"jsonrpc": "2.0", "id": 3, "method": "resources/list"}),
            // Invalid rlimit -> -32602
            json!({
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {"name": "kayo_try_law", "arguments": {"law_expr": "true", "rlimit": 0}}
            }),
            // Unknown argument key (additionalProperties: false) -> -32602
            json!({
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {"name": "kayo_capabilities", "arguments": {"bogus_key": 123}}
            }),
            // Oversized Content-Length -> rejected cleanly without OOM
            "Content-Length: 999999999999\r\n\r\n",
        );
        let responses = run_session(&wire, &McpArgs::default());
        assert_eq!(responses.len(), 6, "{responses:?}");
        assert_eq!(responses[0]["error"]["code"], MCP_SERVER_NOT_INITIALIZED);
        assert_eq!(responses[1]["result"]["protocolVersion"], "2025-11-25");
        assert_eq!(responses[2]["error"]["code"], JSONRPC_METHOD_NOT_FOUND);
        assert_eq!(responses[3]["error"]["code"], JSONRPC_INVALID_PARAMS);
        assert_eq!(responses[4]["error"]["code"], JSONRPC_INVALID_PARAMS);
        assert_eq!(responses[5]["error"]["code"], JSONRPC_INVALID_REQUEST);
    }

    #[test]
    fn negotiates_protocol_version_and_gates_structured_content() {
        let old_wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}}),
            json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "kayo_capabilities", "arguments": {}}}),
        );
        let old_resps = run_session(&old_wire, &McpArgs::default());
        assert_eq!(old_resps[0]["result"]["protocolVersion"], "2024-11-05");
        assert!(
            old_resps[1]["result"].get("structuredContent").is_none(),
            "2024-11-05 must omit structuredContent: {}",
            old_resps[1]
        );

        let new_wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}}),
            json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "kayo_capabilities", "arguments": {}}}),
        );
        let new_resps = run_session(&new_wire, &McpArgs::default());
        assert_eq!(new_resps[0]["result"]["protocolVersion"], "2025-06-18");
        assert!(
            new_resps[1]["result"].get("structuredContent").is_some(),
            "2025-06-18 must include structuredContent: {}",
            new_resps[1]
        );
    }

    #[test]
    fn supports_jsonrpc_batches_on_2025_03_26_and_rejects_on_2025_06_18() {
        let batch_wire = format!(
            "{}\n{}\n{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-03-26"}}),
            json!([
                {"jsonrpc": "2.0", "id": 2, "method": "ping"},
                {"jsonrpc": "2.0", "method": "notifications/initialized"},
                {"jsonrpc": "2.0", "id": 3, "method": "tools/list"}
            ]),
            json!([{"jsonrpc": "2.0", "method": "notifications/initialized"}]),
            json!([]),
        );
        let resps = run_session(&batch_wire, &McpArgs::default());
        assert_eq!(resps.len(), 3, "{resps:?}");
        assert_eq!(resps[0]["result"]["protocolVersion"], "2025-03-26");
        let batch = resps[1].as_array().expect("batch response array");
        assert_eq!(batch.len(), 2, "{batch:?}");
        assert_eq!(batch[0]["id"], 2);
        assert_eq!(batch[0]["result"], json!({}));
        assert_eq!(batch[1]["id"], 3);
        assert!(batch[1]["result"]["tools"].is_array());
        assert_eq!(resps[2]["error"]["code"], JSONRPC_INVALID_REQUEST);

        let rejected_wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}}),
            json!([{"jsonrpc": "2.0", "id": 2, "method": "ping"}]),
        );
        let rejected = run_session(&rejected_wire, &McpArgs::default());
        assert_eq!(rejected.len(), 2, "{rejected:?}");
        assert_eq!(rejected[1]["error"]["code"], JSONRPC_INVALID_REQUEST);
    }

    #[test]
    fn malformed_header_line_is_a_parse_error_and_preserves_the_next_request() {
        let ping = json!({"jsonrpc": "2.0", "id": 7, "method": "ping"});
        for stray in ["stray", "Content-Length: nope"] {
            let wire = format!("Content-Length: 10\r\n{stray}\r\n{ping}\n");
            let responses = run_session(&wire, &McpArgs::default());
            assert_eq!(responses.len(), 2, "{stray}: {responses:?}");
            assert_eq!(responses[0]["error"]["code"], JSONRPC_PARSE_ERROR);
            assert_eq!(responses[1]["id"], 7);
            assert_eq!(responses[1]["result"], json!({}));
        }
    }

    #[test]
    fn failed_initialize_leaves_session_state_unchanged() {
        let dir = tempfile::tempdir().expect("tempdir");
        let args = McpArgs {
            spec: Some(dir.path().join("missing.kayo")),
            ..McpArgs::default()
        };
        let mut session = McpSession {
            args: &args,
            workspace_root: None,
            pinned_spec_confined_root: None,
            initialized: true,
            protocol_version: "2025-06-18",
            pinned_digest: Some("pinned".to_owned()),
            loaded_spec: None,
            custom_tools: Vec::new(),
            custom_tool_files: WatchedToolFiles::default(),
            pending_notifications: Vec::new(),
        };
        let params = json!({"protocolVersion": "2024-11-05"});
        assert!(session.handle_initialize(Some(&params)).is_err());
        assert_eq!(session.protocol_version, "2025-06-18");
        assert_eq!(session.pinned_digest.as_deref(), Some("pinned"));
        assert!(session.initialized);
    }

    fn run_live_session<F>(args: &McpArgs, steps: F)
    where
        F: FnOnce(&mut McpSession<'_>),
    {
        let mut session = McpSession {
            args,
            workspace_root: None,
            pinned_spec_confined_root: None,
            initialized: false,
            protocol_version: DEFAULT_MCP_PROTOCOL_VERSION,
            pinned_digest: None,
            loaded_spec: None,
            custom_tools: Vec::new(),
            custom_tool_files: WatchedToolFiles::default(),
            pending_notifications: Vec::new(),
        };
        steps(&mut session);
    }

    #[test]
    fn mcp_drift_detects_shadowed_crate_import_vendored_kayo_ide_and_nested_tools_manifest() {
        let tmp = tempfile::tempdir().expect("tempdir");

        // Case 1: Shadowed `import crate::helper` when unrelated `tools/helper.kayo` exists.
        let p1 = tmp.path().join("shadow_crate");
        fs::create_dir_all(p1.join("src")).expect("mkdir src");
        fs::create_dir_all(p1.join("tools")).expect("mkdir tools");
        fs::write(
            p1.join("kayo.toml"),
            "[package]\nname = \"shadow-crate\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p1.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main.kayo");
        fs::write(
            p1.join("src/helper.kayo"),
            "pub fn tag() -> Str { \"FROM_SRC_V1\" }\n",
        )
        .expect("write src/helper.kayo");
        fs::write(
            p1.join("tools/helper.kayo"),
            "pub fn tag() -> Str { \"UNRELATED_TOOLS_FILE\" }\n",
        )
        .expect("write tools/helper.kayo");
        fs::write(
            p1.join("tools/audit.kayo"),
            "import crate::helper::{tag};\n\
             pub effect Ping { fn go(x: Str) -> Str; }\n\
             fn run_go(x: Str) -> Str { tag() ++ \":\" ++ x }\n\
             pub machine A : Ping { rule go = run_go; }\n",
        )
        .expect("write tools/audit.kayo");

        let args1 = McpArgs {
            spec: Some(p1.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args1, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let r1 = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"tool__A__go","arguments":{"x":"hi"}}}))
                .expect("call 1");
            assert_eq!(r1["result"]["structuredContent"]["result"], json!("FROM_SRC_V1:hi"));

            // Edit `src/helper.kayo` (the actually-loaded shadowed crate module).
            fs::write(
                p1.join("src/helper.kayo"),
                "pub fn tag() -> Str { \"FROM_SRC_V2\" }\n",
            )
            .expect("edit src/helper.kayo");

            let drifted_tool = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tool__A__go","arguments":{"x":"hi"}}}))
                .expect("drifted tool");
            assert_eq!(
                drifted_tool["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "editing shadowed src/helper.kayo must trigger -32001 on tool__A__go: {drifted_tool}"
            );
            let drifted_caps = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"kayo_capabilities","arguments":{}}}))
                .expect("drifted caps");
            assert_eq!(
                drifted_caps["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "editing shadowed src/helper.kayo must trigger -32001 on kayo_capabilities: {drifted_caps}"
            );

            let reloaded = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"tool__A__go","arguments":{"x":"hi","allow_reload":true}}}))
                .expect("reloaded");
            assert_eq!(
                reloaded["result"]["structuredContent"]["result"],
                json!("FROM_SRC_V2:hi"),
                "{reloaded}"
            );
        });

        // Case 2: Vendored `[dev-dependencies] kayo-ide` overrides embedded virtual package.
        let p2 = tmp.path().join("vendor_kayo_ide");
        let v_ide = p2.join("vendor_ide");
        let app2 = p2.join("app");
        fs::create_dir_all(&v_ide).expect("mkdir vendor_ide");
        fs::create_dir_all(app2.join("src")).expect("mkdir src");
        fs::create_dir_all(app2.join("tools")).expect("mkdir tools");
        fs::write(
            v_ide.join("kayo.toml"),
            "[package]\nname = \"kayo-ide\"\nversion = \"0.1.0\"\nentry = \"ide.kayo\"\n",
        )
        .expect("write vendor kayo.toml");
        let base_ide_src = "pub struct IdeDiag { span: Span, message: Str, severity: Str, code: Option<Str>, hint: Option<Str>, uri: Option<Str>, related: List<Str> }\n\
             pub struct IdeSymbol { name: Str, kind: Str, span: Span, selection_span: Span }\n\
             pub struct IdeRef { use_span: Span, def_span: Span, use_uri: Option<Str>, def_uri: Option<Str>, name: Option<Str>, kind: Option<Str> }\n\
             pub effect IdeCore {\n\
                 fn diag(files: List<(Str, Str)>) -> List<IdeDiag>;\n\
                 fn symbols(files: List<(Str, Str)>) -> List<IdeSymbol>;\n\
                 fn refs(files: List<(Str, Str)>) -> List<IdeRef>;\n\
             }\n\
             pub fn vendor_tag() -> Str { \"VENDOR_V1\" }\n";
        fs::write(v_ide.join("ide.kayo"), base_ide_src).expect("write vendor ide.kayo");
        fs::write(
            app2.join("kayo.toml"),
            "[package]\nname = \"app-vendor-ide\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dev-dependencies]\nkayo-ide = { path = \"../vendor_ide\" }\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write app2 kayo.toml");
        fs::write(app2.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            app2.join("tools/ide.kayo"),
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol, vendor_tag};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                 [new IdeDiag { span: span_of(files), message: vendor_tag(), severity: \"warning\", code: Option::None, hint: Option::None, uri: Option::None, related: [] }]\n\
             }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine V : IdeCore { rule diag = d; rule symbols = s; rule refs = r; }\n",
        )
        .expect("write tools/ide.kayo");

        let args2 = McpArgs {
            spec: Some(app2.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args2, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init2");
            assert!(init.get("error").is_none(), "{init}");
            fs::write(
                v_ide.join("ide.kayo"),
                base_ide_src.replace("VENDOR_V1", "VENDOR_V2"),
            )
            .expect("edit vendored kayo-ide");
            let drifted = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kayo_capabilities","arguments":{}}}))
                .expect("drifted vendor ide");
            assert_eq!(
                drifted["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "editing vendored kayo-ide must trigger -32001 drift: {drifted}"
            );
        });

        // Case 3: Nested `tools/kayo.toml` with its own `[dependencies]`.
        let p3 = tmp.path().join("nested_tools");
        let sub_dep = p3.join("sub_dep");
        let app3 = p3.join("app");
        fs::create_dir_all(&sub_dep).expect("mkdir sub_dep");
        fs::create_dir_all(app3.join("src")).expect("mkdir src");
        fs::create_dir_all(app3.join("tools")).expect("mkdir tools");
        fs::write(
            sub_dep.join("kayo.toml"),
            "[package]\nname = \"sub_dep\"\nversion = \"0.1.0\"\nentry = \"lib.kayo\"\n",
        )
        .expect("write sub_dep kayo.toml");
        fs::write(sub_dep.join("lib.kayo"), "pub fn sub_tag() -> Str { \"NESTED_V1\" }\n")
            .expect("write sub_dep/lib.kayo");
        fs::write(
            app3.join("kayo.toml"),
            "[package]\nname = \"app-nested\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\n",
        )
        .expect("write app3 kayo.toml");
        fs::write(app3.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            app3.join("tools/kayo.toml"),
            "[package]\nname = \"tools-pkg\"\nversion = \"0.1.0\"\nentry = \"audit.kayo\"\n\n\
             [dependencies]\nsub_dep = { path = \"../../sub_dep\" }\n",
        )
        .expect("write nested tools/kayo.toml");
        fs::write(
            app3.join("tools/audit.kayo"),
            "import sub_dep::lib::{sub_tag};\n\
             pub effect NestedEff { fn go(x: Str) -> Str; }\n\
             fn run_go(x: Str) -> Str { sub_tag() ++ \":\" ++ x }\n\
             pub machine N : NestedEff { rule go = run_go; }\n",
        )
        .expect("write tools/audit.kayo");

        let args3 = McpArgs {
            spec: Some(app3.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args3, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init3");
            assert!(init.get("error").is_none(), "{init}");
            let r1 = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"tool__N__go","arguments":{"x":"ok"}}}))
                .expect("call nested 1");
            assert_eq!(r1["result"]["structuredContent"]["result"], json!("NESTED_V1:ok"));

            fs::write(sub_dep.join("lib.kayo"), "pub fn sub_tag() -> Str { \"NESTED_V2\" }\n")
                .expect("edit nested dep");
            let drifted = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tool__N__go","arguments":{"x":"ok"}}}))
                .expect("drifted nested");
            assert_eq!(
                drifted["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "editing nested tools/kayo.toml dependency must trigger -32001: {drifted}"
            );
            let reloaded = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"tool__N__go","arguments":{"x":"ok","allow_reload":true}}}))
                .expect("reloaded nested");
            assert_eq!(
                reloaded["result"]["structuredContent"]["result"],
                json!("NESTED_V2:ok"),
                "{reloaded}"
            );
        });
    }

    #[test]
    fn mcp_watches_format_only_tools_for_drift_and_emits_list_changed_on_reload() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("fmt_to_audit");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"fmt-to-audit\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nt1 = \"tools/t1.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/t1.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn f(src: Str) -> Str { src }\n\
             pub machine FmtOnly : IdeFormatProvider { rule fmt = f; }\n",
        )
        .expect("write format-only tool");

        let args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init");
            assert_eq!(
                init["result"]["capabilities"]["tools"]["listChanged"],
                json!(true),
                "initialize must advertise tools.listChanged = true: {init}"
            );
            let list1 = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}))
                .expect("list1");
            assert_eq!(list1["result"]["tools"].as_array().map(Vec::len), Some(6));

            // Replace format-only tool with a custom Audit tool!
            fs::write(
                proj.join("tools/t1.kayo"),
                "pub effect Audit { fn check(x: Str) -> Str; }\n\
                 fn do_check(x: Str) -> Str { \"AUDITED:\" ++ x }\n\
                 pub machine Aud : Audit { rule check = do_check; }\n",
            )
            .expect("replace tool with Audit");

            let drifted = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"kayo_capabilities","arguments":{}}}))
                .expect("drifted");
            assert_eq!(
                drifted["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "replacing a format-only tool with an Audit tool must trigger -32001: {drifted}"
            );

            let reloaded = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"kayo_capabilities","arguments":{"allow_reload":true}}}))
                .expect("reloaded");
            assert!(reloaded.get("error").is_none(), "{reloaded}");
            let notifs = sess.drain_notifications();
            assert!(
                notifs
                    .iter()
                    .any(|n| n.get("method") == Some(&json!("notifications/tools/list_changed"))),
                "reload that changes tool list must emit notifications/tools/list_changed: {notifs:?}"
            );
            let list2 = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":5,"method":"tools/list"}))
                .expect("list2");
            let names: Vec<&str> = list2["result"]["tools"]
                .as_array()
                .expect("tools")
                .iter()
                .map(|t| t["name"].as_str().expect("name"))
                .collect();
            assert!(
                names.contains(&"tool__Aud__check"),
                "new Audit tool must appear after reload: {names:?}"
            );
        });
    }

    #[test]
    fn mcp_handler_flag_selects_between_two_ide_core_handlers() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("two_ide");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"two-ide-mcp\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/ide.kayo"),
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             fn d1(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                 [new IdeDiag { span: span_of(files), message: \"from-I1\", severity: \"warning\", code: Option::None, hint: Option::None, uri: Option::None, related: [] }]\n\
             }\n\
             fn d2(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                 [new IdeDiag { span: span_of(files), message: \"from-I2\", severity: \"warning\", code: Option::None, hint: Option::None, uri: Option::None, related: [] }]\n\
             }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine I1 : IdeCore { rule diag = d1; rule symbols = s; rule refs = r; }\n\
             pub machine I2 : IdeCore { rule diag = d2; rule symbols = s; rule refs = r; }\n",
        )
        .expect("write tools/ide.kayo");
        let sample = proj.join("a.x");
        fs::write(&sample, "hello").expect("write sample");

        let no_handler_args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        let init_err = run_session(
            &format!("{}\n", json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})),
            &no_handler_args,
        );
        assert!(
            init_err[0]["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("--handler")),
            "expected --handler hint on ambiguous MCP initialize: {init_err:?}"
        );

        let with_handler_args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            handler: Some("I2".to_owned()),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        let wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}),
            json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kayo_inspect","arguments":{"file":sample.to_str().unwrap(),"diagnostics":true}}}),
        );
        let resps = run_session(&wire, &with_handler_args);
        assert!(resps[0].get("error").is_none(), "{resps:?}");
        assert_eq!(
            resps[1]["result"]["structuredContent"]["diagnostics"][0]["message"],
            json!("from-I2"),
            "{resps:?}"
        );
    }

    #[test]
    fn mcp_resets_stateful_ide_core_state_between_requests() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("stateful_mcp");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"stateful-mcp\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/ide.kayo"),
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             pub machine SeenIde : IdeCore {\n\
                 tapes { seen: U64 }\n\
                 rule diag(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                     seen: n => n + 1,\n\
                 } where {\n\
                     if seen > 0 {\n\
                         [new IdeDiag {\n\
                             span: span_of(files),\n\
                             message: \"seen-before\",\n\
                             severity: \"error\",\n\
                             code: Option::Some(\"LEAK\"),\n\
                             hint: Option::None,\n\
                             uri: Option::None,\n\
                             related: [],\n\
                         }]\n\
                     } else {\n\
                         []\n\
                     }\n\
                 }\n\
                 rule symbols(files: List<(Str, Str)>) -> List<IdeSymbol> { seen: n => n } where { [] }\n\
                 rule refs(files: List<(Str, Str)>) -> List<IdeRef> { seen: n => n } where { [] }\n\
             }\n",
        )
        .expect("write stateful tools/ide.kayo");
        let file_a = proj.join("a.x");
        let file_b = proj.join("b.x");
        fs::write(&file_a, "alpha").expect("write a.x");
        fs::write(&file_b, "beta").expect("write b.x");

        let args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        let wire = format!(
            "{}\n{}\n{}\n{}\n",
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}),
            json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kayo_inspect","arguments":{"file":file_a.to_str().unwrap(),"diagnostics":true}}}),
            json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"kayo_inspect","arguments":{"file":file_a.to_str().unwrap(),"diagnostics":true}}}),
            json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"kayo_inspect","arguments":{"file":file_b.to_str().unwrap(),"diagnostics":true}}}),
        );
        let resps = run_session(&wire, &args);
        assert_eq!(resps.len(), 4, "{resps:?}");
        for id_idx in 1..=3 {
            assert_eq!(
                resps[id_idx]["result"]["structuredContent"]["diagnostics"],
                json!([]),
                "request {} must start with fresh stateful IdeCore state (zero leakage): {}",
                id_idx + 1,
                resps[id_idx]
            );
        }
    }

    #[test]
    fn mcp_disambiguates_sanitized_tool_name_collisions_and_rejects_reserved_meta_params() {
        let tmp = tempfile::tempdir().expect("tempdir");

        // 1. Two tools `"a.b"` and `"a_b"` exporting identical `A::go` get distinct suffixed names.
        let p_col = tmp.path().join("collide");
        fs::create_dir_all(p_col.join("src")).expect("mkdir src");
        fs::create_dir_all(p_col.join("tools")).expect("mkdir tools");
        fs::write(
            p_col.join("kayo.toml"),
            "[package]\nname = \"collide\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\n\"a.b\" = \"tools/dot.kayo\"\na_b = \"tools/under.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p_col.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            p_col.join("tools/dot.kayo"),
            "pub effect Ping { fn go(x: Str) -> Str; }\n\
             fn run_dot(x: Str) -> Str { \"DOT:\" ++ x }\n\
             pub machine A : Ping { rule go = run_dot; }\n",
        )
        .expect("write dot.kayo");
        fs::write(
            p_col.join("tools/under.kayo"),
            "pub effect Ping { fn go(x: Str) -> Str; }\n\
             fn run_under(x: Str) -> Str { \"UNDER:\" ++ x }\n\
             pub machine A : Ping { rule go = run_under; }\n",
        )
        .expect("write under.kayo");

        let args_col = McpArgs {
            spec: Some(p_col.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args_col, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let list = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}))
                .expect("list");
            let dyn_names: Vec<String> = list["result"]["tools"]
                .as_array()
                .expect("tools")
                .iter()
                .filter_map(|t| t["name"].as_str().map(str::to_owned))
                .filter(|n| n.starts_with("tool__"))
                .collect();
            assert_eq!(dyn_names.len(), 2, "{dyn_names:?}");
            assert_ne!(
                dyn_names[0], dyn_names[1],
                "post-sanitization colliding tools must be disambiguated uniquely: {dyn_names:?}"
            );
            let mut results = BTreeSet::new();
            for (idx, tname) in dyn_names.iter().enumerate() {
                let r = sess
                    .handle_message(&json!({"jsonrpc":"2.0","id":idx+10,"method":"tools/call","params":{"name":tname,"arguments":{"x":"v"}}}))
                    .expect("call colliding tool");
                let val = r["result"]["structuredContent"]["result"]
                    .as_str()
                    .expect("string result")
                    .to_owned();
                results.insert(val);
            }
            assert_eq!(
                results,
                BTreeSet::from(["DOT:v".to_owned(), "UNDER:v".to_owned()]),
                "both disambiguated tools must route to their own handlers"
            );
        });

        // 2. Reserved MCP meta-parameter name (`allow_reload`) is cleanly refused at discovery.
        let p_res = tmp.path().join("reserved_param");
        fs::create_dir_all(p_res.join("src")).expect("mkdir src");
        fs::create_dir_all(p_res.join("tools")).expect("mkdir tools");
        fs::write(
            p_res.join("kayo.toml"),
            "[package]\nname = \"reserved-param\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nbad = \"tools/bad.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p_res.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            p_res.join("tools/bad.kayo"),
            "pub effect BadParam { fn go(allow_reload: Str) -> Str; }\n\
             fn run_bad(allow_reload: Str) -> Str { allow_reload }\n\
             pub machine B : BadParam { rule go = run_bad; }\n",
        )
        .expect("write bad.kayo");

        let args_res = McpArgs {
            spec: Some(p_res.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        let resps = run_session(
            &format!("{}\n", json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})),
            &args_res,
        );
        assert!(
            resps[0]["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("allow_reload") && m.contains("reserved")),
            "expected clean refusal for reserved MCP meta-parameter: {resps:?}"
        );
    }

    #[test]
    fn r2b_m3_and_m5_minor_new_enclosing_manifest_drift_and_64_char_tool_name_cap() {
        let tmp = tempfile::tempdir().expect("tempdir");

        // R2B-m3: creating a new tools/kayo.toml after MCP pin must trigger -32001 drift.
        let p_drift = tmp.path().join("mcp_new_manifest");
        fs::create_dir_all(p_drift.join("src")).expect("mkdir src");
        fs::create_dir_all(p_drift.join("tools")).expect("mkdir tools");
        fs::write(
            p_drift.join("kayo.toml"),
            "[package]\nname = \"mcp-new-manifest\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nval_tool = \"tools/t.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p_drift.join("src/main.kayo"), "pub fn num() -> U64 { 1 }\n")
            .expect("write src/main.kayo");
        fs::write(
            p_drift.join("tools/t.kayo"),
            "import crate::main::{num};\n\
             pub effect NumTool { fn get(x: U64) -> U64; }\n\
             fn run_get(x: U64) -> U64 { x + num() }\n\
             pub machine N : NumTool { rule get = run_get; }\n",
        )
        .expect("write tools/t.kayo");

        let args_drift = McpArgs {
            spec: Some(p_drift.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args_drift, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let ok_call = sess
                .handle_message(&json!({
                    "jsonrpc":"2.0","id":2,"method":"tools/call",
                    "params":{"name":"tool__N__get","arguments":{"x":0}}
                }))
                .expect("initial call");
            assert_eq!(ok_call["result"]["structuredContent"]["result"], json!(1), "{ok_call}");

            // Create enclosing tools/kayo.toml + tools/main.kayo redirecting crate::main!
            fs::write(
                p_drift.join("tools/kayo.toml"),
                "[package]\nname = \"tools-override\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
            )
            .expect("create tools/kayo.toml");
            fs::write(p_drift.join("tools/main.kayo"), "pub fn num() -> U64 { 101 }\n")
                .expect("write tools/main.kayo");

            let drift_resp = sess
                .handle_message(&json!({
                    "jsonrpc":"2.0","id":3,"method":"tools/call",
                    "params":{"name":"tool__N__get","arguments":{"x":0}}
                }))
                .expect("call after creating tools/kayo.toml");
            assert_eq!(
                drift_resp["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "creating enclosing tools/kayo.toml must trigger -32001 drift: {drift_resp}"
            );

            let reloaded = sess
                .handle_message(&json!({
                    "jsonrpc":"2.0","id":4,"method":"tools/call",
                    "params":{"name":"tool__N__get","arguments":{"x":0,"allow_reload":true}}
                }))
                .expect("reload after creating tools/kayo.toml");
            assert_eq!(
                reloaded["result"]["structuredContent"]["result"],
                json!(101),
                "reloaded call must observe redirected crate::main: {reloaded}"
            );
        });

        // R2B-m5: dynamic MCP tool names exceeding 64 chars are truncated with stable 8-hex suffix.
        let p_long = tmp.path().join("mcp_long_name");
        fs::create_dir_all(p_long.join("src")).expect("mkdir src");
        fs::create_dir_all(p_long.join("tools")).expect("mkdir tools");
        fs::write(
            p_long.join("kayo.toml"),
            "[package]\nname = \"mcp-long-name\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nlongtool = \"tools/long.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p_long.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            p_long.join("tools/long.kayo"),
            "pub effect VeryLongCustomEffectInterfaceName {\n\
                 fn extremely_verbose_custom_rule_name_exceeding_sixty_four_chars_alpha(x: Str) -> Str;\n\
                 fn extremely_verbose_custom_rule_name_exceeding_sixty_four_chars_beta(x: Str) -> Str;\n\
             }\n\
             fn ra(x: Str) -> Str { \"A:\" ++ x }\n\
             fn rb(x: Str) -> Str { \"B:\" ++ x }\n\
             pub machine ExtremelyLongCustomToolHandlerMachineName : VeryLongCustomEffectInterfaceName {\n\
                 rule extremely_verbose_custom_rule_name_exceeding_sixty_four_chars_alpha = ra;\n\
                 rule extremely_verbose_custom_rule_name_exceeding_sixty_four_chars_beta = rb;\n\
             }\n",
        )
        .expect("write tools/long.kayo");

        let args_long = McpArgs {
            spec: Some(p_long.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args_long, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let list = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}))
                .expect("list");
            let dyn_names: Vec<String> = list["result"]["tools"]
                .as_array()
                .expect("tools")
                .iter()
                .filter_map(|t| t["name"].as_str().map(str::to_owned))
                .filter(|n| n.starts_with("tool__"))
                .collect();
            assert_eq!(dyn_names.len(), 2, "{dyn_names:?}");
            assert_ne!(dyn_names[0], dyn_names[1], "truncated long names must stay distinct: {dyn_names:?}");
            for name in &dyn_names {
                assert!(
                    name.len() <= MAX_MCP_TOOL_NAME_LEN,
                    "dynamic MCP tool name `{name}` exceeds {MAX_MCP_TOOL_NAME_LEN} chars ({})",
                    name.len()
                );
                let suffix = name.rsplit_once("__").map(|(_, s)| s).unwrap_or("");
                assert_eq!(
                    suffix.len(),
                    8,
                    "expected 8-hex BLAKE3 suffix on capped tool name `{name}`"
                );
                assert!(
                    suffix.chars().all(|c| c.is_ascii_hexdigit()),
                    "suffix must be hex on `{name}`"
                );
            }
        });
    }

    #[test]
    fn dap_builtin_effects_are_not_exposed_in_mcp_tools_list() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("dap_filtered");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"dap-filtered\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\ndap = \"tools/dap.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/dap.kayo"),
            "import kayo_dap::dap::{DebugView, DapFrame, DapLocal, DapStepInfo};\n\
             pub effect DebugResugar { fn resugar(s: Str) -> Str; }\n\
             pub effect DebugMoldableView { fn render(s: Str) -> Str; }\n\
             pub effect DebugMultiverse { fn label(s: Str) -> Str; }\n\
             pub effect CustomEcho { fn echo(s: Str) -> Str; }\n\
             fn mk_frames(step: DapStepInfo) -> List<DapFrame> {\n\
                 [new DapFrame {\n\
                     name: step.rule,\n\
                     uri: Option::None,\n\
                     source_digest: Option::None,\n\
                     span: Option::None,\n\
                     locals: [new DapLocal { name: \"rule\", value: step.rule, ty: Option::Some(\"Str\"), presentation: Option::None }],\n\
                     presentation: Option::None,\n\
                 }]\n\
             }\n\
             fn id_str(s: Str) -> Str { s }\n\
             pub machine DapHandler : DebugView { rule frames = mk_frames; }\n\
             pub machine ResugarHandler : DebugResugar { rule resugar = id_str; }\n\
             pub machine MoldableHandler : DebugMoldableView { rule render = id_str; }\n\
             pub machine MultiverseHandler : DebugMultiverse { rule label = id_str; }\n\
             pub machine EchoHandler : CustomEcho { rule echo = id_str; }\n",
        )
        .expect("write tools/dap.kayo");

        let args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let list = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}))
                .expect("list");
            let dyn_names: Vec<String> = list["result"]["tools"]
                .as_array()
                .expect("tools")
                .iter()
                .filter_map(|t| t["name"].as_str().map(str::to_owned))
                .filter(|n| n.starts_with("tool__"))
                .collect();
            assert_eq!(
                dyn_names,
                vec!["tool__EchoHandler__echo".to_owned()],
                "DAP effects must never leak into MCP tools/list: {dyn_names:?}"
            );
        });
    }
}
