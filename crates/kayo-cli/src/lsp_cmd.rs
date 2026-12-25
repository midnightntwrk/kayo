#![forbid(unsafe_code)]
//! `kayo lsp` (LSP 3.17 JSON-RPC server over stdio), sharing the incremental
//! [`WorkspaceEngine`] and [`GenericDslEngine`] with `kayo inspect`.

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as _;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};

use clap::Args;
use kayo_dsl::lang::cache::ArtifactCache;
use kayo_dsl::lang::core_ir::{CoreProgram, DeclNamespace};
use kayo_dsl::lang::ide::{
    CancelToken, CompletionCandidate, GenericDslEngine, IdeCapabilities, IdeCodeLens,
    IdeDiagnostic, IdeHover, IdeInlayHint, IdeLocation, IdeProviderError, IdeRange,
    IdeSemanticOutput, IdeSemanticProvider, IdeSymbol, IdeVerifyOverlayProvider, LineIndex,
    WorkspaceEngine, uri_to_local_path,
};
use kayo_dsl::lang::ide_native::NativeIdeProvider;
use kayo_dsl::lang::ide_provider::CoreEvalIdeProvider;
use kayo_dsl::lang::ide_verify::CachedVerifyOverlayProvider;
use kayo_lang_verify::lang::tool_provider::WasmToolLimits;
use kayo_lang_verify::lang::tool_registry::DiscoveredToolHandler;
use serde_json::{Map as JsonMap, Value, json};

use crate::CliError;
#[cfg(test)]
use crate::inspect_cmd::load_spec_engine_with_sandbox;
use crate::inspect_cmd::{
    LoadedSpecEngine, format_generic_document, load_spec_engine_with_options_confined,
    open_default_artifact_cache, read_bounded_utf8,
};
use crate::lsp_watch::{SpecReloadEvent, SpecWatcher};

/// JSON-RPC 2.0 `ParseError`.
const LSP_PARSE_ERROR: i32 = -32700;
/// JSON-RPC 2.0 `InvalidRequest`.
const LSP_INVALID_REQUEST: i32 = -32600;
/// JSON-RPC 2.0 `MethodNotFound`.
const LSP_METHOD_NOT_FOUND: i32 = -32601;
/// JSON-RPC 2.0 `InvalidParams`.
const LSP_INVALID_PARAMS: i32 = -32602;
/// JSON-RPC 2.0 `InternalError`.
const LSP_INTERNAL_ERROR: i32 = -32603;
/// LSP 3.17 `ServerNotInitialized`.
const LSP_SERVER_NOT_INITIALIZED: i32 = -32002;
/// JSON-RPC 2.0 / LSP 3.17 `RequestCancelled` error code.
const LSP_REQUEST_CANCELLED: i32 = -32800;
/// Maximum LSP frame body or header line length (64 MiB).
const MAX_LSP_FRAME_BYTES: usize = 64 * 1024 * 1024;
/// Advertised `workspace/executeCommand` command identifiers.
const LSP_EXECUTE_COMMANDS: &[&str] = &["kayo.proveLaw", "kayo.showProof", "kayo.showMutants"];

/// Semantic provider sandbox backend for `kayo lsp` and `kayo inspect`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, clap::ValueEnum)]
pub enum IdeSandbox {
    /// Persistent `-O2` native runner with automatic `CoreEval` fallback.
    #[default]
    Native,
    /// Direct `CoreEval` interpreter without native or Wasm compilation.
    Core,
    /// Sandboxed Wasmtime WebAssembly Component (`kayo:ide-provider@0.1.0`).
    Wasm,
}

/// Command-line arguments for `kayo lsp`.
#[derive(Debug, Args)]
pub struct LspArgs {
    /// Run LSP over standard input/output (default transport).
    #[arg(long, default_value_t = true)]
    pub stdio: bool,
    /// Optional `.kayo` specification or `kayo.toml` defining a DSL to launch a generic LSP.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations (`FMT-28a`).
    #[arg(long)]
    pub grammar: Option<String>,
    /// Explicit `[tools]` `IdeCore` handler name (`<Handler>` or `<tool>::<Handler>`) when `--spec` exports multiple `IdeCore` handlers.
    #[arg(long)]
    pub handler: Option<String>,
    /// Watch `--spec` files and hot-reload the generic DSL engine on changes.
    #[arg(long)]
    pub watch_spec: bool,
    /// Semantic provider sandbox backend (`native`, `core`, or `wasm`).
    #[arg(long, value_enum, default_value_t = IdeSandbox::Native)]
    pub sandbox: IdeSandbox,
    /// Optional per-call Wasmtime fuel ceiling when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_fuel: Option<u64>,
    /// Optional per-call Wasmtime linear-memory cap in bytes when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_max_memory_bytes: Option<usize>,
}

/// Validates that the selected [`IdeSandbox`] is supported by the current build.
pub(crate) fn validate_ide_sandbox(sandbox: IdeSandbox) -> Result<(), CliError> {
    if cfg!(not(feature = "wasm-hooks")) && sandbox == IdeSandbox::Wasm {
        return Err(CliError::InvalidArgument(
            "`--sandbox wasm` requires building `kayo-cli` with `--features wasm-hooks`".to_owned(),
        ));
    }
    Ok(())
}

fn hook_names_stateful_machine_rule(core: &CoreProgram, raw_name: &str) -> bool {
    let name = raw_name.trim();
    if name.is_empty() {
        return false;
    }
    if core.queries.iter().any(|q| q.name == name) || core.fns.iter().any(|f| f.name == name) {
        return false;
    }
    if let Some((machine_raw, rule_name)) = name.rsplit_once("::") {
        let m_trim = machine_raw.trim();
        let r_trim = rule_name.trim();
        return core.machines.iter().any(|m| {
            (m.name == m_trim || core.decl_modules.source_name(&m.name) == m_trim)
                && m.rules
                    .iter()
                    .any(|r| r.name == r_trim && r.else_of.is_none() && !r.is_autonomous())
        });
    }
    let _ = DeclNamespace::Machine;
    false
}

pub(crate) fn ide_spec_uses_stateful_machine_rule(
    core: &CoreProgram,
    ide_spec: &kayo_dsl::lang::manifest::IdeManifestSpec,
) -> bool {
    [
        ide_spec.diag.as_deref(),
        ide_spec.symbols.as_deref(),
        ide_spec.refs.as_deref(),
        ide_spec.hover.as_deref(),
    ]
    .into_iter()
    .flatten()
    .any(|h| hook_names_stateful_machine_rule(core, h))
}

struct StatefulRefusingIdeProvider {
    inner: CoreEvalIdeProvider,
    sandbox: IdeSandbox,
}

impl StatefulRefusingIdeProvider {
    const fn new(inner: CoreEvalIdeProvider, sandbox: IdeSandbox) -> Self {
        Self { inner, sandbox }
    }

    fn refusal(&self) -> IdeProviderError {
        let label = match self.sandbox {
            IdeSandbox::Native => "native",
            IdeSandbox::Wasm => "wasm",
            IdeSandbox::Core => "core",
        };
        IdeProviderError::Unsupported(format!(
            "stateful IDE tool handler cannot execute under strict `--sandbox {label}`; re-run with `--sandbox core`"
        ))
    }
}

impl IdeSemanticProvider for StatefulRefusingIdeProvider {
    fn capabilities(&self) -> IdeCapabilities {
        self.inner.capabilities()
    }

    fn analyze(
        &self,
        _docs: &BTreeMap<String, String>,
        _focus_uri: Option<&str>,
        _cancel: &CancelToken,
    ) -> Result<IdeSemanticOutput, IdeProviderError> {
        Err(self.refusal())
    }

    fn hover(
        &self,
        _docs: &BTreeMap<String, String>,
        _uri: &str,
        _line: u32,
        _col: u32,
        _cancel: &CancelToken,
    ) -> Result<Option<IdeHover>, IdeProviderError> {
        Err(self.refusal())
    }

    fn eval_query(
        &self,
        _query_name: &str,
        _args: &[Value],
        _cancel: &CancelToken,
    ) -> Result<Value, IdeProviderError> {
        Err(self.refusal())
    }
}

/// Builds an [`IdeSemanticProvider`] for the requested [`IdeSandbox`] and optional Wasm limits.
pub(crate) fn build_ide_semantic_provider(
    core: Arc<CoreProgram>,
    ide_spec: Option<kayo_dsl::lang::manifest::IdeManifestSpec>,
    spec_name: String,
    sandbox: IdeSandbox,
    wasm_fuel: Option<u64>,
    wasm_max_memory_bytes: Option<usize>,
) -> Result<Arc<dyn IdeSemanticProvider>, CliError> {
    validate_ide_sandbox(sandbox)?;
    if ide_spec
        .as_ref()
        .is_some_and(|spec| ide_spec_uses_stateful_machine_rule(&core, spec))
        && sandbox != IdeSandbox::Core
    {
        let inner = CoreEvalIdeProvider::new(core, ide_spec, spec_name);
        return Ok(Arc::new(StatefulRefusingIdeProvider::new(inner, sandbox)));
    }
    match sandbox {
        IdeSandbox::Native => Ok(Arc::new(NativeIdeProvider::new(core, ide_spec, spec_name))),
        IdeSandbox::Core => Ok(Arc::new(CoreEvalIdeProvider::new(
            core, ide_spec, spec_name,
        ))),
        IdeSandbox::Wasm => {
            #[cfg(feature = "wasm-hooks")]
            {
                let mut provider = kayo_dsl::lang::ide_wasm::WasmComponentIdeProvider::new(
                    core, ide_spec, spec_name,
                )
                .with_strict_sandbox(true);
                if wasm_fuel.is_some() || wasm_max_memory_bytes.is_some() {
                    let fuel = wasm_fuel
                        .unwrap_or(kayo_dsl::lang::ide_wasm::DEFAULT_IDE_WASM_FUEL_PER_CALL);
                    let max_memory_bytes = wasm_max_memory_bytes
                        .unwrap_or(kayo_dsl::lang::ide_wasm::DEFAULT_IDE_WASM_MAX_MEMORY_BYTES);
                    provider = provider.with_limits(fuel, max_memory_bytes);
                }
                Ok(Arc::new(provider))
            }
            #[cfg(not(feature = "wasm-hooks"))]
            {
                let _ = (core, ide_spec, spec_name, wasm_fuel, wasm_max_memory_bytes);
                Err(CliError::InvalidArgument(
                    "`--sandbox wasm` requires building `kayo-cli` with `--features wasm-hooks`"
                        .to_owned(),
                ))
            }
        }
    }
}

/// Runs `kayo lsp --stdio` until the client sends `exit` or closes stdin.
///
/// Returns `Ok(true)` when a clean LSP `shutdown` preceded `exit` (process exit code 0), or
/// `Ok(false)` when `exit` arrived without `shutdown` (process exit code 1 per LSP 3.17).
///
/// # Errors
/// Returns [`CliError`] on invalid `--spec` / `--watch-spec` / `--sandbox` or fatal stdio errors.
pub fn run_lsp(args: &LspArgs) -> Result<bool, CliError> {
    if args.watch_spec && args.spec.is_none() {
        return Err(CliError::InvalidArgument(
            "`--watch-spec` requires `--spec <spec>`".to_owned(),
        ));
    }
    validate_ide_sandbox(args.sandbox)?;
    kayo_dsl::lang::prove::register_ide_law_prover();

    // Construct SpecWatcher BEFORE loading the initial engine so edits arriving during startup
    // elaboration are detected on the first watch poll (zero startup race).
    let watcher = if args.watch_spec {
        args.spec.as_ref().map(|p| {
            SpecWatcher::new(p.clone(), args.grammar.clone())
                .with_handler(args.handler.clone())
                .with_sandbox(args.sandbox, args.wasm_fuel, args.wasm_max_memory_bytes)
        })
    } else {
        None
    };

    let loaded = load_generic_loaded_with_sandbox(
        args.spec.as_deref(),
        args.grammar.as_deref(),
        args.handler.as_deref(),
        args.sandbox,
        args.wasm_fuel,
        args.wasm_max_memory_bytes,
    )?;
    let (generic, generic_verify, generic_format_fn, generic_format_tool) = match loaded {
        Some(l) => (
            Some(l.engine),
            Some(l.verify),
            l.ide_format_fn,
            l.ide_format_tool,
        ),
        None => (None, None, None, None),
    };

    let stdout = io::stdout();
    let mut reader = BufReader::new(io::stdin());
    let mut writer = stdout.lock();
    serve_lsp_loop_with_watcher(
        &mut reader,
        &mut writer,
        generic,
        generic_verify,
        generic_format_fn,
        generic_format_tool,
        watcher,
        args.sandbox,
        args.wasm_fuel,
        args.wasm_max_memory_bytes,
    )
}

#[cfg(test)]
pub(crate) fn load_generic_engine(
    spec: Option<&Path>,
    grammar_name: Option<&str>,
) -> Result<Option<GenericDslEngine>, CliError> {
    load_generic_loaded_with_sandbox(spec, grammar_name, None, IdeSandbox::Native, None, None)
        .map(|opt| opt.map(|l| l.engine))
}

fn load_generic_loaded_with_sandbox(
    spec: Option<&Path>,
    grammar_name: Option<&str>,
    handler_name: Option<&str>,
    sandbox: IdeSandbox,
    wasm_fuel: Option<u64>,
    wasm_max_memory_bytes: Option<usize>,
) -> Result<Option<LoadedSpecEngine>, CliError> {
    validate_ide_sandbox(sandbox)?;
    let Some(spec_path) = spec else {
        if grammar_name.is_some() {
            return Err(CliError::InvalidArgument(
                "`--grammar <Name>` requires `--spec <spec>`".to_owned(),
            ));
        }
        if handler_name.is_some() {
            return Err(CliError::InvalidArgument(
                "`--handler <Name>` requires `--spec <spec>`".to_owned(),
            ));
        }
        return Ok(None);
    };
    load_spec_engine_with_options_confined(
        spec_path,
        grammar_name,
        handler_name,
        sandbox,
        wasm_fuel,
        wasm_max_memory_bytes,
        None,
    )
    .map(Some)
}

enum QueuedItem {
    Message(QueuedMsg),
    ParseError(String),
    InvalidFrame(String),
}

struct QueuedMsg {
    msg: Value,
    method: String,
    id: Option<Value>,
    cancel: CancelToken,
}

#[derive(Default)]
struct DispatchQueue {
    queue: VecDeque<QueuedItem>,
    in_flight: BTreeMap<String, CancelToken>,
    active_did_change: Option<(String, CancelToken)>,
    eof: bool,
    read_err: Option<CliError>,
}

fn id_key(id: &Value) -> String {
    id.to_string()
}

/// Core JSON-RPC 2.0 / LSP 3.17 framing & dispatch loop (testable over in-memory buffers).
#[cfg(test)]
fn serve_lsp_loop<R: BufRead + Send, W: Write>(
    reader: &mut R,
    writer: &mut W,
    generic: Option<GenericDslEngine>,
) -> Result<bool, CliError> {
    serve_lsp_loop_with_watcher(
        reader,
        writer,
        generic,
        None,
        None,
        None,
        None,
        IdeSandbox::Native,
        None,
        None,
    )
}

#[cfg(test)]
fn serve_lsp_loop_loaded<R: BufRead + Send, W: Write>(
    reader: &mut R,
    writer: &mut W,
    loaded: LoadedSpecEngine,
) -> Result<bool, CliError> {
    serve_lsp_loop_with_watcher(
        reader,
        writer,
        Some(loaded.engine),
        Some(loaded.verify),
        loaded.ide_format_fn,
        loaded.ide_format_tool,
        None,
        loaded.sandbox,
        loaded.wasm_fuel,
        loaded.wasm_max_memory_bytes,
    )
}

#[derive(Default)]
struct DynamicCapSlot {
    dynamic_registration: bool,
    advertised: bool,
    static_advertised: bool,
    live_reg_id: Option<String>,
}

#[derive(Default)]
struct RefreshState {
    codelens_refresh_support: bool,
    inlay_hint_refresh_support: bool,
    formatting: DynamicCapSlot,
    range_formatting: DynamicCapSlot,
    formatting_reg_counter: u64,
    next_server_req_id: u64,
}

impl RefreshState {
    fn next_id(&mut self) -> u64 {
        self.next_server_req_id = self.next_server_req_id.saturating_add(1);
        self.next_server_req_id
    }

    fn send_codelens_refresh<W: Write>(&mut self, writer: &mut W) -> Result<(), CliError> {
        if !self.codelens_refresh_support {
            return Ok(());
        }
        let id = self.next_id();
        write_lsp_message(
            writer,
            &json!({
                "jsonrpc": "2.0",
                "id": id,
                "method": "workspace/codeLens/refresh",
            }),
        )
    }

    fn send_inlay_hint_refresh<W: Write>(&mut self, writer: &mut W) -> Result<(), CliError> {
        if !self.inlay_hint_refresh_support {
            return Ok(());
        }
        let id = self.next_id();
        write_lsp_message(
            writer,
            &json!({
                "jsonrpc": "2.0",
                "id": id,
                "method": "workspace/inlayHint/refresh",
            }),
        )
    }

    fn sync_slot<W: Write>(
        &mut self,
        writer: &mut W,
        is_range: bool,
        lsp_method: &str,
        id_prefix: &str,
        next_enabled: bool,
    ) -> Result<bool, CliError> {
        let slot = if is_range {
            &self.range_formatting
        } else {
            &self.formatting
        };
        if next_enabled == slot.advertised {
            return Ok(false);
        }
        let dynamic_registration = slot.dynamic_registration;
        let static_advertised = slot.static_advertised;

        if next_enabled {
            if static_advertised {
                let slot = if is_range {
                    &mut self.range_formatting
                } else {
                    &mut self.formatting
                };
                slot.advertised = true;
                return Ok(false);
            }
            if dynamic_registration {
                let req_id = self.next_id();
                self.formatting_reg_counter = self.formatting_reg_counter.saturating_add(1);
                let registration_id = format!("{id_prefix}-{}", self.formatting_reg_counter);
                write_lsp_message(
                    writer,
                    &json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "method": "client/registerCapability",
                        "params": {
                            "registrations": [{
                                "id": registration_id,
                                "method": lsp_method,
                            }]
                        }
                    }),
                )?;
                let slot = if is_range {
                    &mut self.range_formatting
                } else {
                    &mut self.formatting
                };
                slot.live_reg_id = Some(registration_id);
                slot.advertised = true;
                return Ok(false);
            }
            let slot = if is_range {
                &mut self.range_formatting
            } else {
                &mut self.formatting
            };
            slot.advertised = true;
            return Ok(true);
        }

        let live_id = {
            let slot = if is_range {
                &mut self.range_formatting
            } else {
                &mut self.formatting
            };
            slot.advertised = false;
            slot.live_reg_id.take()
        };
        if let Some(registration_id) = live_id {
            let req_id = self.next_id();
            write_lsp_message(
                writer,
                &json!({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "method": "client/unregisterCapability",
                    "params": {
                        "unregisterations": [{
                            "id": registration_id,
                            "method": lsp_method,
                        }]
                    }
                }),
            )?;
            return Ok(false);
        }
        Ok(true)
    }

    fn sync_formatting_capabilities<W: Write>(
        &mut self,
        writer: &mut W,
        has_grammar: bool,
        has_ide_format: bool,
    ) -> Result<(), CliError> {
        let next_fmt = has_grammar || has_ide_format;
        let next_range_fmt = has_grammar && !has_ide_format;
        let fmt_restart = self.sync_slot(
            writer,
            false,
            "textDocument/formatting",
            "kayo-fmt",
            next_fmt,
        )?;
        let range_restart = self.sync_slot(
            writer,
            true,
            "textDocument/rangeFormatting",
            "kayo-range-fmt",
            next_range_fmt,
        )?;
        if fmt_restart || range_restart {
            write_lsp_message(
                writer,
                &json!({
                    "jsonrpc": "2.0",
                    "method": "window/showMessage",
                    "params": {
                        "type": 2,
                        "message": "kayo lsp --watch-spec: formatting capability changed after spec reload; restart the language server so the client picks up updated formatting capabilities",
                    }
                }),
            )?;
        }
        Ok(())
    }
}

fn extract_workspace_roots(params: &Value) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if let Some(folders) = params.get("workspaceFolders").and_then(Value::as_array) {
        for folder in folders {
            if let Some(uri) = folder.get("uri").and_then(Value::as_str)
                && let Some(path) = uri_to_local_path(uri)
            {
                roots.push(path);
            }
        }
    }
    if roots.is_empty() {
        if let Some(root_uri) = params.get("rootUri").and_then(Value::as_str)
            && let Some(path) = uri_to_local_path(root_uri)
        {
            roots.push(path);
        } else if let Some(root_path) = params.get("rootPath").and_then(Value::as_str)
            && !root_path.is_empty()
        {
            roots.push(PathBuf::from(root_path));
        }
    }
    roots
}

/// Core JSON-RPC 2.0 / LSP 3.17 framing & dispatch loop with cooperative cancellation, rapid
/// `didChange` preemption, and optional `--watch-spec` hot-reload.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "complete LSP 3.17 request/notification dispatcher with cooperative cancellation and hot-reload"
)]
fn serve_lsp_loop_with_watcher<R: BufRead + Send, W: Write>(
    reader: &mut R,
    writer: &mut W,
    mut generic: Option<GenericDslEngine>,
    mut generic_verify: Option<Arc<CachedVerifyOverlayProvider>>,
    mut generic_format_fn: Option<String>,
    mut generic_format_tool: Option<DiscoveredToolHandler>,
    mut watcher: Option<SpecWatcher>,
    sandbox: IdeSandbox,
    wasm_fuel: Option<u64>,
    wasm_max_memory_bytes: Option<usize>,
) -> Result<bool, CliError> {
    let shared = Arc::new((Mutex::new(DispatchQueue::default()), Condvar::new()));

    std::thread::scope(|scope| {
        let reader_shared = Arc::clone(&shared);
        scope.spawn(move || {
            loop {
                match read_lsp_outcome(reader) {
                    Ok(LspReadOutcome::Message(msg)) => {
                        // Ignore incoming JSON-RPC response frames (have `id`, no `method`) to
                        // avoid ping-pong on server-to-client `workspace/*/refresh` requests.
                        if msg.get("method").is_none() && msg.get("id").is_some() {
                            continue;
                        }
                        let method = msg
                            .get("method")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_owned();
                        if method == "$/cancelRequest" {
                            if let Some(target_id) = msg.pointer("/params/id") {
                                let key = id_key(target_id);
                                let guard = reader_shared
                                    .0
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                                if let Some(tok) = guard.in_flight.get(&key) {
                                    tok.cancel();
                                }
                                for item in &guard.queue {
                                    if let QueuedItem::Message(qm) = item
                                        && qm.id.as_ref().is_some_and(|i| id_key(i) == key)
                                    {
                                        qm.cancel.cancel();
                                    }
                                }
                            }
                            continue;
                        }
                        let is_exit = method == "exit";
                        let id = msg.get("id").cloned();
                        let cancel = CancelToken::new();
                        {
                            let mut guard = reader_shared
                                .0
                                .lock()
                                .unwrap_or_else(std::sync::PoisonError::into_inner);
                            if method == "textDocument/didChange"
                                && guard.queue.iter().all(|q| {
                                    matches!(
                                        q,
                                        QueuedItem::Message(qm)
                                            if qm.id.is_none()
                                                && qm.method == "textDocument/didChange"
                                    )
                                })
                                && let Some(uri) = msg
                                    .pointer("/params/textDocument/uri")
                                    .and_then(Value::as_str)
                                && let Some((active_uri, active_tok)) = &guard.active_did_change
                                && active_uri == uri
                            {
                                active_tok.cancel();
                            }
                            guard.queue.push_back(QueuedItem::Message(QueuedMsg {
                                msg,
                                method,
                                id,
                                cancel,
                            }));
                            drop(guard);
                            reader_shared.1.notify_one();
                        }
                        if is_exit {
                            break;
                        }
                    }
                    Ok(LspReadOutcome::ParseError(detail)) => {
                        let mut guard = reader_shared
                            .0
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner);
                        guard.queue.push_back(QueuedItem::ParseError(detail));
                        drop(guard);
                        reader_shared.1.notify_one();
                    }
                    Ok(LspReadOutcome::InvalidFrame(detail)) => {
                        let mut guard = reader_shared
                            .0
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner);
                        guard.queue.push_back(QueuedItem::InvalidFrame(detail));
                        guard.eof = true;
                        drop(guard);
                        reader_shared.1.notify_one();
                        break;
                    }
                    Ok(LspReadOutcome::Eof) => {
                        let mut guard = reader_shared
                            .0
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner);
                        guard.eof = true;
                        drop(guard);
                        reader_shared.1.notify_one();
                        break;
                    }
                    Err(err) => {
                        let mut guard = reader_shared
                            .0
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner);
                        guard.read_err = Some(err);
                        guard.eof = true;
                        drop(guard);
                        reader_shared.1.notify_one();
                        break;
                    }
                }
            }
        });

        let mut workspace = WorkspaceEngine::new();
        let mut workspace_roots: Vec<PathBuf> = Vec::new();
        let artifact_cache = open_default_artifact_cache();
        let mut workspace_verify: BTreeMap<String, (String, Arc<CachedVerifyOverlayProvider>)> =
            BTreeMap::new();
        let mut open_docs: BTreeMap<String, String> = BTreeMap::new();
        let mut last_published_diags: BTreeMap<String, Vec<IdeDiagnostic>> = BTreeMap::new();
        let mut initialized = false;
        let mut shutdown_requested = false;
        let mut refresh_state = RefreshState::default();

        loop {
            if let Some(spec_watcher) = watcher.as_mut() {
                handle_spec_watcher_poll(
                    spec_watcher,
                    &mut generic,
                    &mut generic_verify,
                    &mut generic_format_fn,
                    &mut generic_format_tool,
                    &open_docs,
                    &mut last_published_diags,
                    &mut refresh_state,
                    sandbox,
                    writer,
                )?;
            }

            let next = {
                let mut guard = shared
                    .0
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                loop {
                    if let Some(item) = guard.queue.pop_front() {
                        if let QueuedItem::Message(qm) = item {
                            if let Some(req_id) = &qm.id {
                                guard
                                    .in_flight
                                    .insert(id_key(req_id), qm.cancel.clone());
                            }
                            if qm.method == "textDocument/didChange"
                                && let Some(uri) = qm
                                    .msg
                                    .pointer("/params/textDocument/uri")
                                    .and_then(Value::as_str)
                            {
                                // Coalesce consecutive rapid `didChange` notifications for the same URI.
                                if let Some(QueuedItem::Message(front)) = guard.queue.front()
                                    && front.method == "textDocument/didChange"
                                    && front
                                        .msg
                                        .pointer("/params/textDocument/uri")
                                        .and_then(Value::as_str)
                                        == Some(uri)
                                {
                                    qm.cancel.cancel();
                                    continue;
                                }
                                guard.active_did_change = Some((uri.to_owned(), qm.cancel.clone()));
                            }
                            break Some(QueuedItem::Message(qm));
                        }
                        break Some(item);
                    }
                    if let Some(err) = guard.read_err.take() {
                        return Err(err);
                    }
                    if guard.eof {
                        break None;
                    }
                    if let Some(spec_watcher) = watcher.as_ref() {
                        let wait = spec_watcher.poll_interval();
                        let (next_guard, _) = shared
                            .1
                            .wait_timeout(guard, wait)
                            .unwrap_or_else(std::sync::PoisonError::into_inner);
                        guard = next_guard;
                        if guard.queue.is_empty() && !guard.eof {
                            break None;
                        }
                    } else {
                        guard = shared
                            .1
                            .wait(guard)
                            .unwrap_or_else(std::sync::PoisonError::into_inner);
                    }
                }
            };

            let Some(queued) = next else {
                let done = {
                    let guard = shared
                        .0
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    guard.eof && guard.queue.is_empty()
                };
                if done {
                    break;
                }
                continue;
            };

            let item = match queued {
                QueuedItem::ParseError(detail) => {
                    write_lsp_error(
                        writer,
                        &Value::Null,
                        LSP_PARSE_ERROR,
                        &format!("Parse error: {detail}"),
                    )?;
                    continue;
                }
                QueuedItem::InvalidFrame(detail) => {
                    write_lsp_error(
                        writer,
                        &Value::Null,
                        LSP_INVALID_REQUEST,
                        &format!("Invalid frame: {detail}"),
                    )?;
                    break;
                }
                QueuedItem::Message(qm) => qm,
            };

            let method = item.method;
            let id = item.id;
            let cancel = item.cancel;
            let params = item.msg.get("params").cloned().unwrap_or(Value::Null);

            let cleanup_result = (|| -> Result<bool, CliError> {
                if cancel.is_cancelled() {
                    if let Some(req_id) = &id {
                        write_cancelled_response(writer, req_id)?;
                    }
                    return Ok(false);
                }

                if method == "exit" {
                    return Ok(true);
                }

                if !initialized && method != "initialize" {
                    if let Some(req_id) = &id {
                        write_lsp_error(
                            writer,
                            req_id,
                            LSP_SERVER_NOT_INITIALIZED,
                            "Server not initialized",
                        )?;
                    }
                    return Ok(false);
                }

                if shutdown_requested {
                    if let Some(req_id) = &id {
                        write_lsp_error(
                            writer,
                            req_id,
                            LSP_INVALID_REQUEST,
                            "Server is shutting down",
                        )?;
                    }
                    return Ok(false);
                }

                match method.as_str() {
                    "initialize" => {
                        if initialized {
                            if let Some(req_id) = &id {
                                write_lsp_error(
                                    writer,
                                    req_id,
                                    LSP_INVALID_REQUEST,
                                    "Server already initialized",
                                )?;
                            }
                        } else {
                            initialized = true;
                            refresh_state.codelens_refresh_support = params
                                .pointer("/capabilities/workspace/codeLens/refreshSupport")
                                .and_then(Value::as_bool)
                                .unwrap_or(false);
                            refresh_state.inlay_hint_refresh_support = params
                                .pointer("/capabilities/workspace/inlayHint/refreshSupport")
                                .and_then(Value::as_bool)
                                .unwrap_or(false);
                            refresh_state.formatting.dynamic_registration = params
                                .pointer("/capabilities/textDocument/formatting/dynamicRegistration")
                                .and_then(Value::as_bool)
                                .unwrap_or(false);
                            refresh_state.range_formatting.dynamic_registration = params
                                .pointer("/capabilities/textDocument/rangeFormatting/dynamicRegistration")
                                .and_then(Value::as_bool)
                                .unwrap_or(false);
                            let has_ide_format =
                                generic_format_fn.is_some() || generic_format_tool.is_some();
                            let has_grammar =
                                generic.as_ref().is_none_or(|g| g.capabilities().has_grammar);
                            refresh_state.formatting.advertised = has_grammar || has_ide_format;
                            refresh_state.formatting.static_advertised =
                                refresh_state.formatting.advertised;
                            refresh_state.range_formatting.advertised =
                                has_grammar && !has_ide_format;
                            refresh_state.range_formatting.static_advertised =
                                refresh_state.range_formatting.advertised;
                            workspace_roots = extract_workspace_roots(&params);
                            workspace.set_workspace_roots(workspace_roots.clone());
                            let result =
                                build_initialize_result(generic.as_ref(), has_ide_format);
                            if let Some(req_id) = &id {
                                write_lsp_result_or_cancel(writer, req_id, &cancel, &result)?;
                            }
                        }
                    }
                    "initialized" => {}
                    "workspace/didChangeWorkspaceFolders" => {
                        if let Some(removed) =
                            params.pointer("/event/removed").and_then(Value::as_array)
                        {
                            for folder in removed {
                                if let Some(uri) = folder.get("uri").and_then(Value::as_str)
                                    && let Some(path) = uri_to_local_path(uri)
                                {
                                    let canon = std::fs::canonicalize(&path).unwrap_or(path);
                                    workspace_roots.retain(|r| {
                                        let cr = std::fs::canonicalize(r).unwrap_or_else(|_| r.clone());
                                        cr != canon
                                    });
                                }
                            }
                        }
                        if let Some(added) =
                            params.pointer("/event/added").and_then(Value::as_array)
                        {
                            for folder in added {
                                if let Some(uri) = folder.get("uri").and_then(Value::as_str)
                                    && let Some(path) = uri_to_local_path(uri)
                                {
                                    workspace_roots.push(path);
                                }
                            }
                        }
                        workspace.set_workspace_roots(workspace_roots.clone());
                    }
                    "shutdown" => {
                        shutdown_requested = true;
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &Value::Null)?;
                        }
                    }
                    "textDocument/didOpen" => {
                        if let (Some(uri), Some(text)) = (
                            params
                                .pointer("/textDocument/uri")
                                .and_then(Value::as_str),
                            params
                                .pointer("/textDocument/text")
                                .and_then(Value::as_str),
                        ) {
                            open_docs.insert(uri.to_owned(), text.to_owned());
                            let (src_text, diags) = if let Some(g) = &mut generic {
                                let d = g.update_document_with_cancel(
                                    uri,
                                    text.to_owned(),
                                    cancel.clone(),
                                );
                                (g.source_text(uri).unwrap_or(text).to_owned(), d)
                            } else {
                                let snap = workspace.update_document(uri, text.to_owned());
                                (snap.text.clone(), snap.diagnostics.clone())
                            };
                            if !cancel.is_cancelled() {
                                publish_diagnostics(
                                    writer,
                                    uri,
                                    &src_text,
                                    &diags,
                                    generic.as_ref(),
                                    &workspace,
                                    sandbox,
                                )?;
                                last_published_diags.insert(uri.to_owned(), diags);
                                republish_changed_open_diagnostics(
                                    writer,
                                    Some(uri),
                                    &open_docs,
                                    &mut last_published_diags,
                                    generic.as_ref(),
                                    &workspace,
                                    sandbox,
                                )?;
                            }
                        }
                    }
                    "textDocument/didChange" => {
                        if let Some(uri) = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            && let Some(text) = params
                                .get("contentChanges")
                                .and_then(Value::as_array)
                                .and_then(|arr| arr.last())
                                .and_then(|c| c.get("text"))
                                .and_then(Value::as_str)
                        {
                            open_docs.insert(uri.to_owned(), text.to_owned());
                            let (src_text, diags) = if let Some(g) = &mut generic {
                                let d = g.update_document_with_cancel(
                                    uri,
                                    text.to_owned(),
                                    cancel.clone(),
                                );
                                (g.source_text(uri).unwrap_or(text).to_owned(), d)
                            } else {
                                let snap = workspace.update_document(uri, text.to_owned());
                                (snap.text.clone(), snap.diagnostics.clone())
                            };
                            if !cancel.is_cancelled() {
                                publish_diagnostics(
                                    writer,
                                    uri,
                                    &src_text,
                                    &diags,
                                    generic.as_ref(),
                                    &workspace,
                                    sandbox,
                                )?;
                                last_published_diags.insert(uri.to_owned(), diags);
                                republish_changed_open_diagnostics(
                                    writer,
                                    Some(uri),
                                    &open_docs,
                                    &mut last_published_diags,
                                    generic.as_ref(),
                                    &workspace,
                                    sandbox,
                                )?;
                            }
                        }
                    }
                    "textDocument/didClose" => {
                        if let Some(uri) = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                        {
                            open_docs.remove(uri);
                            last_published_diags.remove(uri);
                            workspace_verify.remove(uri);
                            if let Some(g) = &mut generic {
                                g.close_document(uri);
                            } else {
                                workspace.close_document(uri);
                            }
                            publish_diagnostics(
                                writer,
                                uri,
                                "",
                                &[],
                                generic.as_ref(),
                                &workspace,
                                sandbox,
                            )?;
                            republish_changed_open_diagnostics(
                                writer,
                                None,
                                &open_docs,
                                &mut last_published_diags,
                                generic.as_ref(),
                                &workspace,
                                sandbox,
                            )?;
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
                        let lsp_syms: Vec<Value> =
                            syms.iter().map(|s| symbol_to_lsp(src_text, s)).collect();
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(
                                writer,
                                req_id,
                                &cancel,
                                &Value::Array(lsp_syms),
                            )?;
                        }
                    }
                    "textDocument/hover" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let src_text = lookup_open_source(uri, generic.as_ref(), &workspace);
                        let (line0, col0_utf16) = lsp_position_0based_utf16(&params);
                        let hover = if let Some(g) = &generic {
                            g.hover_utf16_with_cancel(uri, line0, col0_utf16, &cancel)
                        } else {
                            let (line, col) = kayo_dsl::lang::syntax_tree::utf16_pos_to_line_col(
                                src_text, line0, col0_utf16,
                            );
                            workspace.hover(uri, line, col, false, None)
                        };
                        let result = hover.map_or(Value::Null, |h| {
                            json!({
                                "contents": { "kind": "markdown", "value": h.markdown },
                                "range": range_to_lsp(src_text, h.range),
                            })
                        });
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &result)?;
                        }
                    }
                    "textDocument/definition" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let src_text = lookup_open_source(uri, generic.as_ref(), &workspace);
                        let (line, col) = lsp_position_1based(src_text, &params);
                        let def = if let Some(g) = &generic {
                            g.goto_definition(uri, line, col)
                        } else {
                            workspace.goto_definition(uri, line, col)
                        };
                        let result = def.map_or(Value::Null, |loc| {
                            location_to_lsp(&loc, generic.as_ref(), &workspace, sandbox)
                        });
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &result)?;
                        }
                    }
                    "textDocument/references" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let include_declaration = params
                            .pointer("/context/includeDeclaration")
                            .and_then(Value::as_bool)
                            .unwrap_or(true);
                        let src_text = lookup_open_source(uri, generic.as_ref(), &workspace);
                        let (line, col) = lsp_position_1based(src_text, &params);
                        let locs = if let Some(g) = &generic {
                            g.references(uri, line, col, include_declaration)
                        } else {
                            let mut refs = workspace.references(uri, line, col);
                            if !include_declaration
                                && let Some(def) = workspace.goto_definition(uri, line, col)
                            {
                                refs.retain(|loc| !(loc.uri == def.uri && loc.range == def.range));
                            }
                            refs
                        };
                        let lsp_locs: Vec<Value> = locs
                            .iter()
                            .map(|loc| {
                                location_to_lsp(loc, generic.as_ref(), &workspace, sandbox)
                            })
                            .collect();
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(
                                writer,
                                req_id,
                                &cancel,
                                &Value::Array(lsp_locs),
                            )?;
                        }
                    }
                    "textDocument/rename" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let new_name = params.get("newName").and_then(Value::as_str).unwrap_or("");
                        let src_text = lookup_open_source(uri, generic.as_ref(), &workspace);
                        let (line, col) = lsp_position_1based(src_text, &params);
                        if new_name.is_empty() {
                            if let Some(req_id) = &id {
                                write_lsp_error(
                                    writer,
                                    req_id,
                                    LSP_INVALID_PARAMS,
                                    "rename `newName` must be non-empty",
                                )?;
                            }
                        } else if let Some(g) = &generic {
                            match g.try_rename_edits(uri, line, col, new_name) {
                                Ok(edits_by_uri) => {
                                    let result = rename_map_to_lsp(
                                        edits_by_uri,
                                        generic.as_ref(),
                                        &workspace,
                                        sandbox,
                                    );
                                    if let Some(req_id) = &id {
                                        write_lsp_result_or_cancel(
                                            writer, req_id, &cancel, &result,
                                        )?;
                                    }
                                }
                                Err(reason) => {
                                    if let Some(req_id) = &id {
                                        write_lsp_error(
                                            writer,
                                            req_id,
                                            LSP_INVALID_PARAMS,
                                            &reason,
                                        )?;
                                    }
                                }
                            }
                        } else {
                            match workspace.rename_edits(uri, line, col, new_name) {
                                Ok(edits_by_uri) => {
                                    let result = rename_map_to_lsp(
                                        edits_by_uri,
                                        generic.as_ref(),
                                        &workspace,
                                        sandbox,
                                    );
                                    if let Some(req_id) = &id {
                                        write_lsp_result_or_cancel(
                                            writer, req_id, &cancel, &result,
                                        )?;
                                    }
                                }
                                Err(reason) => {
                                    if let Some(req_id) = &id {
                                        write_lsp_error(
                                            writer,
                                            req_id,
                                            LSP_INVALID_PARAMS,
                                            &reason,
                                        )?;
                                    }
                                }
                            }
                        }
                    }
                    "textDocument/completion" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let src_text = lookup_open_source(uri, generic.as_ref(), &workspace);
                        let (line, col) = lsp_position_1based(src_text, &params);
                        let items: Vec<Value> = if let Some(g) = &generic {
                            g.completion(uri, line, col)
                                .iter()
                                .map(completion_to_lsp)
                                .collect()
                        } else {
                            workspace_completion_items(&workspace, uri)
                        };
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(
                                writer,
                                req_id,
                                &cancel,
                                &Value::Array(items),
                            )?;
                        }
                    }
                    "textDocument/codeLens" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let src_text = lookup_open_source(uri, generic.as_ref(), &workspace);
                        let lenses: Vec<IdeCodeLens> = if let Some(g) = &generic {
                            if let Some(v) = &generic_verify {
                                v.code_lenses(uri, src_text, &cancel).unwrap_or_default()
                            } else {
                                g.code_lenses(uri)
                            }
                        } else {
                            workspace_code_lenses(
                                &workspace,
                                &mut workspace_verify,
                                artifact_cache.as_ref(),
                                uri,
                                &cancel,
                            )
                        };
                        let lsp_lenses: Vec<Value> = lenses
                            .iter()
                            .map(|lens| code_lens_to_lsp(src_text, lens))
                            .collect();
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(
                                writer,
                                req_id,
                                &cancel,
                                &Value::Array(lsp_lenses),
                            )?;
                        }
                    }
                    "textDocument/inlayHint" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let src_text = lookup_open_source(uri, generic.as_ref(), &workspace);
                        let hints: Vec<IdeInlayHint> = if let Some(g) = &generic {
                            if let Some(v) = &generic_verify {
                                v.inlay_hints(uri, src_text, &cancel).unwrap_or_default()
                            } else {
                                g.inlay_hints(uri)
                            }
                        } else {
                            workspace_inlay_hints(
                                &workspace,
                                &mut workspace_verify,
                                artifact_cache.as_ref(),
                                uri,
                                &cancel,
                            )
                        };
                        let req_start_line = params
                            .pointer("/range/start/line")
                            .and_then(Value::as_u64)
                            .and_then(|v| u32::try_from(v).ok());
                        let req_end_line = params
                            .pointer("/range/end/line")
                            .and_then(Value::as_u64)
                            .and_then(|v| u32::try_from(v).ok());
                        let src_index = LineIndex::new(src_text);
                        let lsp_hints: Vec<Value> = hints
                            .iter()
                            .filter_map(|hint| {
                                let (l0, c0) = position_to_lsp(
                                    Some((src_text, &src_index)),
                                    hint.line,
                                    hint.col,
                                );
                                if let Some(sl) = req_start_line
                                    && l0 < sl
                                {
                                    return None;
                                }
                                if let Some(el) = req_end_line
                                    && l0 > el
                                {
                                    return None;
                                }
                                Some(inlay_hint_to_lsp(l0, c0, hint))
                            })
                            .collect();
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(
                                writer,
                                req_id,
                                &cancel,
                                &Value::Array(lsp_hints),
                            )?;
                        }
                    }
                    "workspace/executeCommand" => {
                        handle_execute_command(
                            writer,
                            id.as_ref(),
                            &cancel,
                            &params,
                            generic_verify.as_ref(),
                            &workspace,
                            &mut workspace_verify,
                            artifact_cache.as_ref(),
                            &mut refresh_state,
                        )?;
                    }
                    "textDocument/formatting" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let (orig_text, formatted) = if let Some(g) = &generic {
                            let wasm_limits = (wasm_fuel.is_some()
                                || wasm_max_memory_bytes.is_some())
                            .then_some(WasmToolLimits {
                                fuel: wasm_fuel,
                                max_memory_bytes: wasm_max_memory_bytes,
                            });
                            match format_generic_document(
                                g,
                                uri,
                                generic_format_fn.as_deref(),
                                generic_format_tool.as_ref(),
                                sandbox,
                                wasm_limits,
                                true,
                            ) {
                                Ok(fmt_out) => (g.source_text(uri).unwrap_or(""), fmt_out),
                                Err(err) => {
                                    write_log_message(
                                        writer,
                                        1,
                                        &format!("kayo lsp formatting failed: {err}"),
                                    )?;
                                    ("", None)
                                }
                            }
                        } else {
                            (
                                workspace.snapshot(uri).map_or("", |s| s.text.as_str()),
                                workspace.format_document(uri).ok(),
                            )
                        };
                        let edits = match formatted {
                            Some(new_text) => minimal_line_edit(orig_text, &new_text)
                                .map_or_else(|| json!([]), |edit| json!([edit])),
                            None => json!([]),
                        };
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &edits)?;
                        }
                    }
                    "textDocument/rangeFormatting" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let has_ide_format =
                            generic_format_fn.is_some() || generic_format_tool.is_some();
                        let src_text = if has_ide_format {
                            None
                        } else if let Some(g) = &generic {
                            g.source_text(uri)
                        } else {
                            workspace.snapshot(uri).map(|s| s.text.as_str())
                        };
                        let edits = if let Some(src_text) = src_text {
                            let sl = u32::try_from(
                                params
                                    .pointer("/range/start/line")
                                    .and_then(Value::as_u64)
                                    .unwrap_or(0),
                            )
                            .unwrap_or(0);
                            let sc = u32::try_from(
                                params
                                    .pointer("/range/start/character")
                                    .and_then(Value::as_u64)
                                    .unwrap_or(0),
                            )
                            .unwrap_or(0);
                            let el = u32::try_from(
                                params
                                    .pointer("/range/end/line")
                                    .and_then(Value::as_u64)
                                    .unwrap_or(u64::from(sl)),
                            )
                            .unwrap_or(sl);
                            let ec = u32::try_from(
                                params
                                    .pointer("/range/end/character")
                                    .and_then(Value::as_u64)
                                    .unwrap_or(u64::from(sc)),
                            )
                            .unwrap_or(sc);
                            let (start_line, start_col) =
                                kayo_dsl::lang::syntax_tree::utf16_pos_to_line_col(src_text, sl, sc);
                            let (end_line, end_col) =
                                kayo_dsl::lang::syntax_tree::utf16_pos_to_line_col(src_text, el, ec);
                            let res = if let Some(g) = &generic {
                                g.format_range(uri, start_line, start_col, end_line, end_col)
                                    .ok()
                                    .flatten()
                            } else {
                                workspace
                                    .format_range(uri, start_line, start_col, end_line, end_col)
                                    .ok()
                                    .flatten()
                            };
                            match res {
                                Some((range, new_text)) => json!([{
                                    "range": range_to_lsp(src_text, range),
                                    "newText": new_text,
                                }]),
                                None => json!([]),
                            }
                        } else {
                            json!([])
                        };
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &edits)?;
                        }
                    }
                    "textDocument/codeAction" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let mut actions: Vec<Value> = Vec::new();
                        let (src_opt, diags) = if let Some(g) = &generic {
                            (g.source_text(uri), g.diagnostics(uri))
                        } else {
                            workspace.snapshot(uri).map_or((None, &[][..]), |s| {
                                (Some(s.text.as_str()), s.diagnostics.as_slice())
                            })
                        };
                        if let Some(src_text) = src_opt {
                            let req_start_line = u32::try_from(
                                params
                                    .pointer("/range/start/line")
                                    .and_then(Value::as_u64)
                                    .unwrap_or(0),
                            )
                            .unwrap_or(0);
                            let req_end_line = u32::try_from(
                                params
                                    .pointer("/range/end/line")
                                    .and_then(Value::as_u64)
                                    .unwrap_or(u64::from(req_start_line)),
                            )
                            .unwrap_or(req_start_line);
                            for d in diags {
                                if d.code.as_deref() == Some("smashed-line")
                                    && let Some(fix) = &d.fix
                                {
                                    let (dsl, _, del, _) = d.range.to_lsp_utf16(src_text);
                                    if del >= req_start_line && dsl <= req_end_line {
                                        let fix_range =
                                            IdeRange::from_bytes(src_text, fix.start, fix.end);
                                        actions.push(json!({
                                            "title": "Expand smashed list onto multiple lines",
                                            "kind": "quickfix",
                                            "isPreferred": true,
                                            "edit": {
                                                "changes": {
                                                    uri: [{
                                                        "range": range_to_lsp(src_text, fix_range),
                                                        "newText": fix.replacement,
                                                    }]
                                                }
                                            }
                                        }));
                                    }
                                }
                            }
                            if generic.is_none()
                                && let Ok(Some(sorted)) = workspace.sort_imports(uri)
                                && let Some(edit) = minimal_line_edit(src_text, &sorted)
                            {
                                actions.push(json!({
                                    "title": "Organize imports",
                                    "kind": "source.organizeImports",
                                    "edit": {
                                        "changes": {
                                            uri: [edit]
                                        }
                                    }
                                }));
                            }
                        }
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(
                                writer,
                                req_id,
                                &cancel,
                                &Value::Array(actions),
                            )?;
                        }
                    }
                    "kayo/blastRadius" => {
                        let uri = params.get("uri").and_then(Value::as_str).unwrap_or("");
                        let decl = params.get("decl").and_then(Value::as_str).unwrap_or("");
                        let result = workspace.blast_radius_of(uri, decl).map_or(
                            Value::Null,
                            |br| serde_json::to_value(br).unwrap_or(Value::Null),
                        );
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &result)?;
                        }
                    }
                    _ => {
                        if let Some(req_id) = &id {
                            write_lsp_error(
                                writer,
                                req_id,
                                LSP_METHOD_NOT_FOUND,
                                &format!("Method not found: {method}"),
                            )?;
                        }
                    }
                }
                Ok(false)
            })();

            {
                let mut guard = shared
                    .0
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if let Some(req_id) = &id {
                    guard.in_flight.remove(&id_key(req_id));
                }
                if method == "textDocument/didChange" {
                    guard.active_did_change = None;
                }
            }

            if cleanup_result? {
                break;
            }
        }
        Ok(shutdown_requested)
    })
}

fn build_initialize_result(generic: Option<&GenericDslEngine>, has_ide_format: bool) -> Value {
    let caps = if let Some(g) = generic {
        let c = g.capabilities();
        let code_action = if c.has_grammar {
            json!({ "codeActionKinds": ["quickfix"] })
        } else {
            json!(false)
        };
        let mut map = JsonMap::new();
        map.insert("textDocumentSync".to_owned(), json!(1));
        map.insert("hoverProvider".to_owned(), json!(c.has_hover));
        map.insert("definitionProvider".to_owned(), json!(c.has_refs));
        map.insert("referencesProvider".to_owned(), json!(c.has_refs));
        map.insert("renameProvider".to_owned(), json!(c.has_refs));
        map.insert(
            "documentSymbolProvider".to_owned(),
            json!(c.has_symbols || c.has_grammar),
        );
        if c.has_grammar || c.has_symbols {
            map.insert(
                "completionProvider".to_owned(),
                json!({ "triggerCharacters": [".", ":", " "] }),
            );
        }
        map.insert(
            "documentFormattingProvider".to_owned(),
            json!(c.has_grammar || has_ide_format),
        );
        map.insert(
            "documentRangeFormattingProvider".to_owned(),
            json!(c.has_grammar && !has_ide_format),
        );
        map.insert("codeActionProvider".to_owned(), code_action);
        map.insert(
            "codeLensProvider".to_owned(),
            json!({ "resolveProvider": false }),
        );
        map.insert("inlayHintProvider".to_owned(), json!(true));
        map.insert(
            "executeCommandProvider".to_owned(),
            json!({ "commands": LSP_EXECUTE_COMMANDS }),
        );
        map.insert(
            "workspace".to_owned(),
            json!({
                "workspaceFolders": {
                    "supported": true,
                    "changeNotifications": true,
                }
            }),
        );
        Value::Object(map)
    } else {
        json!({
            "textDocumentSync": 1,
            "hoverProvider": true,
            "definitionProvider": true,
            "referencesProvider": true,
            "renameProvider": true,
            "documentSymbolProvider": true,
            "completionProvider": {
                "triggerCharacters": [".", ":", " "]
            },
            "documentFormattingProvider": true,
            "documentRangeFormattingProvider": true,
            "codeActionProvider": {
                "codeActionKinds": ["quickfix", "source.organizeImports"]
            },
            "codeLensProvider": {
                "resolveProvider": false
            },
            "inlayHintProvider": true,
            "executeCommandProvider": {
                "commands": LSP_EXECUTE_COMMANDS
            },
            "workspace": {
                "workspaceFolders": {
                    "supported": true,
                    "changeNotifications": true,
                }
            }
        })
    };

    json!({
        "capabilities": caps,
        "serverInfo": {
            "name": "kayo-lsp",
            "version": env!("CARGO_PKG_VERSION"),
        }
    })
}

fn republish_changed_open_diagnostics<W: Write>(
    writer: &mut W,
    skip_uri: Option<&str>,
    open_docs: &BTreeMap<String, String>,
    last_published: &mut BTreeMap<String, Vec<IdeDiagnostic>>,
    generic: Option<&GenericDslEngine>,
    workspace: &WorkspaceEngine,
    sandbox: IdeSandbox,
) -> Result<(), CliError> {
    for (other_uri, fallback_text) in open_docs {
        if skip_uri == Some(other_uri.as_str()) {
            continue;
        }
        let (src_text, current_diags): (&str, &[IdeDiagnostic]) = if let Some(g) = generic {
            (
                g.source_text(other_uri).unwrap_or(fallback_text.as_str()),
                g.diagnostics(other_uri),
            )
        } else if let Some(snap) = workspace.snapshot(other_uri) {
            (snap.text.as_str(), snap.diagnostics.as_slice())
        } else {
            continue;
        };
        let changed = last_published
            .get(other_uri)
            .map(Vec::as_slice)
            != Some(current_diags);
        if changed {
            publish_diagnostics(
                writer,
                other_uri,
                src_text,
                current_diags,
                generic,
                workspace,
                sandbox,
            )?;
            last_published.insert(other_uri.clone(), current_diags.to_vec());
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches workspace/executeCommand against persistent verify providers and refresh state"
)]
fn handle_execute_command<W: Write>(
    writer: &mut W,
    id: Option<&Value>,
    cancel: &CancelToken,
    params: &Value,
    generic_verify: Option<&Arc<CachedVerifyOverlayProvider>>,
    workspace: &WorkspaceEngine,
    workspace_verify: &mut BTreeMap<String, (String, Arc<CachedVerifyOverlayProvider>)>,
    artifact_cache: Option<&Arc<dyn ArtifactCache>>,
    refresh_state: &mut RefreshState,
) -> Result<(), CliError> {
    let command = params
        .get("command")
        .and_then(Value::as_str)
        .unwrap_or("");
    let args = params
        .get("arguments")
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    let arg_uri = args.first().and_then(Value::as_str).unwrap_or("");
    let arg_name = args.get(1).and_then(Value::as_str).unwrap_or("");

    let provider = if let Some(v) = generic_verify {
        Some(Arc::clone(v))
    } else if !arg_uri.is_empty() {
        get_or_create_workspace_verify(workspace, workspace_verify, artifact_cache, arg_uri)
    } else {
        None
    };

    match command {
        "kayo.proveLaw" => {
            let Some(v) = provider else {
                if let Some(req_id) = id {
                    write_lsp_error(
                        writer,
                        req_id,
                        LSP_INVALID_PARAMS,
                        "no active verification provider for `kayo.proveLaw`",
                    )?;
                }
                return Ok(());
            };
            match v.try_warm_prove_laws(None) {
                Ok(laws) => {
                    refresh_state.send_codelens_refresh(writer)?;
                    refresh_state.send_inlay_hint_refresh(writer)?;
                    let payload = json!({
                        "command": "kayo.proveLaw",
                        "uri": arg_uri,
                        "law": arg_name,
                        "laws": laws,
                    });
                    if let Some(req_id) = id {
                        write_lsp_result_or_cancel(writer, req_id, cancel, &payload)?;
                    }
                }
                Err(err) => {
                    if let Some(req_id) = id {
                        write_lsp_error(
                            writer,
                            req_id,
                            LSP_INTERNAL_ERROR,
                            &format!("proveLaw failed: {err}"),
                        )?;
                    }
                }
            }
        }
        "kayo.showProof" => {
            let verdict = provider.and_then(|v| {
                v.cached_law_verdict_for_uri(arg_name, (!arg_uri.is_empty()).then_some(arg_uri))
            });
            let payload = json!({
                "command": "kayo.showProof",
                "uri": arg_uri,
                "law": arg_name,
                "verdict": verdict,
            });
            if let Some(req_id) = id {
                write_lsp_result_or_cancel(writer, req_id, cancel, &payload)?;
            }
        }
        "kayo.showMutants" => {
            let payload = json!({
                "command": "kayo.showMutants",
                "uri": arg_uri,
                "decl": arg_name,
            });
            if let Some(req_id) = id {
                write_lsp_result_or_cancel(writer, req_id, cancel, &payload)?;
            }
        }
        _ => {
            if let Some(req_id) = id {
                write_lsp_error(
                    writer,
                    req_id,
                    LSP_INVALID_PARAMS,
                    &format!("unknown command `{command}`"),
                )?;
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "reloads watched spec engine, republishes diagnostics under sandbox policy, and sends refresh requests"
)]
fn handle_spec_watcher_poll<W: Write>(
    watcher: &mut SpecWatcher,
    generic: &mut Option<GenericDslEngine>,
    generic_verify: &mut Option<Arc<CachedVerifyOverlayProvider>>,
    generic_format_fn: &mut Option<String>,
    generic_format_tool: &mut Option<DiscoveredToolHandler>,
    open_docs: &BTreeMap<String, String>,
    last_published_diags: &mut BTreeMap<String, Vec<IdeDiagnostic>>,
    refresh_state: &mut RefreshState,
    sandbox: IdeSandbox,
    writer: &mut W,
) -> Result<(), CliError> {
    match watcher.poll_reload() {
        SpecReloadEvent::Unchanged => Ok(()),
        SpecReloadEvent::Failed { error } => {
            write_log_message(
                writer,
                2,
                &format!(
                    "kayo lsp --watch-spec reload failed (retaining last-known-good engine): {error}"
                ),
            )?;
            Ok(())
        }
        SpecReloadEvent::Reloaded {
            engine: mut next_engine,
            verify: next_verify,
            ide_format_fn: next_format_fn,
            ide_format_tool: next_format_tool,
            summary,
        } => {
            for (uri, text) in open_docs {
                next_engine.update_document(uri, text.clone());
            }
            let next_has_grammar = next_engine.capabilities().has_grammar;
            let next_has_format = next_format_fn.is_some() || next_format_tool.is_some();
            *generic = Some(*next_engine);
            *generic_verify = Some(next_verify);
            *generic_format_fn = next_format_fn;
            *generic_format_tool = next_format_tool.map(|b| *b);
            let empty_ws = WorkspaceEngine::new();
            if let Some(g) = generic.as_ref() {
                for (uri, text) in open_docs {
                    let src_text = g.source_text(uri).unwrap_or(text.as_str());
                    let diags = g.diagnostics(uri);
                    publish_diagnostics(
                        writer, uri, src_text, diags, Some(g), &empty_ws, sandbox,
                    )?;
                    last_published_diags.insert(uri.clone(), diags.to_vec());
                }
            }
            refresh_state.sync_formatting_capabilities(
                writer,
                next_has_grammar,
                next_has_format,
            )?;
            refresh_state.send_codelens_refresh(writer)?;
            refresh_state.send_inlay_hint_refresh(writer)?;
            write_log_message(writer, 3, &format!("kayo lsp --watch-spec: {summary}"))?;
            Ok(())
        }
    }
}

fn write_log_message<W: Write>(writer: &mut W, level: u8, message: &str) -> Result<(), CliError> {
    write_lsp_message(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "method": "window/logMessage",
            "params": {
                "type": level,
                "message": message,
            }
        }),
    )
}

fn write_lsp_error<W: Write>(
    writer: &mut W,
    req_id: &Value,
    code: i32,
    message: &str,
) -> Result<(), CliError> {
    write_lsp_message(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {
                "code": code,
                "message": message,
            }
        }),
    )
}

fn write_cancelled_response<W: Write>(writer: &mut W, req_id: &Value) -> Result<(), CliError> {
    write_lsp_error(writer, req_id, LSP_REQUEST_CANCELLED, "Request cancelled")
}

fn write_lsp_result_or_cancel<W: Write>(
    writer: &mut W,
    req_id: &Value,
    cancel: &CancelToken,
    result: &Value,
) -> Result<(), CliError> {
    if cancel.is_cancelled() {
        return write_cancelled_response(writer, req_id);
    }
    write_lsp_message(
        writer,
        &json!({ "jsonrpc": "2.0", "id": req_id, "result": result }),
    )
}

fn lookup_open_source<'a>(
    uri: &str,
    generic: Option<&'a GenericDslEngine>,
    workspace: &'a WorkspaceEngine,
) -> &'a str {
    if let Some(g) = generic {
        g.source_text(uri).unwrap_or("")
    } else {
        workspace.snapshot(uri).map_or("", |s| s.text.as_str())
    }
}

fn resolve_uri_source_text<'a>(
    uri: &str,
    generic: Option<&'a GenericDslEngine>,
    workspace: &'a WorkspaceEngine,
    sandbox: IdeSandbox,
    disk_buf: &'a mut Option<String>,
) -> Option<&'a str> {
    let open_src = if let Some(g) = generic {
        g.source_text(uri)
    } else {
        workspace.snapshot(uri).map(|s| s.text.as_str())
    };
    if open_src.is_some() {
        return open_src;
    }
    if !(generic.is_some() && sandbox == IdeSandbox::Wasm)
        && let Some(path) = uri_to_local_path(uri)
        && let Ok(text) = read_bounded_utf8(&path)
    {
        return Some(disk_buf.insert(text).as_str());
    }
    None
}

fn location_to_lsp(
    loc: &IdeLocation,
    generic: Option<&GenericDslEngine>,
    workspace: &WorkspaceEngine,
    sandbox: IdeSandbox,
) -> Value {
    let mut disk_src = None;
    let target_src =
        resolve_uri_source_text(&loc.uri, generic, workspace, sandbox, &mut disk_src);
    json!({
        "uri": loc.uri,
        "range": range_to_lsp(target_src, loc.range),
    })
}

fn rename_map_to_lsp(
    edits_by_uri: BTreeMap<String, Vec<(IdeRange, String)>>,
    generic: Option<&GenericDslEngine>,
    workspace: &WorkspaceEngine,
    sandbox: IdeSandbox,
) -> Value {
    if edits_by_uri.is_empty() {
        return Value::Null;
    }
    let mut changes = JsonMap::new();
    for (target_uri, edits) in edits_by_uri {
        let mut disk_src = None;
        let target_src =
            resolve_uri_source_text(&target_uri, generic, workspace, sandbox, &mut disk_src);
        let lsp_edits: Vec<Value> = edits
            .into_iter()
            .map(|(range, new_text)| {
                json!({
                    "range": range_to_lsp(target_src, range),
                    "newText": new_text,
                })
            })
            .collect();
        changes.insert(target_uri, Value::Array(lsp_edits));
    }
    json!({ "changes": Value::Object(changes) })
}

fn completion_to_lsp(cand: &CompletionCandidate) -> Value {
    let kind = match cand.kind.as_str() {
        "keyword" => 14,
        "operator" => 24,
        _ => 1,
    };
    json!({
        "label": cand.label,
        "kind": kind,
        "detail": cand.kind,
        "insertText": cand.insert_text,
    })
}

fn workspace_completion_items(workspace: &WorkspaceEngine, uri: &str) -> Vec<Value> {
    let mut items = Vec::new();
    if let Some(snap) = workspace.snapshot(uri) {
        for sym in &snap.symbols {
            let kind = match sym.kind.as_str() {
                "fn" | "query" => 3,
                "struct" | "tapes" => 22,
                "enum" => 13,
                "const" => 21,
                "machine" | "grammar" | "mapping" => 7,
                "effect" => 8,
                _ => 6,
            };
            items.push(json!({
                "label": sym.name,
                "kind": kind,
                "detail": sym.kind,
                "insertText": sym.name,
            }));
        }
    }
    for kw in [
        "pub", "fn", "struct", "enum", "const", "machine", "rule", "law", "query", "grammar",
        "tokens", "mapping", "effect", "import", "test", "let", "match", "if", "else", "new",
        "forall",
    ] {
        items.push(json!({
            "label": kw,
            "kind": 14,
            "detail": "keyword",
            "insertText": kw,
        }));
    }
    items
}

fn get_or_create_workspace_verify(
    workspace: &WorkspaceEngine,
    cache_map: &mut BTreeMap<String, (String, Arc<CachedVerifyOverlayProvider>)>,
    artifact_cache: Option<&Arc<dyn ArtifactCache>>,
    uri: &str,
) -> Option<Arc<CachedVerifyOverlayProvider>> {
    let snap = workspace.snapshot(uri)?;
    let core = snap.core.as_ref()?;
    let digest = core.compute_world1_digest();
    if let Some((cached_digest, provider)) = cache_map.get(uri)
        && *cached_digest == digest
    {
        return Some(Arc::clone(provider));
    }
    let mut provider = CachedVerifyOverlayProvider::new(Arc::new(core.clone()))
        .with_spec_source(snap.text.clone());
    if let Some(path) = uri_to_local_path(uri) {
        provider = provider.with_entry_path(path);
    }
    if let Some(cas) = artifact_cache {
        provider = provider.with_cache(Arc::clone(cas));
    }
    let arc = Arc::new(provider);
    cache_map.insert(uri.to_owned(), (digest, Arc::clone(&arc)));
    Some(arc)
}

fn workspace_code_lenses(
    workspace: &WorkspaceEngine,
    workspace_verify: &mut BTreeMap<String, (String, Arc<CachedVerifyOverlayProvider>)>,
    artifact_cache: Option<&Arc<dyn ArtifactCache>>,
    uri: &str,
    cancel: &CancelToken,
) -> Vec<IdeCodeLens> {
    let Some(snap) = workspace.snapshot(uri) else {
        return Vec::new();
    };
    let Some(provider) =
        get_or_create_workspace_verify(workspace, workspace_verify, artifact_cache, uri)
    else {
        return Vec::new();
    };
    provider
        .code_lenses(uri, &snap.text, cancel)
        .unwrap_or_default()
}

fn workspace_inlay_hints(
    workspace: &WorkspaceEngine,
    workspace_verify: &mut BTreeMap<String, (String, Arc<CachedVerifyOverlayProvider>)>,
    artifact_cache: Option<&Arc<dyn ArtifactCache>>,
    uri: &str,
    cancel: &CancelToken,
) -> Vec<IdeInlayHint> {
    let Some(snap) = workspace.snapshot(uri) else {
        return Vec::new();
    };
    let Some(provider) =
        get_or_create_workspace_verify(workspace, workspace_verify, artifact_cache, uri)
    else {
        return Vec::new();
    };
    provider
        .inlay_hints(uri, &snap.text, cancel)
        .unwrap_or_default()
}

fn code_lens_to_lsp(src: &str, lens: &IdeCodeLens) -> Value {
    json!({
        "range": range_to_lsp(src, lens.range),
        "command": {
            "title": lens.title,
            "command": lens.command.as_deref().unwrap_or(""),
            "arguments": lens.arguments,
        }
    })
}

fn inlay_hint_to_lsp(line0: u32, char0: u32, hint: &IdeInlayHint) -> Value {
    let mut obj = JsonMap::new();
    obj.insert(
        "position".to_owned(),
        json!({ "line": line0, "character": char0 }),
    );
    obj.insert("label".to_owned(), json!(hint.label));
    obj.insert("paddingLeft".to_owned(), json!(true));
    match hint.kind.as_str() {
        "type" => {
            obj.insert("kind".to_owned(), json!(1));
        }
        "parameter" => {
            obj.insert("kind".to_owned(), json!(2));
        }
        _ => {}
    }
    Value::Object(obj)
}

/// Computes a minimal changed-line LSP `TextEdit` between `old` and `new`, returning `None` when
/// already identical (preserving editor cursor/folds outside the changed span — `FMT-28b`).
fn minimal_line_edit(old: &str, new: &str) -> Option<Value> {
    if old == new {
        return None;
    }
    let old_lines: Vec<&str> = old.split_inclusive('\n').collect();
    let new_lines: Vec<&str> = new.split_inclusive('\n').collect();
    let mut prefix = 0usize;
    while prefix < old_lines.len()
        && prefix < new_lines.len()
        && old_lines[prefix] == new_lines[prefix]
    {
        prefix += 1;
    }
    let mut old_end = old_lines.len();
    let mut new_end = new_lines.len();
    while old_end > prefix
        && new_end > prefix
        && old_lines[old_end - 1] == new_lines[new_end - 1]
    {
        old_end -= 1;
        new_end -= 1;
    }
    let start_byte: usize = old_lines[..prefix].iter().map(|s| s.len()).sum();
    let end_byte: usize = old_lines[..old_end].iter().map(|s| s.len()).sum();
    let replacement: String = new_lines[prefix..new_end].concat();
    let range = IdeRange::from_bytes(old, start_byte, end_byte);
    Some(json!({
        "range": range_to_lsp(old, range),
        "newText": replacement,
    }))
}

fn lsp_position_0based_utf16(params: &Value) -> (u32, u32) {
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
    (line0, col0_utf16)
}

fn lsp_position_1based(src: &str, params: &Value) -> (u32, u32) {
    let (line0, col0_utf16) = lsp_position_0based_utf16(params);
    kayo_dsl::lang::syntax_tree::utf16_pos_to_line_col(src, line0, col0_utf16)
}

fn position_to_lsp(src: Option<(&str, &LineIndex)>, line: u32, col: u32) -> (u32, u32) {
    src.and_then(|(text, index)| {
        let offset = index.offset(text, line, col)?;
        Some(index.utf16_line_col(text, offset))
    })
    .unwrap_or((line.saturating_sub(1), col.saturating_sub(1)))
}

fn range_to_lsp<'a>(src: impl Into<Option<&'a str>>, r: IdeRange) -> Value {
    let indexed = src.into().map(|text| (text, LineIndex::new(text)));
    let src = indexed.as_ref().map(|(text, index)| (*text, index));
    let start = position_to_lsp(src, r.start_line, r.start_col);
    let end = position_to_lsp(src, r.end_line, r.end_col).max(start);
    let ((sl, sc), (el, ec)) = (start, end);
    json!({
        "start": { "line": sl, "character": sc },
        "end": { "line": el, "character": ec },
    })
}

fn symbol_to_lsp(src: &str, s: &IdeSymbol) -> Value {
    let lsp_kind = match s.kind.as_str() {
        "fn" | "query" | "function" => 12,
        "struct" | "tapes" => 23,
        "enum" => 10,
        "machine" | "grammar" | "mapping" | "type" | "block" => 5,
        "const" | "law" => 14,
        "effect" => 11,
        "image" => 1,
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
    generic: Option<&GenericDslEngine>,
    workspace: &WorkspaceEngine,
    sandbox: IdeSandbox,
) -> Result<(), CliError> {
    let lsp_diags: Vec<Value> = diags
        .iter()
        .map(|d| {
            let mut msg = d.message.clone();
            if let Some(hint) = &d.hint {
                let _ = write!(msg, "\nhint: {hint}");
            }
            let mut obj = JsonMap::new();
            obj.insert("range".to_owned(), range_to_lsp(src, d.range));
            obj.insert("severity".to_owned(), json!(d.severity.lsp_code()));
            obj.insert("code".to_owned(), json!(d.code));
            obj.insert("source".to_owned(), json!("kayo"));
            obj.insert("message".to_owned(), json!(msg));
            if !d.related.is_empty() {
                let related: Vec<Value> = d
                    .related
                    .iter()
                    .map(|rel| {
                        let rel_uri = rel.uri.as_deref().unwrap_or(uri);
                        let mut disk_src = None;
                        let rel_src = if rel_uri == uri {
                            Some(src)
                        } else {
                            resolve_uri_source_text(
                                rel_uri,
                                generic,
                                workspace,
                                sandbox,
                                &mut disk_src,
                            )
                        };
                        json!({
                            "location": {
                                "uri": rel_uri,
                                "range": range_to_lsp(rel_src, rel.range),
                            },
                            "message": rel.message,
                        })
                    })
                    .collect();
                obj.insert("relatedInformation".to_owned(), Value::Array(related));
            }
            Value::Object(obj)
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

enum LspReadOutcome {
    Eof,
    Message(Value),
    ParseError(String),
    InvalidFrame(String),
}

/// Reads a single line into `out` capped at `max_bytes`, returning `Ok(None)` on EOF,
/// `Ok(Some(true))` when complete, or `Ok(Some(false))` if the line exceeded `max_bytes`.
pub(crate) fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    out: &mut Vec<u8>,
    max_bytes: usize,
) -> io::Result<Option<bool>> {
    out.clear();
    let mut read_any = false;
    loop {
        let buf = reader.fill_buf()?;
        if buf.is_empty() {
            return Ok(read_any.then_some(true));
        }
        read_any = true;
        if let Some(pos) = buf.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if out.len().saturating_add(take) > max_bytes {
                reader.consume(take);
                return Ok(Some(false));
            }
            out.extend_from_slice(&buf[..take]);
            reader.consume(take);
            return Ok(Some(true));
        }
        let len = buf.len();
        if out.len().saturating_add(len) > max_bytes {
            reader.consume(len);
            // Drain remainder of oversized line until `\n` or EOF.
            loop {
                let rem = reader.fill_buf()?;
                if rem.is_empty() {
                    break;
                }
                if let Some(pos) = rem.iter().position(|&b| b == b'\n') {
                    reader.consume(pos + 1);
                    break;
                }
                let rlen = rem.len();
                reader.consume(rlen);
            }
            return Ok(Some(false));
        }
        out.extend_from_slice(buf);
        reader.consume(len);
    }
}

fn read_lsp_outcome<R: BufRead>(reader: &mut R) -> Result<LspReadOutcome, CliError> {
    let mut content_length: Option<usize> = None;
    let mut header_bytes = Vec::new();
    let mut saw_header = false;
    loop {
        match read_bounded_line(reader, &mut header_bytes, MAX_LSP_FRAME_BYTES)? {
            None => {
                return Ok(if saw_header {
                    LspReadOutcome::InvalidFrame("truncated LSP headers".to_owned())
                } else {
                    LspReadOutcome::Eof
                });
            }
            Some(false) => {
                return Ok(LspReadOutcome::InvalidFrame(format!(
                    "LSP header line exceeds {MAX_LSP_FRAME_BYTES} bytes"
                )));
            }
            Some(true) => {}
        }
        let Ok(header) = std::str::from_utf8(&header_bytes) else {
            return Ok(LspReadOutcome::InvalidFrame(
                "non-UTF-8 LSP header".to_owned(),
            ));
        };
        let trimmed = header.trim();
        if trimmed.is_empty() {
            break;
        }
        saw_header = true;
        if let Some((name, rest)) = trimmed.split_once(':')
            && name.trim().eq_ignore_ascii_case("content-length")
        {
            match rest.trim().parse::<usize>() {
                Ok(len) if len <= MAX_LSP_FRAME_BYTES => content_length = Some(len),
                Ok(len) => {
                    return Ok(LspReadOutcome::InvalidFrame(format!(
                        "Content-Length {len} exceeds maximum {MAX_LSP_FRAME_BYTES} bytes"
                    )));
                }
                Err(_) => {
                    return Ok(LspReadOutcome::InvalidFrame(
                        "invalid Content-Length header".to_owned(),
                    ));
                }
            }
        }
    }
    let Some(len) = content_length else {
        return Ok(if saw_header {
            LspReadOutcome::InvalidFrame("missing Content-Length header".to_owned())
        } else {
            LspReadOutcome::Eof
        });
    };
    let mut buf = vec![0u8; len];
    if let Err(err) = reader.read_exact(&mut buf) {
        if err.kind() == io::ErrorKind::UnexpectedEof {
            return Ok(LspReadOutcome::Eof);
        }
        return Err(CliError::Io(err));
    }
    Ok(match serde_json::from_slice::<Value>(&buf) {
        Ok(val) => LspReadOutcome::Message(val),
        Err(e) => LspReadOutcome::ParseError(e.to_string()),
    })
}

#[cfg(test)]
fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>, CliError> {
    match read_lsp_outcome(reader)? {
        LspReadOutcome::Eof => Ok(None),
        LspReadOutcome::Message(v) => Ok(Some(v)),
        LspReadOutcome::ParseError(e) | LspReadOutcome::InvalidFrame(e) => {
            Err(CliError::InvalidArgument(e))
        }
    }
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
    use kayo_dsl::lang::ide::{IdeCapabilities, IdeHover, IdeProviderError, IdeSemanticOutput};
    use std::io::Cursor;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::time::{Duration, Instant};

    fn frame(v: &Value) -> Vec<u8> {
        let b = serde_json::to_vec(v).expect("json");
        format!(
            "Content-Length: {}\r\n\r\n{}",
            b.len(),
            String::from_utf8(b).expect("utf8")
        )
        .into_bytes()
    }

    fn parse_frames(buf: &[u8]) -> Vec<Value> {
        let mut cursor = Cursor::new(buf);
        let mut msgs = Vec::new();
        while let Some(m) = read_lsp_message(&mut cursor).expect("read out") {
            msgs.push(m);
        }
        msgs
    }

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("crates/")
            .parent()
            .expect("repo root")
            .to_path_buf()
    }

    fn ide_fixture_dir(name: &str) -> PathBuf {
        repo_root()
            .join("crates/kayo-lang-eval/tests/fixtures/ide")
            .join(name)
    }

    fn assert_full_lsp_capabilities(init_resp: &Value) {
        let caps = &init_resp["result"]["capabilities"];
        for key in [
            "hoverProvider",
            "definitionProvider",
            "referencesProvider",
            "renameProvider",
            "documentSymbolProvider",
            "completionProvider",
            "documentFormattingProvider",
            "codeActionProvider",
            "codeLensProvider",
            "inlayHintProvider",
        ] {
            assert!(
                caps.get(key).is_some_and(|v| !v.is_null() && v != &json!(false)),
                "missing or disabled LSP capability `{key}` in {caps}"
            );
        }
    }

    #[test]
    fn lsp_stdio_roundtrip_initialize_diagnostics_hover_formatting_and_blast_radius() {
        let uri = "file:///test.kayo";
        let src = "pub   fn   inc(x:Int)->Int{x+1}\npub fn caller(y: Int) -> Int {\n    inc(y)\n}\nlaw id_law: forall x: Int . inc(x) == x + 1;\n";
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
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":6,"method":"textDocument/references",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":5},"context":{"includeDeclaration":true}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":7,"method":"textDocument/rename",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":5},"newName":"inc2"}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":8,"method":"textDocument/codeLens",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":9,"method":"textDocument/inlayHint",
            "params":{"textDocument":{"uri":uri},"range":{"start":{"line":0,"character":0},"end":{"line":10,"character":0}}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":10,"method":"textDocument/completion",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":4}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":11,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, None).expect("serve lsp");

        let msgs = parse_frames(&out_buf);
        let resp_init = msgs.iter().find(|m| m.get("id") == Some(&json!(1))).expect("init");
        assert_full_lsp_capabilities(resp_init);
        let resp_sym = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("sym");
        assert_eq!(resp_sym["result"].as_array().map(Vec::len), Some(3));
        let resp_hov = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("hov");
        assert!(resp_hov["result"]["contents"]["value"].as_str().unwrap_or("").contains("fn inc"));
        let resp_fmt = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).expect("fmt");
        assert!(resp_fmt["result"][0]["newText"].as_str().unwrap_or("").contains("pub fn inc(x: Int) -> Int"));
        let resp_br = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).expect("br");
        assert!(resp_br["result"]["reverse_cone"].to_string().contains("caller"));
        let resp_refs = msgs.iter().find(|m| m.get("id") == Some(&json!(6))).expect("refs");
        assert!(resp_refs["result"].as_array().map_or(0, Vec::len) >= 2);
        let resp_ren = msgs.iter().find(|m| m.get("id") == Some(&json!(7))).expect("rename");
        assert!(resp_ren["result"]["changes"][uri].as_array().map_or(0, Vec::len) >= 2);
        let resp_cl = msgs.iter().find(|m| m.get("id") == Some(&json!(8))).expect("codeLens");
        assert_eq!(resp_cl["result"].as_array().map(Vec::len), Some(1));
        let resp_ih = msgs.iter().find(|m| m.get("id") == Some(&json!(9))).expect("inlayHint");
        assert_eq!(resp_ih["result"].as_array().map(Vec::len), Some(1));
        let resp_cmp = msgs.iter().find(|m| m.get("id") == Some(&json!(10))).expect("completion");
        assert!(!resp_cmp["result"].as_array().expect("completion array").is_empty());
    }

    #[test]
    fn lsp_code_actions_quickfix_organize_imports_and_minimal_edit() {
        let uri = "file:///actions.kayo";
        let src = concat!(
            "import b;\n",
            "import a;\n\n",
            "fn f() -> S {\n",
            "    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n",
            "}\n",
        );
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"kayo","version":1,"text":src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/codeAction",
            "params":{"textDocument":{"uri":uri},"range":{"start":{"line":0,"character":0},"end":{"line":6,"character":0}},"context":{"diagnostics":[]}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":3,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, None).expect("serve lsp");

        let msgs = parse_frames(&out_buf);
        let resp_init = msgs.iter().find(|m| m.get("id") == Some(&json!(1))).expect("init");
        assert!(resp_init["result"]["capabilities"]["codeActionProvider"].is_object());
        let resp_ca = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("codeAction");
        let actions = resp_ca["result"].as_array().expect("actions array");
        assert!(
            actions.iter().any(|a| a["kind"] == "quickfix"),
            "expected smashed-line quickfix action: {actions:?}"
        );
        assert!(
            actions.iter().any(|a| a["kind"] == "source.organizeImports"),
            "expected source.organizeImports action: {actions:?}"
        );
    }

    #[test]
    fn lsp_standalone_kayo_file_in_tempdir_outside_repo() {
        let tmp = tempfile::tempdir().expect("tempdir outside repo");
        let file = tmp.path().join("standalone.kayo");
        let src = "pub fn double(x: Int) -> Int {\n    x + x\n}\npub fn use_double(y: Int) -> Int {\n    double(y)\n}\nlaw dbl_law: forall x: Int . double(x) == x * 2;\n";
        std::fs::write(&file, src).expect("write standalone kayo");
        let uri = format!("file://{}", file.display());

        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"kayo","version":1,"text":src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/hover",
            "params":{"textDocument":{"uri":uri},"position":{"line":4,"character":6}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/definition",
            "params":{"textDocument":{"uri":uri},"position":{"line":4,"character":6}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":4,"method":"textDocument/codeLens",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":5,"method":"kayo/blastRadius",
            "params":{"uri":uri,"decl":"double"}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":6,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, None).expect("serve standalone lsp");

        let msgs = parse_frames(&out_buf);
        let diag_notif = msgs
            .iter()
            .find(|m| m.get("method") == Some(&json!("textDocument/publishDiagnostics")))
            .expect("publishDiagnostics");
        assert!(
            diag_notif["params"]["diagnostics"]
                .as_array()
                .expect("diags")
                .is_empty(),
            "expected zero errors on standalone kayo file: {diag_notif}"
        );
        let resp_hov = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("hover");
        assert!(resp_hov["result"]["contents"]["value"].as_str().unwrap_or("").contains("fn double"));
        let resp_def = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("def");
        assert_eq!(resp_def["result"]["uri"], json!(uri));
        assert_eq!(resp_def["result"]["range"]["start"]["line"], json!(0));
        let resp_cl = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).expect("codeLens");
        assert_eq!(resp_cl["result"].as_array().map(Vec::len), Some(1));
        let resp_br = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).expect("blastRadius");
        assert!(resp_br["result"]["reverse_cone"].to_string().contains("use_double"));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies full toy_lang LSP suite including WorkspaceEdit application"
    )]
    fn lsp_spec_toy_lang_full_stock_lsp_features_and_related_info() {
        let spec_path = ide_fixture_dir("toy_lang").join("kayo.toml");
        let engine = load_generic_engine(Some(&spec_path), None).expect("load toy_lang");
        let uri = "file:///demo.toy";
        let src = "let x = 1;\nlet x = 2;\neval x + missing;\n";

        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"toy","version":1,"text":src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/documentSymbol",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/hover",
            "params":{"textDocument":{"uri":uri},"position":{"line":0,"character":4}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":4,"method":"textDocument/definition",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":5}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":5,"method":"textDocument/references",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":5},"context":{"includeDeclaration":true}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":6,"method":"textDocument/rename",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":5},"newName":"z"}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":7,"method":"textDocument/completion",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":5}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":8,"method":"textDocument/codeLens",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":9,"method":"textDocument/inlayHint",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":10,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, engine).expect("serve toy_lang lsp");

        let msgs = parse_frames(&out_buf);
        let resp_init = msgs.iter().find(|m| m.get("id") == Some(&json!(1))).expect("init");
        assert_full_lsp_capabilities(resp_init);

        let diag_notif = msgs
            .iter()
            .find(|m| m.get("method") == Some(&json!("textDocument/publishDiagnostics")))
            .expect("publishDiagnostics");
        let diags = diag_notif["params"]["diagnostics"].as_array().expect("diags array");
        assert!(diags.len() >= 2, "expected dup + undef diagnostics: {diags:?}");
        let dup = diags
            .iter()
            .find(|d| d["code"] == "toy-dup-let")
            .expect("toy-dup-let diagnostic");
        let related = dup["relatedInformation"]
            .as_array()
            .expect("relatedInformation on duplicate binding");
        assert_eq!(related.len(), 1);
        assert_eq!(related[0]["message"], "first bound here");
        assert_eq!(related[0]["location"]["uri"], uri);
        assert_eq!(related[0]["location"]["range"]["start"]["line"], json!(0));

        let resp_sym = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("sym");
        assert_eq!(resp_sym["result"].as_array().map(Vec::len), Some(2));

        let resp_hov = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("hover");
        assert!(
            resp_hov["result"]["contents"]["value"]
                .as_str()
                .unwrap_or("")
                .contains("let x"),
            "unexpected hover: {resp_hov}"
        );

        let resp_def = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).expect("def");
        assert_eq!(resp_def["result"]["uri"], json!(uri));
        assert_eq!(resp_def["result"]["range"]["start"]["line"], json!(1));

        let resp_refs = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).expect("refs");
        assert_eq!(resp_refs["result"].as_array().map(Vec::len), Some(2));

        let resp_ren = msgs.iter().find(|m| m.get("id") == Some(&json!(6))).expect("rename");
        let ren_edits = resp_ren["result"]["changes"][uri]
            .as_array()
            .expect("rename edits");
        assert_eq!(ren_edits.len(), 2, "{resp_ren}");
        let renamed_src = apply_lsp_text_edits(src, ren_edits);
        assert_eq!(
            renamed_src,
            "let x = 1;\nlet z = 2;\neval z + missing;\n",
            "generic rename must narrow to exact identifier tokens, never delete statements"
        );

        let resp_cmp = msgs.iter().find(|m| m.get("id") == Some(&json!(7))).expect("completion");
        assert!(
            !resp_cmp["result"].as_array().expect("completion items").is_empty(),
            "expected grammar completions at expr position"
        );

        let resp_cl = msgs.iter().find(|m| m.get("id") == Some(&json!(8))).expect("codeLens");
        assert!(resp_cl["result"].is_array());
        let resp_ih = msgs.iter().find(|m| m.get("id") == Some(&json!(9))).expect("inlayHint");
        assert!(resp_ih["result"].is_array());
    }

    #[test]
    fn lsp_spec_toy_ir_full_stock_lsp_features() {
        let spec_path = ide_fixture_dir("toy_ir").join("kayo.toml");
        let engine = load_generic_engine(Some(&spec_path), None).expect("load toy_ir");
        let uri = "file:///demo.tir";
        let src = "block entry {\n  %a = const 1;\n  %b = add %a, %missing;\n  ret %b;\n}\n";

        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"tir","version":1,"text":src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/documentSymbol",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/hover",
            "params":{"textDocument":{"uri":uri},"position":{"line":1,"character":4}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":4,"method":"textDocument/definition",
            "params":{"textDocument":{"uri":uri},"position":{"line":3,"character":4}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":5,"method":"textDocument/references",
            "params":{"textDocument":{"uri":uri},"position":{"line":3,"character":4},"context":{"includeDeclaration":true}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":6,"method":"textDocument/rename",
            "params":{"textDocument":{"uri":uri},"position":{"line":3,"character":6},"newName":"%res"}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":7,"method":"textDocument/completion",
            "params":{"textDocument":{"uri":uri},"position":{"line":1,"character":2}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":8,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, engine).expect("serve toy_ir lsp");

        let msgs = parse_frames(&out_buf);
        let diag_notif = msgs
            .iter()
            .find(|m| m.get("method") == Some(&json!("textDocument/publishDiagnostics")))
            .expect("publishDiagnostics");
        let diags = diag_notif["params"]["diagnostics"].as_array().expect("diags");
        assert!(
            diags
                .iter()
                .any(|d| d["message"].as_str().unwrap_or("").contains("%missing")),
            "expected %missing diag: {diags:?}"
        );
        let resp_sym = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("sym");
        assert_eq!(resp_sym["result"].as_array().map(Vec::len), Some(3));
        let resp_hov = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("hover");
        assert!(resp_hov["result"]["contents"]["value"].as_str().unwrap_or("").contains("%a = const"));
        let resp_def = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).expect("def");
        assert_eq!(resp_def["result"]["range"]["start"]["line"], json!(2));
        let resp_refs = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).expect("refs");
        assert_eq!(resp_refs["result"].as_array().map(Vec::len), Some(2));
        let resp_ren = msgs.iter().find(|m| m.get("id") == Some(&json!(6))).expect("rename");
        let ren_edits = resp_ren["result"]["changes"][uri]
            .as_array()
            .expect("rename edits");
        assert_eq!(ren_edits.len(), 2, "{resp_ren}");
        let renamed_src = apply_lsp_text_edits(src, ren_edits);
        assert_eq!(
            renamed_src,
            "block entry {\n  %a = const 1;\n  %res = add %a, %missing;\n  ret %res;\n}\n",
            "toy_ir generic rename must preserve statements and replace only %b"
        );
        let resp_cmp = msgs.iter().find(|m| m.get("id") == Some(&json!(7))).expect("completion");
        assert!(!resp_cmp["result"].as_array().expect("completion").is_empty());
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "verifies grammarless capability gating, diagnostics, symbols, and overlays end-to-end")]
    fn lsp_spec_toy_isa_archetype3_grammarless_works_with_verify_overlays() {
        let spec_path = ide_fixture_dir("toy_isa").join("kayo.toml");
        let engine = load_generic_engine(Some(&spec_path), None)
            .expect("Archetype 3 grammarless spec must load without error");
        assert!(
            !engine
                .as_ref()
                .expect("generic engine")
                .capabilities()
                .has_grammar
        );

        let ok_uri = "file:///ok.isa";
        let bad_uri = "file:///bad.isa";
        let spec_uri = "file:///toy_isa_laws.kayo";
        let spec_src = std::fs::read_to_string(ide_fixture_dir("toy_isa").join("main.kayo"))
            .expect("read toy_isa main.kayo");

        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":ok_uri,"languageId":"isa","version":1,"text":"ISA:0102"}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":bad_uri,"languageId":"isa","version":1,"text":"NOP"}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":spec_uri,"languageId":"kayo","version":1,"text":spec_src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/documentSymbol",
            "params":{"textDocument":{"uri":ok_uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/codeLens",
            "params":{"textDocument":{"uri":spec_uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":4,"method":"textDocument/inlayHint",
            "params":{"textDocument":{"uri":spec_uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":5,"method":"textDocument/formatting",
            "params":{"textDocument":{"uri":ok_uri},"options":{"tabSize":4,"insertSpaces":true}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":6,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, engine).expect("serve toy_isa lsp");

        let msgs = parse_frames(&out_buf);
        let init_resp = msgs.iter().find(|m| m.get("id") == Some(&json!(1))).expect("init");
        let init_caps = &init_resp["result"]["capabilities"];
        assert_eq!(init_caps["hoverProvider"], json!(false), "{init_caps}");
        assert_eq!(init_caps["referencesProvider"], json!(false), "{init_caps}");
        assert_eq!(init_caps["renameProvider"], json!(false), "{init_caps}");
        assert_eq!(
            init_caps["documentFormattingProvider"],
            json!(false),
            "{init_caps}"
        );
        assert_eq!(
            init_caps["documentRangeFormattingProvider"],
            json!(false),
            "{init_caps}"
        );
        assert_eq!(
            init_caps["documentSymbolProvider"],
            json!(true),
            "{init_caps}"
        );
        let ok_diag = msgs
            .iter()
            .find(|m| {
                m.get("method") == Some(&json!("textDocument/publishDiagnostics"))
                    && m["params"]["uri"] == json!(ok_uri)
            })
            .expect("ok.isa diags");
        assert!(ok_diag["params"]["diagnostics"].as_array().expect("arr").is_empty());

        let bad_diag = msgs
            .iter()
            .find(|m| {
                m.get("method") == Some(&json!("textDocument/publishDiagnostics"))
                    && m["params"]["uri"] == json!(bad_uri)
            })
            .expect("bad.isa diags");
        assert!(
            bad_diag["params"]["diagnostics"]
                .as_array()
                .expect("arr")
                .iter()
                .any(|d| d["message"].as_str().unwrap_or("").contains("ISA:")),
            "expected ISA: prefix error: {bad_diag}"
        );

        let resp_sym = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("sym");
        assert_eq!(resp_sym["result"].as_array().map(Vec::len), Some(1));

        let resp_cl = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("codeLens");
        assert_eq!(resp_cl["result"].as_array().map(Vec::len), Some(2));

        let resp_ih = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).expect("inlayHint");
        assert_eq!(resp_ih["result"].as_array().map(Vec::len), Some(2));

        let resp_fmt = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).expect("fmt");
        assert_eq!(resp_fmt["result"], json!([]));
    }

    #[test]
    fn lsp_spec_kayo_lang_self_hosted_full_lsp_loop() {
        let spec_path = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
        let engine = load_generic_engine(Some(&spec_path), None)
            .expect("load semantics/kayo-lang/spec/kayo.toml");
        let uri = "file:///self_hosted_demo.kayo";
        let src = "\
pub fn helper(a: U64, b: U64) -> U64 {
    a + b
}

pub fn caller(x: U64) -> U64 {
    helper(x, 1)
}

law helper_comm: forall x: U64, y: U64 . helper(x, y) == helper(y, x);
";
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"kayo","version":1,"text":src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/hover",
            "params":{"textDocument":{"uri":uri},"position":{"line":5,"character":5}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/definition",
            "params":{"textDocument":{"uri":uri},"position":{"line":5,"character":5}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":4,"method":"textDocument/references",
            "params":{"textDocument":{"uri":uri},"position":{"line":5,"character":5},"context":{"includeDeclaration":true}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":5,"method":"textDocument/rename",
            "params":{"textDocument":{"uri":uri},"position":{"line":5,"character":5},"newName":"sum2"}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":6,"method":"textDocument/completion",
            "params":{"textDocument":{"uri":uri},"position":{"line":5,"character":4}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":7,"method":"textDocument/codeLens",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":8,"method":"textDocument/inlayHint",
            "params":{"textDocument":{"uri":uri}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":9,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, engine).expect("serve kayo-lang spec lsp");

        let msgs = parse_frames(&out_buf);
        let diag_notif = msgs
            .iter()
            .find(|m| m.get("method") == Some(&json!("textDocument/publishDiagnostics")))
            .expect("publishDiagnostics");
        assert!(
            diag_notif["params"]["diagnostics"]
                .as_array()
                .expect("diags")
                .is_empty(),
            "expected clean kayo-lang diagnostics: {diag_notif}"
        );
        let resp_hov = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("hover");
        assert!(
            resp_hov["result"]["contents"]["value"]
                .as_str()
                .unwrap_or("")
                .contains("fn helper"),
            "unexpected hover: {resp_hov}"
        );
        let resp_def = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("def");
        assert_eq!(resp_def["result"]["uri"], json!(uri));
        assert_eq!(resp_def["result"]["range"]["start"]["line"], json!(0));
        let resp_refs = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).expect("refs");
        assert!(
            resp_refs["result"].as_array().map_or(0, Vec::len) >= 2,
            "expected >= 2 refs: {resp_refs}"
        );
        let resp_ren = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).expect("rename");
        assert!(
            resp_ren["result"]["changes"][uri]
                .as_array()
                .map_or(0, Vec::len)
                >= 2,
            "expected >= 2 rename edits: {resp_ren}"
        );
        let resp_cmp = msgs.iter().find(|m| m.get("id") == Some(&json!(6))).expect("completion");
        assert!(!resp_cmp["result"].as_array().expect("completion").is_empty());
        let resp_cl = msgs.iter().find(|m| m.get("id") == Some(&json!(7))).expect("codeLens");
        assert_eq!(resp_cl["result"].as_array().map(Vec::len), Some(1));
        let resp_ih = msgs.iter().find(|m| m.get("id") == Some(&json!(8))).expect("inlayHint");
        assert_eq!(resp_ih["result"].as_array().map(Vec::len), Some(1));
    }

    struct PreemptibleMockProvider {
        v1_entered: Arc<AtomicBool>,
        v1_cancelled: Arc<AtomicBool>,
        v2_completed: Arc<AtomicUsize>,
    }

    impl IdeSemanticProvider for PreemptibleMockProvider {
        fn capabilities(&self) -> IdeCapabilities {
            IdeCapabilities {
                spec_name: "mock".to_owned(),
                world1_digest: "00".to_owned(),
                has_grammar: false,
                grammar_name: None,
                extensions: vec!["mock".to_owned()],
                has_diag: true,
                has_symbols: false,
                has_refs: false,
                has_hover: true,
                law_count: 0,
                machine_count: 0,
            }
        }

        fn analyze(
            &self,
            docs: &BTreeMap<String, String>,
            focus_uri: Option<&str>,
            cancel: &CancelToken,
        ) -> Result<IdeSemanticOutput, IdeProviderError> {
            let text = focus_uri
                .and_then(|u| docs.get(u))
                .map_or("", String::as_str);
            if text == "slow-v1" {
                self.v1_entered.store(true, Ordering::Release);
                let deadline = Instant::now() + Duration::from_secs(2);
                while Instant::now() < deadline {
                    if cancel.is_cancelled() {
                        self.v1_cancelled.store(true, Ordering::Release);
                        return Err(IdeProviderError::Cancelled);
                    }
                    std::thread::sleep(Duration::from_millis(5));
                }
            } else if text == "fast-v2" {
                self.v2_completed.fetch_add(1, Ordering::AcqRel);
            }
            Ok(IdeSemanticOutput::default())
        }

        fn hover(
            &self,
            _docs: &BTreeMap<String, String>,
            _uri: &str,
            _line: u32,
            _col: u32,
            _cancel: &CancelToken,
        ) -> Result<Option<IdeHover>, IdeProviderError> {
            Ok(None)
        }

        fn eval_query(
            &self,
            _query_name: &str,
            _args: &[Value],
            _cancel: &CancelToken,
        ) -> Result<Value, IdeProviderError> {
            Ok(Value::Null)
        }
    }

    #[test]
    fn lsp_cooperative_cancellation_and_did_change_preemption() {
        let v1_entered = Arc::new(AtomicBool::new(false));
        let v1_cancelled = Arc::new(AtomicBool::new(false));
        let v2_completed = Arc::new(AtomicUsize::new(0));
        let provider = Arc::new(PreemptibleMockProvider {
            v1_entered: Arc::clone(&v1_entered),
            v1_cancelled: Arc::clone(&v1_cancelled),
            v2_completed: Arc::clone(&v2_completed),
        });
        let engine = Some(GenericDslEngine::with_providers(None, Some(provider), None));

        let (pipe_reader, mut pipe_writer) = std::io::pipe().expect("os pipe");
        let (out_reader, mut out_writer) = std::io::pipe().expect("out pipe");
        let server = std::thread::spawn(move || {
            let mut br = BufReader::new(pipe_reader);
            serve_lsp_loop(&mut br, &mut out_writer, engine).expect("serve lsp");
        });

        let uri = "file:///preempt.mock";
        pipe_writer
            .write_all(&frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})))
            .expect("init");
        pipe_writer
            .write_all(&frame(&json!({
                "jsonrpc":"2.0","method":"textDocument/didOpen",
                "params":{"textDocument":{"uri":uri,"languageId":"mock","version":1,"text":"init"}}
            })))
            .expect("didOpen");
        pipe_writer
            .write_all(&frame(&json!({
                "jsonrpc":"2.0","method":"textDocument/didChange",
                "params":{"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":"slow-v1"}]}
            })))
            .expect("didChange v1");
        pipe_writer.flush().expect("flush");

        // Wait until slow-v1 is actively running inside the provider.
        let deadline = Instant::now() + Duration::from_secs(2);
        while !v1_entered.load(Ordering::Acquire) && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(v1_entered.load(Ordering::Acquire), "slow-v1 should have entered provider");

        // Send rapid didChange v2 to preempt v1, plus a request cancelled via $/cancelRequest!
        pipe_writer
            .write_all(&frame(&json!({
                "jsonrpc":"2.0","method":"textDocument/didChange",
                "params":{"textDocument":{"uri":uri,"version":3},"contentChanges":[{"text":"fast-v2"}]}
            })))
            .expect("didChange v2");
        pipe_writer
            .write_all(&frame(&json!({
                "jsonrpc":"2.0","id":42,"method":"textDocument/hover",
                "params":{"textDocument":{"uri":uri},"position":{"line":0,"character":0}}
            })))
            .expect("hover 42");
        pipe_writer
            .write_all(&frame(&json!({
                "jsonrpc":"2.0","method":"$/cancelRequest","params":{"id":42}
            })))
            .expect("cancel 42");
        pipe_writer
            .write_all(&frame(&json!({"jsonrpc":"2.0","id":99,"method":"shutdown","params":null})))
            .expect("shutdown");
        pipe_writer
            .write_all(&frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})))
            .expect("exit");
        drop(pipe_writer);

        server.join().expect("server thread");

        assert!(v1_cancelled.load(Ordering::Acquire), "slow-v1 should be cooperatively cancelled");
        assert_eq!(v2_completed.load(Ordering::Acquire), 1, "fast-v2 should complete");

        let mut raw_out = Vec::new();
        std::io::Read::read_to_end(&mut BufReader::new(out_reader), &mut raw_out).expect("read out");
        let msgs = parse_frames(&raw_out);
        let resp_42 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(42)))
            .expect("response for id 42");
        assert_eq!(
            resp_42["error"]["code"],
            json!(LSP_REQUEST_CANCELLED),
            "expected RequestCancelled (-32800) for id 42, got {resp_42}"
        );
    }

    #[test]
    fn lsp_protocol_lifecycle_errors_case_insensitive_header_and_response_frame_ignore() {
        // 1. Pre-initialize request -> -32002; unknown method -> -32601; post-shutdown -> -32600;
        //    malformed JSON -> -32700; incoming response frame ignored cleanly; lowercase header works.
        let mut input = Vec::new();
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 1, "method": "textDocument/hover",
            "params": {"textDocument": {"uri": "file:///a.kayo"}, "position": {"line": 0, "character": 0}}
        })));
        let init_body = serde_json::to_vec(
            &json!({"jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {}}),
        )
        .expect("init json");
        input.extend(format!("content-length: {}\r\n\r\n", init_body.len()).into_bytes());
        input.extend(init_body);
        // Incoming response frame from client (has id, no method) -> ignored with zero ping-pong.
        input.extend(frame(&json!({"jsonrpc": "2.0", "id": 999, "result": null})));
        // Unknown request method -> -32601.
        input.extend(frame(&json!({"jsonrpc": "2.0", "id": 3, "method": "kayo/unknownMethod", "params": {}})));
        // Malformed JSON frame -> -32700.
        let bad_json = b"{not valid json";
        input.extend(format!("Content-Length: {}\r\n\r\n", bad_json.len()).into_bytes());
        input.extend_from_slice(bad_json);
        // Shutdown then post-shutdown request -> -32600.
        input.extend(frame(&json!({"jsonrpc": "2.0", "id": 4, "method": "shutdown", "params": null})));
        input.extend(frame(&json!({"jsonrpc": "2.0", "id": 5, "method": "kayo/blastRadius", "params": {}})));
        input.extend(frame(&json!({"jsonrpc": "2.0", "method": "exit", "params": null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        let clean = serve_lsp_loop(&mut reader, &mut out_buf, None).expect("serve lsp");
        assert!(clean, "shutdown preceded exit");

        let msgs = parse_frames(&out_buf);
        let r1 = msgs.iter().find(|m| m.get("id") == Some(&json!(1))).expect("r1");
        assert_eq!(r1["error"]["code"], json!(LSP_SERVER_NOT_INITIALIZED));
        let r2 = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("r2");
        assert!(r2["result"]["capabilities"]["executeCommandProvider"]["commands"].is_array());
        assert!(msgs.iter().all(|m| m.get("id") != Some(&json!(999))));
        let r3 = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("r3");
        assert_eq!(r3["error"]["code"], json!(LSP_METHOD_NOT_FOUND));
        let parse_err = msgs
            .iter()
            .find(|m| m.get("error").and_then(|e| e.get("code")) == Some(&json!(LSP_PARSE_ERROR)))
            .expect("parse error -32700");
        assert_eq!(parse_err["id"], Value::Null);
        let r5 = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).expect("r5");
        assert_eq!(r5["error"]["code"], json!(LSP_INVALID_REQUEST));

        // 2. Exit without shutdown returns Ok(false) so main exits with code 1.
        let mut ungraceful = Vec::new();
        ungraceful.extend(frame(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})));
        ungraceful.extend(frame(&json!({"jsonrpc": "2.0", "method": "exit", "params": null})));
        let mut reader2 = Cursor::new(ungraceful);
        let mut out_buf2 = Vec::new();
        let clean2 = serve_lsp_loop(&mut reader2, &mut out_buf2, None).expect("serve ungraceful");
        assert!(!clean2, "exit without shutdown must return false");
    }

    #[test]
    fn lsp_native_rename_refuses_invalid_identifier_with_32602_and_execute_command_proves_law() {
        let uri = "file:///exec_cmd.kayo";
        let src = "pub fn inc(x: Int) -> Int {\n    x + 1\n}\nlaw inc_gt: forall x: Int . inc(x) == x + 1;\n";

        let mut input = Vec::new();
        input.extend(frame(&json!({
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
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {"textDocument": {"uri": uri, "languageId": "kayo", "version": 1, "text": src}}
        })));
        // Invalid newName ("123bad") must return JSON-RPC -32602 cleanly.
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/rename",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 0, "character": 7}, "newName": "123bad"}
        })));
        if kayo_dsl::lang::prove::z3_available() {
            input.extend(frame(&json!({
                "jsonrpc": "2.0",
                "id": 3,
                "method": "workspace/executeCommand",
                "params": {"command": "kayo.proveLaw", "arguments": [uri, "inc_gt"]}
            })));
            input.extend(frame(&json!({
                "jsonrpc": "2.0",
                "id": 4,
                "method": "textDocument/codeLens",
                "params": {"textDocument": {"uri": uri}}
            })));
        }
        input.extend(frame(&json!({"jsonrpc": "2.0", "id": 9, "method": "shutdown", "params": null})));
        input.extend(frame(&json!({"jsonrpc": "2.0", "method": "exit", "params": null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        let clean = serve_lsp_loop(&mut reader, &mut out_buf, None).expect("serve lsp");
        assert!(clean);

        let msgs = parse_frames(&out_buf);
        let r_ren = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("rename err");
        assert_eq!(r_ren["error"]["code"], json!(LSP_INVALID_PARAMS), "{r_ren}");

        if kayo_dsl::lang::prove::z3_available() {
            let r_cmd = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("exec cmd");
            assert!(r_cmd.get("error").is_none(), "{r_cmd}");
            let refresh_cl = msgs
                .iter()
                .find(|m| m.get("method") == Some(&json!("workspace/codeLens/refresh")))
                .expect("workspace/codeLens/refresh request");
            let refresh_ih = msgs
                .iter()
                .find(|m| m.get("method") == Some(&json!("workspace/inlayHint/refresh")))
                .expect("workspace/inlayHint/refresh request");
            assert!(
                refresh_cl.get("params").is_none(),
                "refresh requests must omit `params` rather than sending null: {refresh_cl}"
            );
            assert!(
                refresh_ih.get("params").is_none(),
                "refresh requests must omit `params` rather than sending null: {refresh_ih}"
            );
            let id_cl = refresh_cl["id"].as_u64().expect("numeric id on codeLens/refresh");
            let id_ih = refresh_ih["id"].as_u64().expect("numeric id on inlayHint/refresh");
            assert!(id_ih > id_cl, "server request IDs must be monotonically increasing");

            let r_cl = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).expect("codeLens");
            let title = r_cl["result"][0]["command"]["title"]
                .as_str()
                .unwrap_or("");
            assert!(
                title.contains("Proved"),
                "expected persistent provider to show Z3 Proved after kayo.proveLaw, got: {r_cl}"
            );
        }
    }

    #[test]
    fn vscode_generated_launch_args_have_no_duplicate_stdio_and_parse_via_lsp_args() {
        use clap::Parser as _;

        #[derive(Debug, clap::Parser)]
        struct LspArgsParser {
            #[command(flatten)]
            lsp: LspArgs,
        }

        let out = tempfile::tempdir().expect("tempdir");
        for (fixture, slug) in [("toy_lang", "toy-lang"), ("toy_isa", "toy-isa")] {
            let manifest = ide_fixture_dir(fixture).join("kayo.toml");
            let bundle_dir = out.path().join(slug);
            kayo_dsl::lang::emit_editor_bundles_for_path(&manifest, &bundle_dir, None)
                .expect("emit editor bundle");
            let ext_js = std::fs::read_to_string(
                bundle_dir.join("vscode").join(slug).join("extension.js"),
            )
            .expect("read generated extension.js");

            // Extract `const args = [...];` and any `args.push(...);` string tokens.
            let mut argv = vec!["kayo-lsp".to_owned()];
            let mut in_args = false;
            for line in ext_js.lines() {
                let t = line.trim();
                if let Some(rest) = t.strip_prefix("const args = [") {
                    in_args = true;
                    let inner = rest.trim_end_matches("];").trim();
                    for tok in inner.split(',') {
                        let s = tok.trim().trim_matches('"');
                        if !s.is_empty() && s != "lsp" {
                            argv.push(s.to_owned());
                        }
                    }
                } else if in_args && let Some(rest) = t.strip_prefix("args.push(") {
                    let inner = rest.trim_end_matches(");").trim();
                    for tok in inner.split(',') {
                        let tok = tok.trim();
                        if tok == "specPath" {
                            argv.push(manifest.display().to_string());
                        } else {
                            let s = tok.trim_matches('"');
                            if !s.is_empty() {
                                argv.push(s.to_owned());
                            }
                        }
                    }
                }
            }

            let stdio_count = argv.iter().filter(|a| a.as_str() == "--stdio").count();
            assert_eq!(
                stdio_count, 1,
                "expected exactly one --stdio in generated VS Code args for {fixture}: {argv:?}"
            );
            let parsed = LspArgsParser::try_parse_from(&argv)
                .unwrap_or_else(|e| panic!("failed to parse generated VS Code args {argv:?}: {e}"));
            assert!(parsed.lsp.stdio);
            assert_eq!(parsed.lsp.spec.as_deref(), Some(manifest.as_path()));
        }
    }

    fn apply_lsp_text_edits(src: &str, edits: &[Value]) -> String {
        let mut line_starts = vec![0_usize];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        let pos_to_byte = |pos: &Value| -> usize {
            let line = usize::try_from(pos["line"].as_u64().expect("line")).expect("line usize");
            let utf16_col =
                usize::try_from(pos["character"].as_u64().expect("character")).expect("col usize");
            let start = line_starts[line];
            let end = line_starts.get(line + 1).copied().unwrap_or(src.len());
            let slice = &src[start..end];
            let mut acc_u16 = 0_usize;
            for (rel_byte, ch) in slice.char_indices() {
                if acc_u16 == utf16_col {
                    return start + rel_byte;
                }
                acc_u16 += ch.len_utf16();
            }
            assert_eq!(acc_u16, utf16_col, "UTF-16 column out of bounds: {pos}");
            end
        };

        let mut spans: Vec<(usize, usize, &str)> = edits
            .iter()
            .map(|e| {
                let s = pos_to_byte(&e["range"]["start"]);
                let end = pos_to_byte(&e["range"]["end"]);
                let new_text = e["newText"].as_str().expect("newText");
                assert!(s <= end, "inverted edit range: {e}");
                (s, end, new_text)
            })
            .collect();
        spans.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
        for pair in spans.windows(2) {
            assert!(
                pair[1].1 <= pair[0].0,
                "overlapping LSP edits: {:?} vs {:?}",
                pair[1],
                pair[0]
            );
        }
        let mut out = src.to_owned();
        for (s, end, new_text) in spans {
            out.replace_range(s..end, new_text);
        }
        out
    }

    #[test]
    fn generic_rename_preserves_clean_let_and_rejects_invalid_new_name_with_lsp_error() {
        let spec_path = ide_fixture_dir("toy_lang").join("kayo.toml");
        let engine = load_generic_engine(Some(&spec_path), None).expect("load toy_lang");
        let uri = "file:///clean.toy";
        let src = "let x = 1;\neval x;\n";

        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"toy","version":1,"text":src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/rename",
            "params":{"textDocument":{"uri":uri},"position":{"line":1,"character":5},"newName":"y"}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/rename",
            "params":{"textDocument":{"uri":uri},"position":{"line":1,"character":5},"newName":"123bad"}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":4,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, engine).expect("serve toy_lang");

        let msgs = parse_frames(&out_buf);
        let ok_ren = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("ok rename");
        let edits = ok_ren["result"]["changes"][uri]
            .as_array()
            .expect("rename edits");
        assert_eq!(apply_lsp_text_edits(src, edits), "let y = 1;\neval y;\n");

        let bad_ren = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).expect("bad rename");
        assert_eq!(
            bad_ren["error"]["code"],
            json!(LSP_INVALID_PARAMS),
            "invalid newName in generic rename must return LSP -32602: {bad_ren}"
        );
    }

    #[test]
    fn diag_only_spec_omits_completion_provider_and_rejects_second_initialize() {
        let tmp = tempfile::tempdir().expect("tempdir");
        std::fs::write(
            tmp.path().join("kayo.toml"),
            "[package]\nname = \"diag-only\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [ide]\nextensions = [\"isa\"]\ndiag = \"isa_diag\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(
            tmp.path().join("main.kayo"),
            "pub struct IsaDiag { span: Span, message: Str, severity: Str, uri: Option<Str> }\n\
             pub query isa_diag(docs: List<(Str, Str)>) -> List<IsaDiag> { [] }\n",
        )
        .expect("write main.kayo");

        let engine = load_generic_engine(Some(&tmp.path().join("kayo.toml")), None)
            .expect("load diag-only spec");

        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":2,"method":"initialize","params":{}})));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":3,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop(&mut reader, &mut out_buf, engine).expect("serve diag-only");

        let msgs = parse_frames(&out_buf);
        let init1 = msgs.iter().find(|m| m.get("id") == Some(&json!(1))).expect("init1");
        assert!(
            init1["result"]["capabilities"]
                .get("completionProvider")
                .is_none(),
            "LSP 3.17 must omit completionProvider when unsupported rather than sending false: {init1}"
        );

        let init2 = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).expect("init2");
        assert_eq!(
            init2["error"]["code"],
            json!(LSP_INVALID_REQUEST),
            "second initialize request must return -32600: {init2}"
        );
    }

    #[test]
    fn wasm_sandbox_never_reads_unopened_host_files_or_dev_zero_from_spec_uris() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let secret_file = tmp.path().join("host_secret.txt");
        std::fs::write(&secret_file, "🚀secret_line\n").expect("write secret file");
        let secret_uri = kayo_dsl::lang::ide::file_uri_from_path(&secret_file);
        let workspace = WorkspaceEngine::new();
        let generic = GenericDslEngine::new_grammarless();

        let mut wasm_buf = None;
        let wasm_resolved = resolve_uri_source_text(
            &secret_uri,
            Some(&generic),
            &workspace,
            IdeSandbox::Wasm,
            &mut wasm_buf,
        );
        assert_eq!(
            wasm_resolved, None,
            "Wasm sandbox must never read unopened host filesystem URIs in generic spec mode"
        );
        assert!(wasm_buf.is_none());

        let mut builtin_wasm_buf = None;
        let builtin_wasm_resolved = resolve_uri_source_text(
            &secret_uri,
            None,
            &workspace,
            IdeSandbox::Wasm,
            &mut builtin_wasm_buf,
        );
        assert_eq!(
            builtin_wasm_resolved, Some("🚀secret_line\n"),
            "built-in Kayo mode (no --spec) keeps host file coordinate resolution even if --sandbox wasm is passed"
        );

        let mut native_buf = None;
        let native_resolved = resolve_uri_source_text(
            &secret_uri,
            None,
            &workspace,
            IdeSandbox::Native,
            &mut native_buf,
        );
        assert_eq!(native_resolved, Some("🚀secret_line\n"));

        #[cfg(unix)]
        {
            let mut dev_zero_buf = None;
            let dev_zero_resolved = resolve_uri_source_text(
                "file:///dev/zero",
                None,
                &workspace,
                IdeSandbox::Native,
                &mut dev_zero_buf,
            );
            assert_eq!(
                dev_zero_resolved, None,
                "file:///dev/zero must never be read even in native mode"
            );
            assert!(dev_zero_buf.is_none());
        }
    }

    fn lsp_range(sl: u32, sc: u32, el: u32, ec: u32) -> Value {
        json!({
            "start": { "line": sl, "character": sc },
            "end": { "line": el, "character": ec },
        })
    }

    const fn ide_range(start_line: u32, start_col: u32, end_line: u32, end_col: u32) -> IdeRange {
        IdeRange {
            start_line,
            start_col,
            end_line,
            end_col,
        }
    }

    #[test]
    fn unopened_target_ranges_never_use_requesting_doc_text() {
        let workspace = WorkspaceEngine::new();
        let mut generic = GenericDslEngine::new_grammarless();
        generic.update_document("file:///open.x", "🚀🚀ab\n".to_owned());
        let requesting_src = "🚀🚀🚀🚀🚀🚀\n";
        let closed_uri = "file:///nonexistent/closed.x";

        for (uri, range, expected) in [
            (closed_uri, ide_range(10, 5, 10, 8), lsp_range(9, 4, 9, 7)),
            (closed_uri, ide_range(1, 3, 1, 5), lsp_range(0, 2, 0, 4)),
            ("file:///open.x", ide_range(1, 3, 1, 5), lsp_range(0, 4, 0, 6)),
        ] {
            let loc = IdeLocation {
                uri: uri.to_owned(),
                range,
                name: String::new(),
                kind: String::new(),
            };
            let got = location_to_lsp(
                &loc, Some(&generic), &workspace, IdeSandbox::Wasm,
            );
            assert_eq!(got["range"], expected, "location in {uri}");

            let edits = BTreeMap::from([(uri.to_owned(), vec![(range, "n".to_owned())])]);
            let got = rename_map_to_lsp(
                edits, Some(&generic), &workspace, IdeSandbox::Wasm,
            );
            assert_eq!(got["changes"][uri][0]["range"], expected, "rename in {uri}");

            let diag = IdeDiagnostic {
                range: ide_range(1, 1, 1, 2),
                severity: kayo_dsl::lang::ide::IdeSeverity::Error,
                code: None,
                message: "m".to_owned(),
                hint: None,
                fix: None,
                related: vec![kayo_dsl::lang::ide::IdeRelatedInfo {
                    uri: Some(uri.to_owned()),
                    range,
                    message: "r".to_owned(),
                }],
            };
            let mut out = Vec::new();
            publish_diagnostics(
                &mut out,
                "file:///requesting.x",
                requesting_src,
                &[diag],
                Some(&generic),
                &workspace,
                IdeSandbox::Wasm,
            )
            .expect("publish");
            let msgs = parse_frames(&out);
            assert_eq!(
                msgs[0]["params"]["diagnostics"][0]["relatedInformation"][0]["location"]["range"],
                expected,
                "related info in {uri}"
            );
        }
    }

    #[test]
    fn range_to_lsp_keeps_explicit_lines_outside_known_text() {
        for (src, range, expected) in [
            ("ab\n", ide_range(1, 1, 9, 1), lsp_range(0, 0, 8, 0)),
            ("ab\n", ide_range(9, 3, 9, 5), lsp_range(8, 2, 8, 4)),
            ("ab\n", ide_range(9, 3, 1, 1), lsp_range(8, 2, 8, 2)),
            ("ab\n", ide_range(1, 2, 1, 500), lsp_range(0, 1, 0, 2)),
            ("🚀b\n", ide_range(1, 2, 1, 3), lsp_range(0, 2, 0, 3)),
        ] {
            assert_eq!(range_to_lsp(src, range), expected, "{src:?} {range:?}");
        }
    }

    #[test]
    fn lsp_tools_only_toy_lang_tools_preserves_grammar_formatting_and_hover() {
        let spec_path = ide_fixture_dir("toy_lang_tools").join("kayo.toml");
        let loaded = load_spec_engine_with_sandbox(&spec_path, None, IdeSandbox::Core, None, None)
            .expect("load pure [tools] toy_lang_tools");
        assert!(
            loaded.ide_format_fn.is_none(),
            "toy_lang_tools does not implement IdeFormatProvider"
        );
        assert!(loaded.engine.capabilities().has_grammar);
        assert!(loaded.engine.capabilities().has_hover);

        let uri = "file:///pure_tools.toy";
        let src = "let   x=1;\nlet x = 2;\neval x + missing;\n";
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"toy","version":1,"text":src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/hover",
            "params":{"textDocument":{"uri":uri},"position":{"line":0,"character":6}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/definition",
            "params":{"textDocument":{"uri":uri},"position":{"line":2,"character":5}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":4,"method":"textDocument/formatting",
            "params":{"textDocument":{"uri":uri},"options":{"tabSize":4,"insertSpaces":true}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":5,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out_buf = Vec::new();
        serve_lsp_loop_loaded(&mut reader, &mut out_buf, loaded).expect("serve toy_lang_tools");

        let msgs = parse_frames(&out_buf);
        let init_caps = &msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(1)))
            .expect("init")["result"]["capabilities"];
        assert_eq!(init_caps["hoverProvider"], json!(true), "{init_caps}");
        assert_eq!(
            init_caps["documentFormattingProvider"],
            json!(true),
            "grammar formatting must remain enabled when IdeFormatProvider is absent: {init_caps}"
        );
        assert_eq!(
            init_caps["documentRangeFormattingProvider"],
            json!(true),
            "{init_caps}"
        );

        let diag_notif = msgs
            .iter()
            .find(|m| m.get("method") == Some(&json!("textDocument/publishDiagnostics")))
            .expect("publishDiagnostics");
        assert!(
            diag_notif["params"]["diagnostics"]
                .as_array()
                .is_some_and(|d| d.len() >= 2),
            "{diag_notif}"
        );

        let hov = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(2)))
            .expect("hover");
        assert!(
            hov["result"]["contents"]["value"]
                .as_str()
                .unwrap_or("")
                .contains("let x"),
            "{hov}"
        );

        let def = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(3)))
            .expect("definition");
        assert_eq!(def["result"]["uri"], json!(uri));
        assert_eq!(def["result"]["range"]["start"]["line"], json!(1));

        let fmt_resp = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(4)))
            .expect("formatting");
        assert!(
            fmt_resp["result"].as_array().is_some_and(|e| !e.is_empty()),
            "grammar formatter should produce formatting edits: {fmt_resp}"
        );
    }

    fn write_grammarless_tools_fixture(dir: &Path, name: &str, tool_src: &str) -> PathBuf {
        std::fs::create_dir_all(dir.join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.join("tools")).expect("mkdir tools");
        let manifest = dir.join("kayo.toml");
        std::fs::write(
            &manifest,
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
                 [tools]\nide = \"tools/ide.kayo\"\n"
            ),
        )
        .expect("kayo.toml");
        std::fs::write(dir.join("src/main.kayo"), "pub fn noop() -> U8 { 0 }\n")
            .expect("main.kayo");
        std::fs::write(dir.join("tools/ide.kayo"), tool_src).expect("ide.kayo");
        manifest
    }

    #[test]
    fn lsp_tools_only_grammarless_without_hover_or_format_disables_both_providers() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let manifest = write_grammarless_tools_fixture(
            tmp.path(),
            "min-tools",
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> { [] }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine MinIde : IdeCore {\n\
                 rule diag = d;\n\
                 rule symbols = s;\n\
                 rule refs = r;\n\
             }\n",
        );

        let loaded = load_spec_engine_with_sandbox(&manifest, None, IdeSandbox::Core, None, None)
            .expect("load min-tools");
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":2,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));
        let mut reader = Cursor::new(input);
        let mut out = Vec::new();
        serve_lsp_loop_loaded(&mut reader, &mut out, loaded).expect("serve min-tools");
        let msgs = parse_frames(&out);
        let caps = &msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(1)))
            .expect("init")["result"]["capabilities"];
        assert_eq!(caps["hoverProvider"], json!(false), "{caps}");
        assert_eq!(caps["documentFormattingProvider"], json!(false), "{caps}");
        assert_eq!(caps["definitionProvider"], json!(true), "{caps}");
    }

    #[test]
    fn lsp_tools_only_grammarless_with_ide_format_provider_advertises_and_formats() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let manifest = write_grammarless_tools_fixture(
            tmp.path(),
            "fmt-tools",
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeFormatProvider, IdeRef, IdeSymbol};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> { [] }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             fn f(src: Str) -> Str { if Str::starts_with(src, \"FMT:\") { src } else { \"FMT:\" ++ src } }\n\
             pub machine FmtIde : IdeCore, IdeFormatProvider {\n\
                 rule diag = d;\n\
                 rule symbols = s;\n\
                 rule refs = r;\n\
                 rule fmt = f;\n\
             }\n",
        );

        let loaded = load_spec_engine_with_sandbox(&manifest, None, IdeSandbox::Core, None, None)
            .expect("load fmt-tools");
        assert_eq!(
            loaded.ide_format_fn.as_deref(),
            Some(kayo_dsl::lang::tool_contract::synthesized_tool_fn_name("FmtIde", "fmt").as_str())
        );
        let uri = "file:///doc.bin";
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"bin","version":1,"text":"hello"}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/formatting",
            "params":{"textDocument":{"uri":uri},"options":{"tabSize":4,"insertSpaces":true}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":3,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));
        let mut reader = Cursor::new(input);
        let mut out = Vec::new();
        serve_lsp_loop_loaded(&mut reader, &mut out, loaded).expect("serve fmt-tools");
        let msgs = parse_frames(&out);
        let caps = &msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(1)))
            .expect("init")["result"]["capabilities"];
        assert_eq!(caps["hoverProvider"], json!(false), "{caps}");
        assert_eq!(
            caps["documentFormattingProvider"],
            json!(true),
            "IdeFormatProvider must advertise documentFormattingProvider even without grammar: {caps}"
        );
        assert_eq!(caps["documentRangeFormattingProvider"], json!(false), "{caps}");

        let fmt_resp = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(2)))
            .expect("formatting");
        let edits = fmt_resp["result"].as_array().expect("edits array");
        assert_eq!(edits.len(), 1, "{fmt_resp}");
        assert_eq!(edits[0]["newText"], json!("FMT:hello"), "{fmt_resp}");
    }

    #[test]
    fn lsp_handler_selects_stateful_ide_core_on_core_and_refuses_cleanly_on_native() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let manifest = write_grammarless_tools_fixture(
            tmp.path(),
            "stateful-lsp",
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> { [] }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine ToyIde : IdeCore { rule diag = d; rule symbols = s; rule refs = r; }\n\
             pub machine CachedIde : IdeCore {\n\
                 tapes { count: U64 }\n\
                 rule diag(files: List<(Str, Str)>) -> List<IdeDiag> { count: c => c + 1 } where {\n\
                     [new IdeDiag {\n\
                         span: span_of(files),\n\
                         message: \"stateful-ok\",\n\
                         severity: \"warning\",\n\
                         code: Option::Some(\"ST\"),\n\
                         hint: Option::None,\n\
                         uri: Option::None,\n\
                         related: [],\n\
                     }]\n\
                 }\n\
                 rule symbols(files: List<(Str, Str)>) -> List<IdeSymbol> { count: c => c + 1 } where { [] }\n\
                 rule refs(files: List<(Str, Str)>) -> List<IdeRef> { count: c => c + 1 } where { [] }\n\
             }\n",
        );

        let loaded_core = load_generic_loaded_with_sandbox(
            Some(&manifest),
            None,
            Some("CachedIde"),
            IdeSandbox::Core,
            None,
            None,
        )
        .expect("load CachedIde on Core")
        .expect("Some loaded");
        let uri = "file:///doc.bin";
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"bin","version":1,"text":"hi"}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":2,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));
        let mut reader = Cursor::new(input.clone());
        let mut out = Vec::new();
        serve_lsp_loop_loaded(&mut reader, &mut out, loaded_core).expect("serve stateful core");
        let msgs = parse_frames(&out);
        let pub_diag = msgs
            .iter()
            .find(|m| m.get("method") == Some(&json!("textDocument/publishDiagnostics")))
            .expect("publishDiagnostics");
        assert_eq!(
            pub_diag["params"]["diagnostics"][0]["message"],
            json!("stateful-ok"),
            "{pub_diag}"
        );

        // Under strict `--sandbox native`, loads cleanly and publishes explicit refusal diagnostic.
        let loaded_native = load_generic_loaded_with_sandbox(
            Some(&manifest),
            None,
            Some("CachedIde"),
            IdeSandbox::Native,
            None,
            None,
        )
        .expect("load CachedIde on Native without failing at load time")
        .expect("Some loaded");
        let mut reader_n = Cursor::new(input);
        let mut out_n = Vec::new();
        serve_lsp_loop_loaded(&mut reader_n, &mut out_n, loaded_native)
            .expect("serve stateful native refusal");
        let msgs_n = parse_frames(&out_n);
        let pub_diag_n = msgs_n
            .iter()
            .find(|m| m.get("method") == Some(&json!("textDocument/publishDiagnostics")))
            .expect("publishDiagnostics on native");
        assert!(
            pub_diag_n["params"]["diagnostics"][0]["message"]
                .as_str()
                .is_some_and(|m| m.contains("stateful") && m.contains("--sandbox core")),
            "expected explicit stateful refusal on native: {pub_diag_n}"
        );
    }

    #[test]
    fn lsp_tool_formatter_disables_range_formatting_and_formats_standalone_tool() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("fmt_range_guard");
        std::fs::create_dir_all(proj.join("src")).expect("mkdir src");
        std::fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        std::fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"fmt-range-guard\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"Mini\"\nextensions = [\"mini\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(
            proj.join("src/main.kayo"),
            "enum E { Id(Str) }\n\
             tokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Ident: Str = \"[a-z]+\", }\n\
             grammar Mini: L <-> E {\n\
                 Ident(x) \";\" <-> E::Id(x);\n\
             }\n",
        )
        .expect("write main.kayo");
        std::fs::write(
            proj.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_mini(src: Str) -> Str {\n\
                 if Str::starts_with(src, \"TOOL:\") { src } else { \"TOOL:\" ++ src }\n\
             }\n\
             pub machine MiniFmt : IdeFormatProvider { rule fmt = fmt_mini; }\n",
        )
        .expect("write tools/fmt.kayo");

        let loaded = load_spec_engine_with_sandbox(&proj, None, IdeSandbox::Core, None, None)
            .expect("load grammar + format-only tool");
        assert!(loaded.ide_format_tool.is_some());

        let uri = "file:///a.mini";
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"mini","version":1,"text":"a;"}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/formatting",
            "params":{"textDocument":{"uri":uri},"options":{"tabSize":4,"insertSpaces":true}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":3,"method":"textDocument/rangeFormatting",
            "params":{
                "textDocument":{"uri":uri},
                "range":{"start":{"line":0,"character":0},"end":{"line":0,"character":2}},
                "options":{"tabSize":4,"insertSpaces":true}
            }
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":4,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));
        let mut reader = Cursor::new(input);
        let mut out = Vec::new();
        serve_lsp_loop_loaded(&mut reader, &mut out, loaded).expect("serve lsp");
        let msgs = parse_frames(&out);

        let caps = &msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(1)))
            .expect("init")["result"]["capabilities"];
        assert_eq!(caps["documentFormattingProvider"], json!(true), "{caps}");
        assert_eq!(
            caps["documentRangeFormattingProvider"],
            json!(false),
            "range formatting must NOT be advertised when a tool formatter is active: {caps}"
        );

        let fmt_resp = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(2)))
            .expect("formatting resp");
        assert_eq!(fmt_resp["result"][0]["newText"], json!("TOOL:a;"), "{fmt_resp}");

        let range_resp = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(3)))
            .expect("rangeFormatting resp");
        assert_eq!(
            range_resp["result"],
            json!([]),
            "range formatting must not bypass active tool formatter: {range_resp}"
        );
    }

    #[test]
    fn lsp_watch_reload_registers_or_warns_when_formatting_capability_changes() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let no_fmt_src = "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> { [] }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine BareIde : IdeCore { rule diag = d; rule symbols = s; rule refs = r; }\n";
        let with_fmt_src = "import kayo_ide::ide::{IdeCore, IdeDiag, IdeFormatProvider, IdeRef, IdeSymbol};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> { [] }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             fn f(src: Str) -> Str { src }\n\
             pub machine BareIde : IdeCore, IdeFormatProvider {\n\
                 rule diag = d; rule symbols = s; rule refs = r; rule fmt = f;\n\
             }\n";

        // Case A: client supports dynamic registration -> emits `client/registerCapability`.
        let dir_a = tmp.path().join("dyn_reg");
        let manifest_a = write_grammarless_tools_fixture(&dir_a, "dyn-reg", no_fmt_src);
        let mut watcher_a = SpecWatcher::new(manifest_a.clone(), None)
            .with_sandbox(IdeSandbox::Core, None, None)
            .with_poll_interval(std::time::Duration::ZERO);
        let loaded_a = load_spec_engine_with_sandbox(&manifest_a, None, IdeSandbox::Core, None, None)
            .expect("load initial a");
        let mut generic_a = Some(loaded_a.engine);
        let mut verify_a = Some(loaded_a.verify);
        let mut fmt_fn_a = loaded_a.ide_format_fn;
        let mut fmt_tool_a = loaded_a.ide_format_tool;
        let mut refresh_a = RefreshState {
            formatting: DynamicCapSlot {
                dynamic_registration: true,
                advertised: false,
                static_advertised: false,
                live_reg_id: None,
            },
            ..RefreshState::default()
        };
        std::fs::write(dir_a.join("tools/ide.kayo"), with_fmt_src).expect("add IdeFormatProvider");
        let mut out_a = Vec::new();
        handle_spec_watcher_poll(
            &mut watcher_a,
            &mut generic_a,
            &mut verify_a,
            &mut fmt_fn_a,
            &mut fmt_tool_a,
            &BTreeMap::new(),
            &mut BTreeMap::new(),
            &mut refresh_a,
            IdeSandbox::Core,
            &mut out_a,
        )
        .expect("poll reload a");
        let msgs_a = parse_frames(&out_a);
        assert!(
            msgs_a.iter().any(|m| {
                m.get("method") == Some(&json!("client/registerCapability"))
                    && m["params"]["registrations"][0]["method"]
                        == json!("textDocument/formatting")
            }),
            "expected dynamic client/registerCapability for textDocument/formatting: {msgs_a:?}"
        );
        assert!(refresh_a.formatting.advertised);

        // Case B: client lacks dynamic registration -> emits `window/showMessage` warning.
        let dir_b = tmp.path().join("no_dyn_reg");
        let manifest_b = write_grammarless_tools_fixture(&dir_b, "no-dyn-reg", no_fmt_src);
        let mut watcher_b = SpecWatcher::new(manifest_b.clone(), None)
            .with_sandbox(IdeSandbox::Core, None, None)
            .with_poll_interval(std::time::Duration::ZERO);
        let loaded_b = load_spec_engine_with_sandbox(&manifest_b, None, IdeSandbox::Core, None, None)
            .expect("load initial b");
        let mut generic_b = Some(loaded_b.engine);
        let mut verify_b = Some(loaded_b.verify);
        let mut fmt_fn_b = loaded_b.ide_format_fn;
        let mut fmt_tool_b = loaded_b.ide_format_tool;
        let mut refresh_b = RefreshState::default();
        std::fs::write(dir_b.join("tools/ide.kayo"), with_fmt_src).expect("add IdeFormatProvider b");
        let mut out_b = Vec::new();
        handle_spec_watcher_poll(
            &mut watcher_b,
            &mut generic_b,
            &mut verify_b,
            &mut fmt_fn_b,
            &mut fmt_tool_b,
            &BTreeMap::new(),
            &mut BTreeMap::new(),
            &mut refresh_b,
            IdeSandbox::Core,
            &mut out_b,
        )
        .expect("poll reload b");
        let msgs_b = parse_frames(&out_b);
        assert!(
            msgs_b.iter().any(|m| {
                m.get("method") == Some(&json!("window/showMessage"))
                    && m["params"]["message"]
                        .as_str()
                        .is_some_and(|s| s.contains("restart"))
            }),
            "expected window/showMessage restart notice when client lacks dynamicRegistration: {msgs_b:?}"
        );
    }

    #[test]
    fn r2b_m5_dynamic_formatting_registration_uses_exact_ids_and_handles_static_capabilities() {
        // 1. Dynamic registration tracks exact per-capability IDs across enable/disable cycles.
        let mut state = RefreshState {
            formatting: DynamicCapSlot {
                dynamic_registration: true,
                advertised: false,
                static_advertised: false,
                live_reg_id: None,
            },
            range_formatting: DynamicCapSlot {
                dynamic_registration: true,
                advertised: false,
                static_advertised: false,
                live_reg_id: None,
            },
            ..RefreshState::default()
        };
        let mut out = Vec::new();
        // Enable both (grammar added): registers kayo-fmt-1 and kayo-range-fmt-2.
        state
            .sync_formatting_capabilities(&mut out, true, false)
            .expect("enable both");
        // Disable range formatting (tool formatter added): must unregister kayo-range-fmt-2.
        state
            .sync_formatting_capabilities(&mut out, true, true)
            .expect("disable range");
        // Disable formatting too: must unregister kayo-fmt-1 (NOT kayo-fmt-2!).
        state
            .sync_formatting_capabilities(&mut out, false, false)
            .expect("disable fmt");

        let msgs = parse_frames(&out);
        assert_eq!(msgs.len(), 4, "{msgs:?}");
        assert_eq!(msgs[0]["method"], json!("client/registerCapability"));
        assert_eq!(msgs[0]["params"]["registrations"][0]["id"], json!("kayo-fmt-1"));
        assert_eq!(
            msgs[0]["params"]["registrations"][0]["method"],
            json!("textDocument/formatting")
        );
        assert_eq!(msgs[1]["method"], json!("client/registerCapability"));
        assert_eq!(
            msgs[1]["params"]["registrations"][0]["id"],
            json!("kayo-range-fmt-2")
        );
        assert_eq!(msgs[2]["method"], json!("client/unregisterCapability"));
        assert_eq!(
            msgs[2]["params"]["unregisterations"][0]["id"],
            json!("kayo-range-fmt-2")
        );
        assert_eq!(msgs[3]["method"], json!("client/unregisterCapability"));
        assert_eq!(
            msgs[3]["params"]["unregisterations"][0]["id"],
            json!("kayo-fmt-1")
        );

        // 2. Statically advertised capabilities never unregister bogus `kayo-fmt-0` / `kayo-range-fmt-0`,
        //    and instead emit `window/showMessage` restart notice even when client supports dynamicRegistration.
        let mut static_state = RefreshState {
            formatting: DynamicCapSlot {
                dynamic_registration: true,
                advertised: true,
                static_advertised: true,
                live_reg_id: None,
            },
            range_formatting: DynamicCapSlot {
                dynamic_registration: true,
                advertised: true,
                static_advertised: true,
                live_reg_id: None,
            },
            ..RefreshState::default()
        };
        let mut out_s = Vec::new();
        static_state
            .sync_formatting_capabilities(&mut out_s, true, true)
            .expect("disable static range formatting");
        let msgs_s = parse_frames(&out_s);
        assert!(
            !msgs_s
                .iter()
                .any(|m| m.get("method") == Some(&json!("client/unregisterCapability"))),
            "must never send unregisterCapability for a statically advertised capability: {msgs_s:?}"
        );
        assert!(
            msgs_s.iter().any(|m| {
                m.get("method") == Some(&json!("window/showMessage"))
                    && m["params"]["message"]
                        .as_str()
                        .is_some_and(|s| s.contains("restart"))
            }),
            "must emit restart notice when static capability changes: {msgs_s:?}"
        );
    }

    #[test]
    fn r2b_m4_minor_lsp_tool_formatting_rejects_non_idempotent_and_blank_erasing_output() {
        let tmp = tempfile::tempdir().expect("tempdir");
        for (name, body, expect_err_substr) in [
            ("non_idemp", "fn f(src: Str) -> Str { \"X:\" ++ src }", "not idempotent"),
            ("blank_erase", "fn f(_src: Str) -> Str { \"\\n\" }", "whitespace-only"),
        ] {
            let dir = tmp.path().join(name);
            let manifest = write_grammarless_tools_fixture(
                &dir,
                name,
                &format!(
                    "import kayo_ide::ide::{{IdeCore, IdeDiag, IdeFormatProvider, IdeRef, IdeSymbol}};\n\
                     fn d(files: List<(Str, Str)>) -> List<IdeDiag> {{ [] }}\n\
                     fn s(files: List<(Str, Str)>) -> List<IdeSymbol> {{ [] }}\n\
                     fn r(files: List<(Str, Str)>) -> List<IdeRef> {{ [] }}\n\
                     {body}\n\
                     pub machine BadFmt : IdeCore, IdeFormatProvider {{\n\
                         rule diag = d; rule symbols = s; rule refs = r; rule fmt = f;\n\
                     }}\n"
                ),
            );
            let loaded = load_spec_engine_with_sandbox(&manifest, None, IdeSandbox::Core, None, None)
                .expect("load fixture");
            let uri = "file:///doc.bin";
            let mut input = Vec::new();
            input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
            input.extend(frame(&json!({
                "jsonrpc":"2.0","method":"textDocument/didOpen",
                "params":{"textDocument":{"uri":uri,"languageId":"bin","version":1,"text":"1+2"}}
            })));
            input.extend(frame(&json!({
                "jsonrpc":"2.0","id":2,"method":"textDocument/formatting",
                "params":{"textDocument":{"uri":uri},"options":{"tabSize":4,"insertSpaces":true}}
            })));
            input.extend(frame(&json!({"jsonrpc":"2.0","id":3,"method":"shutdown","params":null})));
            input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));
            let mut reader = Cursor::new(input);
            let mut out = Vec::new();
            serve_lsp_loop_loaded(&mut reader, &mut out, loaded).expect("serve lsp");
            let msgs = parse_frames(&out);
            let fmt_resp = msgs
                .iter()
                .find(|m| m.get("id") == Some(&json!(2)))
                .expect("formatting resp");
            assert_eq!(
                fmt_resp["result"],
                json!([]),
                "{name}: unsafe formatter output must not be applied: {fmt_resp}"
            );
            assert!(
                msgs.iter().any(|m| {
                    m.get("method") == Some(&json!("window/logMessage"))
                        && m["params"]["message"]
                            .as_str()
                            .is_some_and(|s| s.contains(expect_err_substr))
                }),
                "{name}: expected window/logMessage containing `{expect_err_substr}`: {msgs:?}"
            );
        }
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn r2b_m4_lsp_standalone_tool_formatting_honors_wasm_fuel_limit() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("lsp_wasm_fuel");
        std::fs::create_dir_all(proj.join("src")).expect("mkdir src");
        std::fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        std::fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"lsp-wasm-fuel\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"Mini\"\nextensions = [\"mini\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(
            proj.join("src/main.kayo"),
            "enum E { Id(Str) }\n\
             tokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Ident: Str = \"[a-z]+\", }\n\
             grammar Mini: L <-> E { Ident(x) \";\" <-> E::Id(x); }\n",
        )
        .expect("write main.kayo");
        std::fs::write(
            proj.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_mini(src: Str) -> Str {\n\
                 if Str::starts_with(src, \"TOOL:\") { src } else { \"TOOL:\" ++ src }\n\
             }\n\
             pub machine MiniFmt : IdeFormatProvider { rule fmt = fmt_mini; }\n",
        )
        .expect("write tools/fmt.kayo");

        let loaded = load_spec_engine_with_sandbox(&proj, None, IdeSandbox::Wasm, Some(1), None)
            .expect("load wasm-fuel=1 spec");
        let uri = "file:///a.mini";
        let mut input = Vec::new();
        input.extend(frame(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"mini","version":1,"text":"a;"}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/formatting",
            "params":{"textDocument":{"uri":uri},"options":{"tabSize":4,"insertSpaces":true}}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":3,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));
        let mut reader = Cursor::new(input);
        let mut out = Vec::new();
        serve_lsp_loop_loaded(&mut reader, &mut out, loaded).expect("serve wasm lsp");
        let msgs = parse_frames(&out);
        let fmt_resp = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(2)))
            .expect("formatting resp");
        assert_eq!(
            fmt_resp["result"],
            json!([]),
            "wasm_fuel=1 must trap and prevent formatting edits: {fmt_resp}"
        );
        assert!(
            msgs.iter().any(|m| {
                m.get("method") == Some(&json!("window/logMessage"))
                    && m["params"]["message"]
                        .as_str()
                        .is_some_and(|s| s.contains("formatting failed"))
            }),
            "expected window/logMessage for fuel-exhausted tool formatting: {msgs:?}"
        );
    }

    #[test]
    fn r2a_m6_lsp_initialize_workspace_roots_blocks_rename_with_closed_sibling_importer() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let ws_root = tmp.path().join("ws");
        let lib_dir = ws_root.join("lib");
        let app_dir = ws_root.join("app");
        std::fs::create_dir_all(&lib_dir).expect("mkdir lib");
        std::fs::create_dir_all(&app_dir).expect("mkdir app");

        std::fs::write(
            lib_dir.join("kayo.toml"),
            "[package]\nname = \"lib\"\nversion = \"0.1.0\"\nentry = \"m.kayo\"\n",
        )
        .expect("write lib/kayo.toml");
        let lib_src = "pub fn f(x: U64) -> U64 {\n    x + 1\n}\n";
        let lib_path = lib_dir.join("m.kayo");
        std::fs::write(&lib_path, lib_src).expect("write lib/m.kayo");

        std::fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [dependencies]\nlib = { path = \"../lib\" }\n",
        )
        .expect("write app/kayo.toml");
        std::fs::write(
            app_dir.join("main.kayo"),
            "import lib::m::{f};\npub fn run(x: U64) -> U64 { f(x) }\n",
        )
        .expect("write app/main.kayo");

        let ws_uri = kayo_dsl::lang::ide::file_uri_from_path(&ws_root);
        let lib_uri = kayo_dsl::lang::ide::file_uri_from_path(&lib_path);

        let mut input = Vec::new();
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":1,"method":"initialize",
            "params":{"rootUri": ws_uri, "workspaceFolders": [{"uri": ws_uri, "name": "ws"}]}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":lib_uri,"languageId":"kayo","version":1,"text":lib_src}}
        })));
        input.extend(frame(&json!({
            "jsonrpc":"2.0","id":2,"method":"textDocument/rename",
            "params":{"textDocument":{"uri":lib_uri},"position":{"line":0,"character":7},"newName":"f2"}
        })));
        input.extend(frame(&json!({"jsonrpc":"2.0","id":3,"method":"shutdown","params":null})));
        input.extend(frame(&json!({"jsonrpc":"2.0","method":"exit","params":null})));

        let mut reader = Cursor::new(input);
        let mut out = Vec::new();
        serve_lsp_loop(&mut reader, &mut out, None).expect("serve lsp");
        let msgs = parse_frames(&out);
        let rename_resp = msgs
            .iter()
            .find(|m| m.get("id") == Some(&json!(2)))
            .expect("rename resp");
        assert!(
            rename_resp.get("error").is_some(),
            "rename must be refused when closed sibling package app imports lib::m::{{f}}: {rename_resp}"
        );
        assert!(
            rename_resp["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("unopened file") && m.contains("app")),
            "unexpected rename refusal message: {rename_resp}"
        );
    }
}
