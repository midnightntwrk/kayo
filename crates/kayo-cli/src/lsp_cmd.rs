#![forbid(unsafe_code)]
//! `kayo lsp` (LSP 3.17 JSON-RPC server over stdio), sharing the incremental
//! [`WorkspaceEngine`] and [`GenericDslEngine`] with `kayo inspect`.

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as _;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};

use clap::Args;
use kayo_dsl::lang::core_ir::{CoreGrammar, CoreProgram, DeclNamespace};
use kayo_dsl::lang::ide::{
    CancelToken, CompletionCandidate, GenericDslEngine, IdeCodeLens, IdeDiagnostic, IdeInlayHint,
    IdeLocation, IdeRange, IdeSemanticProvider, IdeSymbol, IdeVerifyOverlayProvider,
    WorkspaceEngine, uri_to_local_path,
};
use kayo_dsl::lang::ide_native::NativeIdeProvider;
use kayo_dsl::lang::ide_provider::CoreEvalIdeProvider;
use kayo_dsl::lang::ide_verify::CachedVerifyOverlayProvider;
use kayo_dsl::lang::load_and_elaborate_with_overrides;
use serde_json::{Map as JsonMap, Value, json};

use crate::CliError;
use crate::lsp_watch::{SpecReloadEvent, SpecWatcher};

/// JSON-RPC 2.0 / LSP 3.17 `RequestCancelled` error code.
const LSP_REQUEST_CANCELLED: i32 = -32800;

/// Semantic provider execution backend for [`load_generic_engine_with_backend`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum IdeProviderBackend {
    /// Direct `CoreEval` interpreter for sub-second `--watch-spec` hot-reloads.
    CoreEval,
}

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
                );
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
/// # Errors
/// Returns [`CliError`] on invalid `--spec` / `--watch-spec` / `--sandbox` or fatal stdio errors.
pub fn run_lsp(args: &LspArgs) -> Result<(), CliError> {
    if args.watch_spec && args.spec.is_none() {
        return Err(CliError::InvalidArgument(
            "`--watch-spec` requires `--spec <spec>`".to_owned(),
        ));
    }
    validate_ide_sandbox(args.sandbox)?;
    kayo_dsl::lang::prove::register_ide_law_prover();
    let generic = load_generic_engine_with_sandbox(
        args.spec.as_deref(),
        args.grammar.as_deref(),
        args.sandbox,
        args.wasm_fuel,
        args.wasm_max_memory_bytes,
    )?;
    let watcher = if args.watch_spec {
        args.spec
            .as_ref()
            .map(|p| SpecWatcher::new(p.clone(), args.grammar.clone()))
    } else {
        None
    };
    let stdout = io::stdout();
    let mut reader = BufReader::new(io::stdin());
    let mut writer = stdout.lock();
    serve_lsp_loop_with_watcher(&mut reader, &mut writer, generic, watcher)
}

#[cfg(test)]
pub(crate) fn load_generic_engine(
    spec: Option<&Path>,
    grammar_name: Option<&str>,
) -> Result<Option<GenericDslEngine>, CliError> {
    load_generic_engine_with_sandbox(spec, grammar_name, IdeSandbox::Native, None, None)
}

pub(crate) fn load_generic_engine_with_backend(
    spec: Option<&Path>,
    grammar_name: Option<&str>,
    backend: IdeProviderBackend,
) -> Result<Option<GenericDslEngine>, CliError> {
    let sandbox = match backend {
        IdeProviderBackend::CoreEval => IdeSandbox::Core,
    };
    load_generic_engine_with_sandbox(spec, grammar_name, sandbox, None, None)
}

#[expect(
    clippy::large_stack_frames,
    reason = "loads and elaborates a user specification project into semantic + verify providers"
)]
pub(crate) fn load_generic_engine_with_sandbox(
    spec: Option<&Path>,
    grammar_name: Option<&str>,
    sandbox: IdeSandbox,
    wasm_fuel: Option<u64>,
    wasm_max_memory_bytes: Option<usize>,
) -> Result<Option<GenericDslEngine>, CliError> {
    validate_ide_sandbox(sandbox)?;
    let Some(spec_path) = spec else {
        if grammar_name.is_some() {
            return Err(CliError::InvalidArgument(
                "`--grammar <Name>` requires `--spec <spec>`".to_owned(),
            ));
        }
        return Ok(None);
    };

    let (core, mut ide_spec, spec_name, spec_source) =
        if spec_path.is_dir()
            || spec_path
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"))
        {
            let manifest_path = if spec_path.is_dir() {
                spec_path.join("kayo.toml")
            } else {
                spec_path.to_path_buf()
            };
            let loaded = Box::new(
                kayo_dsl::lang::project::load_project(&manifest_path).map_err(|e| {
                    CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
                })?,
            );
            let entry_source = std::fs::read_to_string(loaded.manifest.entry_path()).ok();
            let name = if loaded.manifest.name.is_empty() {
                spec_path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("spec")
                    .to_owned()
            } else {
                loaded.manifest.name.clone()
            };
            (loaded.core, loaded.manifest.ide, name, entry_source)
        } else {
            let (_, core) = load_and_elaborate_with_overrides(spec_path, &BTreeMap::new())
                .map_err(|e| {
                    CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
                })?;
            let entry_source = std::fs::read_to_string(spec_path).ok();
            let name = spec_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("spec")
                .to_owned();
            (core, None, name, entry_source)
        };

    let selected_grammar = select_grammar(&core, spec_path, grammar_name, ide_spec.as_ref())?;
    if let Some(ref mut ide) = ide_spec
        && grammar_name.is_some()
    {
        ide.grammar = selected_grammar.as_ref().map(|g| g.name.clone());
    }

    let core = Arc::new(core);
    let semantic = build_ide_semantic_provider(
        Arc::clone(&core),
        ide_spec,
        spec_name,
        sandbox,
        wasm_fuel,
        wasm_max_memory_bytes,
    )?;
    let mut verify = CachedVerifyOverlayProvider::new(Arc::clone(&core));
    if let Some(src) = spec_source {
        verify = verify.with_spec_source(src);
    }
    let verify: Arc<dyn IdeVerifyOverlayProvider> = Arc::new(verify);

    Ok(Some(GenericDslEngine::with_providers(
        selected_grammar,
        Some(semantic),
        Some(verify),
    )))
}

fn select_grammar(
    core: &CoreProgram,
    spec_path: &Path,
    cli_grammar: Option<&str>,
    ide_spec: Option<&kayo_dsl::lang::manifest::IdeManifestSpec>,
) -> Result<Option<CoreGrammar>, CliError> {
    if let Some(name) = cli_grammar {
        return find_grammar_by_name(core, name)
            .cloned()
            .map(Some)
            .ok_or_else(|| {
                if core.grammars.is_empty() {
                    CliError::InvalidArgument(format!(
                        "grammar `{name}` not found in `{}` (spec defines no `grammar` declarations)",
                        spec_path.display()
                    ))
                } else {
                    let avail: Vec<&str> = core.grammars.iter().map(|g| g.name.as_str()).collect();
                    CliError::InvalidArgument(format!(
                        "grammar `{name}` not found in `{}` (available: {})",
                        spec_path.display(),
                        avail.join(", ")
                    ))
                }
            });
    }

    if let Some(ide_grammar) = ide_spec.and_then(|i| i.grammar.as_deref()) {
        return find_grammar_by_name(core, ide_grammar)
            .cloned()
            .map(Some)
            .ok_or_else(|| {
                let avail: Vec<&str> = core.grammars.iter().map(|g| g.name.as_str()).collect();
                CliError::InvalidArgument(format!(
                    "[ide].grammar `{ide_grammar}` not found in `{}` (available: {})",
                    spec_path.display(),
                    avail.join(", ")
                ))
            });
    }

    match core.grammars.as_slice() {
        [] => Ok(None),
        [single] => Ok(Some(single.clone())),
        many => {
            let avail: Vec<&str> = many.iter().map(|g| g.name.as_str()).collect();
            Err(CliError::InvalidArgument(format!(
                "spec `{}` defines multiple grammars ({}); specify `--grammar <Name>`",
                spec_path.display(),
                avail.join(", ")
            )))
        }
    }
}

fn find_grammar_by_name<'a>(core: &'a CoreProgram, raw: &str) -> Option<&'a CoreGrammar> {
    let name = raw.trim();
    if let Some(found) = core.grammars.iter().find(|g| g.name == name) {
        return Some(found);
    }
    if let Some((mod_prefix, local)) = name.rsplit_once("::") {
        let mangled = format!("{}__{local}", mod_prefix.replace("::", "__"));
        if let Some(found) = core.grammars.iter().find(|g| g.name == mangled) {
            return Some(found);
        }
        let suffix = format!("::{mod_prefix}");
        if let Some(found) = core.grammars.iter().find(|g| {
            core.decl_modules.source_name(&g.name) == local
                && core
                    .decl_modules
                    .get(DeclNamespace::Grammar, &g.name)
                    .is_some_and(|owner| owner == mod_prefix || owner.ends_with(&suffix))
        }) {
            return Some(found);
        }
        return None;
    }
    core.grammars
        .iter()
        .find(|g| core.decl_modules.source_name(&g.name) == name)
}

struct QueuedMsg {
    msg: Value,
    method: String,
    id: Option<Value>,
    cancel: CancelToken,
}

#[derive(Default)]
struct DispatchQueue {
    queue: VecDeque<QueuedMsg>,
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
) -> Result<(), CliError> {
    serve_lsp_loop_with_watcher(reader, writer, generic, None)
}

/// Core JSON-RPC 2.0 / LSP 3.17 framing & dispatch loop with cooperative cancellation, rapid
/// `didChange` preemption, and optional `--watch-spec` hot-reload.
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "complete LSP 3.17 request/notification dispatcher with cooperative cancellation and hot-reload"
)]
fn serve_lsp_loop_with_watcher<R: BufRead + Send, W: Write>(
    reader: &mut R,
    writer: &mut W,
    mut generic: Option<GenericDslEngine>,
    mut watcher: Option<SpecWatcher>,
) -> Result<(), CliError> {
    let shared = Arc::new((Mutex::new(DispatchQueue::default()), Condvar::new()));

    std::thread::scope(|scope| {
        let reader_shared = Arc::clone(&shared);
        scope.spawn(move || {
            loop {
                match read_lsp_message(reader) {
                    Ok(Some(msg)) => {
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
                                    if item.id.as_ref().is_some_and(|i| id_key(i) == key) {
                                        item.cancel.cancel();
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
                                && guard
                                    .queue
                                    .iter()
                                    .all(|q| q.id.is_none() && q.method == "textDocument/didChange")
                                && let Some(uri) = msg
                                    .pointer("/params/textDocument/uri")
                                    .and_then(Value::as_str)
                                && let Some((active_uri, active_tok)) = &guard.active_did_change
                                && active_uri == uri
                            {
                                active_tok.cancel();
                            }
                            guard.queue.push_back(QueuedMsg {
                                msg,
                                method,
                                id,
                                cancel,
                            });
                            drop(guard);
                            reader_shared.1.notify_one();
                        }
                        if is_exit {
                            break;
                        }
                    }
                    Ok(None) => {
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
        let mut open_docs: BTreeMap<String, String> = BTreeMap::new();
        let mut shutdown_requested = false;

        loop {
            if let Some(spec_watcher) = watcher.as_mut() {
                handle_spec_watcher_poll(spec_watcher, &mut generic, &open_docs, writer)?;
            }

            let next = {
                let mut guard = shared
                    .0
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                loop {
                    if let Some(item) = guard.queue.pop_front() {
                        if let Some(req_id) = &item.id {
                            guard
                                .in_flight
                                .insert(id_key(req_id), item.cancel.clone());
                        }
                        if item.method == "textDocument/didChange"
                            && let Some(uri) = item
                                .msg
                                .pointer("/params/textDocument/uri")
                                .and_then(Value::as_str)
                        {
                            // Coalesce consecutive rapid `didChange` notifications for the same URI.
                            if let Some(front) = guard.queue.front()
                                && front.method == "textDocument/didChange"
                                && front
                                    .msg
                                    .pointer("/params/textDocument/uri")
                                    .and_then(Value::as_str)
                                    == Some(uri)
                            {
                                item.cancel.cancel();
                                continue;
                            }
                            guard.active_did_change = Some((uri.to_owned(), item.cancel.clone()));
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

            let Some(item) = next else {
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

                match method.as_str() {
                    "initialize" => {
                        let result = json!({
                            "capabilities": {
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
                            },
                            "serverInfo": {
                                "name": "kayo-lsp",
                                "version": env!("CARGO_PKG_VERSION"),
                            }
                        });
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &result)?;
                        }
                    }
                    "initialized" => {}
                    "shutdown" => {
                        shutdown_requested = true;
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &Value::Null)?;
                        }
                    }
                    "exit" => return Ok(true),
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
                                )?;
                            }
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
                            if let Some(g) = &mut generic {
                                g.close_document(uri);
                            } else {
                                workspace.close_document(uri);
                            }
                            publish_diagnostics(writer, uri, "", &[], generic.as_ref(), &workspace)?;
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
                        let (line, col) = lsp_position_1based(src_text, &params);
                        let hover = if let Some(g) = &generic {
                            g.hover(uri, line, col)
                        } else {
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
                            location_to_lsp(&loc, src_text, generic.as_ref(), &workspace)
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
                                location_to_lsp(loc, src_text, generic.as_ref(), &workspace)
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
                        let result = if new_name.is_empty() {
                            Value::Null
                        } else if let Some(g) = &generic {
                            let edits_by_uri = g.rename_edits(uri, line, col, new_name);
                            rename_map_to_lsp(edits_by_uri, src_text, generic.as_ref(), &workspace)
                        } else {
                            let locs = workspace.references(uri, line, col);
                            let mut edits_by_uri: BTreeMap<String, Vec<(IdeRange, String)>> =
                                BTreeMap::new();
                            for loc in locs {
                                edits_by_uri
                                    .entry(loc.uri)
                                    .or_default()
                                    .push((loc.range, new_name.to_owned()));
                            }
                            rename_map_to_lsp(edits_by_uri, src_text, generic.as_ref(), &workspace)
                        };
                        if let Some(req_id) = &id {
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &result)?;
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
                            g.code_lenses(uri)
                        } else {
                            workspace_code_lenses(&workspace, uri, &cancel)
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
                            g.inlay_hints(uri)
                        } else {
                            workspace_inlay_hints(&workspace, uri, &cancel)
                        };
                        let req_start_line = params
                            .pointer("/range/start/line")
                            .and_then(Value::as_u64)
                            .and_then(|v| u32::try_from(v).ok());
                        let req_end_line = params
                            .pointer("/range/end/line")
                            .and_then(Value::as_u64)
                            .and_then(|v| u32::try_from(v).ok());
                        let lsp_hints: Vec<Value> = hints
                            .iter()
                            .filter_map(|hint| {
                                let (l0, c0, _, _) = IdeRange {
                                    start_line: hint.line,
                                    start_col: hint.col,
                                    end_line: hint.line,
                                    end_col: hint.col,
                                }
                                .to_lsp_utf16(src_text);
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
                    "textDocument/formatting" => {
                        let uri = params
                            .pointer("/textDocument/uri")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let (orig_text, formatted) = if let Some(g) = &generic {
                            (
                                g.source_text(uri).unwrap_or(""),
                                g.format_document(uri).ok(),
                            )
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
                        let src_text = if let Some(g) = &generic {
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
                            write_lsp_result_or_cancel(writer, req_id, &cancel, &Value::Null)?;
                        }
                    }
                }
                Ok(shutdown_requested && method == "exit")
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
        Ok(())
    })
}

fn handle_spec_watcher_poll<W: Write>(
    watcher: &mut SpecWatcher,
    generic: &mut Option<GenericDslEngine>,
    open_docs: &BTreeMap<String, String>,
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
            summary,
        } => {
            for (uri, text) in open_docs {
                next_engine.update_document(uri, text.clone());
            }
            *generic = Some(*next_engine);
            let empty_ws = WorkspaceEngine::new();
            if let Some(g) = generic.as_ref() {
                for (uri, text) in open_docs {
                    let src_text = g.source_text(uri).unwrap_or(text.as_str());
                    let diags = g.diagnostics(uri);
                    publish_diagnostics(writer, uri, src_text, diags, Some(g), &empty_ws)?;
                }
            }
            write_lsp_message(
                writer,
                &json!({
                    "jsonrpc": "2.0",
                    "method": "workspace/codeLens/refresh",
                    "params": Value::Null,
                }),
            )?;
            write_lsp_message(
                writer,
                &json!({
                    "jsonrpc": "2.0",
                    "method": "workspace/inlayHint/refresh",
                    "params": Value::Null,
                }),
            )?;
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

fn write_cancelled_response<W: Write>(writer: &mut W, req_id: &Value) -> Result<(), CliError> {
    write_lsp_message(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {
                "code": LSP_REQUEST_CANCELLED,
                "message": "Request cancelled",
            }
        }),
    )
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

fn location_to_lsp(
    loc: &IdeLocation,
    fallback_src: &str,
    generic: Option<&GenericDslEngine>,
    workspace: &WorkspaceEngine,
) -> Value {
    let open_src = if let Some(g) = generic {
        g.source_text(&loc.uri)
    } else {
        workspace.snapshot(&loc.uri).map(|s| s.text.as_str())
    };
    let disk_src;
    let target_src = if let Some(s) = open_src {
        s
    } else if let Some(path) = uri_to_local_path(&loc.uri)
        && let Ok(text) = std::fs::read_to_string(path)
    {
        disk_src = text;
        disk_src.as_str()
    } else {
        fallback_src
    };
    json!({
        "uri": loc.uri,
        "range": range_to_lsp(target_src, loc.range),
    })
}

fn rename_map_to_lsp(
    edits_by_uri: BTreeMap<String, Vec<(IdeRange, String)>>,
    fallback_src: &str,
    generic: Option<&GenericDslEngine>,
    workspace: &WorkspaceEngine,
) -> Value {
    if edits_by_uri.is_empty() {
        return Value::Null;
    }
    let mut changes = JsonMap::new();
    for (target_uri, edits) in edits_by_uri {
        let open_src = if let Some(g) = generic {
            g.source_text(&target_uri)
        } else {
            workspace.snapshot(&target_uri).map(|s| s.text.as_str())
        };
        let disk_src;
        let target_src = if let Some(s) = open_src {
            s
        } else if let Some(path) = uri_to_local_path(&target_uri)
            && let Ok(text) = std::fs::read_to_string(path)
        {
            disk_src = text;
            disk_src.as_str()
        } else {
            fallback_src
        };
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

fn workspace_code_lenses(
    workspace: &WorkspaceEngine,
    uri: &str,
    cancel: &CancelToken,
) -> Vec<IdeCodeLens> {
    let Some(snap) = workspace.snapshot(uri) else {
        return Vec::new();
    };
    let Some(core) = snap.core.as_ref() else {
        return Vec::new();
    };
    let provider = CachedVerifyOverlayProvider::new(Arc::new(core.clone()))
        .with_spec_source(snap.text.clone());
    provider.code_lenses(uri, &snap.text, cancel).unwrap_or_default()
}

fn workspace_inlay_hints(
    workspace: &WorkspaceEngine,
    uri: &str,
    cancel: &CancelToken,
) -> Vec<IdeInlayHint> {
    let Some(snap) = workspace.snapshot(uri) else {
        return Vec::new();
    };
    let Some(core) = snap.core.as_ref() else {
        return Vec::new();
    };
    let provider = CachedVerifyOverlayProvider::new(Arc::new(core.clone()))
        .with_spec_source(snap.text.clone());
    provider.inlay_hints(uri, &snap.text, cancel).unwrap_or_default()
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
                        let rel_src = if rel_uri == uri {
                            src
                        } else {
                            let s = lookup_open_source(rel_uri, generic, workspace);
                            if s.is_empty() { src } else { s }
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
        assert_eq!(
            resp_ren["result"]["changes"][uri].as_array().map(Vec::len),
            Some(2)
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
            "params":{"textDocument":{"uri":uri},"position":{"line":3,"character":4},"newName":"%res"}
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
        assert_eq!(
            resp_ren["result"]["changes"][uri].as_array().map(Vec::len),
            Some(2)
        );
        let resp_cmp = msgs.iter().find(|m| m.get("id") == Some(&json!(7))).expect("completion");
        assert!(!resp_cmp["result"].as_array().expect("completion").is_empty());
    }

    #[test]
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
}
