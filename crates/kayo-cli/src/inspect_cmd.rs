#![forbid(unsafe_code)]
//! `kayo inspect`: 1-shot structured semantic, diagnostic, symbol, hover, blast-radius, query,
//! capabilities, spec-diff, and Z3 proof inspection for humans and AI agents.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use clap::{Args, Subcommand};
use kayo_dsl::lang::ast::TopItem;
use kayo_dsl::lang::cache::ArtifactCache;
use kayo_dsl::lang::core_eval::NormativeLimits;
use kayo_dsl::lang::core_hash::QualKey;
use kayo_dsl::lang::core_ir::{CoreGrammar, CoreProgram, DeclNamespace, Param, TypeExpr};
use kayo_dsl::lang::ide::{
    CancelToken, GenericDslEngine, IdeBlastRadius, IdeCapabilities, IdeDiagnostic, IdeHover,
    IdeLocation, IdeSemanticProvider, IdeSeverity, IdeSymbol, IdeVerifyOverlayProvider,
    LawProofEntry, LawProofStatus, TryLawRequest, TryLawVerdict, WorkspaceEngine,
    file_uri_from_path,
};
use kayo_dsl::lang::manifest::{IdeManifestSpec, KayoManifest, KayoWorkspace};
use kayo_dsl::lang::module_sources::ModuleSources;
use kayo_dsl::lang::parser::parse_program;
use kayo_dsl::lang::resolve::{ResolvedTarget, qualified_module_id};
use kayo_dsl::lang::tool_contract::{ToolHandlerInfo, extract_tool_handlers};
use kayo_dsl::lang::{
    LoadMode, WORKSPACE_ROOT_ESCAPE_CODE, load_and_elaborate_with_mode_confined,
    load_and_elaborate_with_overrides_confined,
};
use kayo_lang_verify::lang::ide_verify::CachedVerifyOverlayProvider;
use kayo_lang_verify::lang::tool_provider::{
    ToolSandbox, WasmToolLimits, call_tool_rule_with_wasm_limits,
};
use kayo_lang_verify::lang::tool_registry::DiscoveredToolHandler;
use serde::Serialize;
use serde_json::{Value as JsonValue, json};

use crate::CliError;
use crate::inspect_diff::{self, DiffSpecOptions, DiffSpecReport};
use crate::lsp_cmd::{
    IdeSandbox, build_ide_semantic_provider, ide_spec_uses_stateful_machine_rule,
    validate_ide_sandbox,
};

/// Maximum single source file size read by `kayo inspect`, `kayo mcp`, and `--diff-spec` (32 MiB).
pub(crate) const MAX_INSPECT_FILE_BYTES: u64 = 32 * 1024 * 1024;

/// Converts a local filesystem path (relative or absolute) into a canonical RFC 3986 `file://` URI.
#[must_use]
pub(crate) fn local_file_uri(path: &Path) -> String {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().map_or_else(|_| path.to_path_buf(), |cwd| cwd.join(path))
    };
    file_uri_from_path(&abs)
}

/// Reads raw bytes from a regular file on disk while enforcing [`MAX_INSPECT_FILE_BYTES`].
///
/// Rejects non-regular files (`/dev/zero`, FIFOs, sockets, directories) before opening and caps
/// the underlying read via `Read::take(MAX_INSPECT_FILE_BYTES + 1)` so growing or zero-reported
/// special files can never exhaust memory.
pub(crate) fn read_bounded_bytes(path: &Path) -> Result<Vec<u8>, CliError> {
    let meta = fs::metadata(path)?;
    if !meta.is_file() {
        return Err(CliError::InvalidArgument(format!(
            "path `{}` is not a regular file",
            path.display()
        )));
    }
    if meta.len() > MAX_INSPECT_FILE_BYTES {
        return Err(CliError::InvalidArgument(format!(
            "file `{}` exceeds maximum inspect size of {} bytes",
            path.display(),
            MAX_INSPECT_FILE_BYTES
        )));
    }
    let file = fs::File::open(path)?;
    let mut buf = Vec::new();
    file.take(MAX_INSPECT_FILE_BYTES + 1).read_to_end(&mut buf)?;
    if (buf.len() as u64) > MAX_INSPECT_FILE_BYTES {
        return Err(CliError::InvalidArgument(format!(
            "file `{}` exceeds maximum inspect size of {} bytes",
            path.display(),
            MAX_INSPECT_FILE_BYTES
        )));
    }
    Ok(buf)
}

/// Reads a regular UTF-8 file from disk while enforcing [`MAX_INSPECT_FILE_BYTES`].
pub(crate) fn read_bounded_utf8(path: &Path) -> Result<String, CliError> {
    let bytes = read_bounded_bytes(path)?;
    String::from_utf8(bytes).map_err(|e| {
        CliError::Io(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("file `{}` is not valid UTF-8: {e}", path.display()),
        ))
    })
}

/// Opens the default per-user CAS store as an [`ArtifactCache`], returning `None` if unavailable.
#[must_use]
pub(crate) fn open_default_artifact_cache() -> Option<Arc<dyn ArtifactCache>> {
    let dir = crate::cache_adapter::default_user_cas_dir()?;
    kayo_cas_core::store::CasStore::open(&dir)
        .ok()
        .map(|store| Arc::new(store) as Arc<dyn ArtifactCache>)
}

/// Subcommands under `kayo inspect`.
#[derive(Debug, Clone, Subcommand)]
pub enum InspectSubcommand {
    /// Explain a canonical Kayo diagnostic refusal code (or `--list` all registered codes).
    Explain(crate::explain_cmd::ExplainArgs),
    /// Inspect, query, slice, bisect, fork, pin, or replay `.itf.json` and `.ktrc` traces.
    Trace(Box<crate::trace_cmd::TraceArgs>),
    /// Discover, invoke, and verify `[tools]` effect handler machines.
    Tools(crate::tools_cmd::ToolsArgs),
}

/// Command-line arguments for `kayo inspect` (dual human/agent query CLI).
#[derive(Debug, Clone, Default, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "CLI argument struct exposes independent boolean flags for `kayo inspect`"
)]
pub struct InspectArgs {
    /// Optional subcommand (`explain`, `trace`, or `tools`).
    #[command(subcommand)]
    pub subcommand: Option<InspectSubcommand>,
    /// Target `.kayo` (or user-DSL with `--spec`) source file.
    pub file: Option<PathBuf>,
    /// Optional 1-based cursor position `LINE:COL` for hover and go-to-definition queries.
    #[arg(long)]
    pub at: Option<String>,
    /// Symbol-name lookup returning matching symbols, definition, references, and hover without `LINE:COL`.
    #[arg(long)]
    pub symbol: Option<String>,
    /// 1-shot World-2 query or pure function evaluation returning structured JSON.
    #[arg(long)]
    pub query: Option<String>,
    /// Check an ad-hoc `law` expression or declaration via bounded Z3 SMT.
    #[arg(long)]
    pub try_law: Option<String>,
    /// Optional Z3 solver resource limit override for `--prove` and `--try-law`.
    #[arg(long)]
    pub rlimit: Option<u32>,
    /// Return static `IdeCapabilities` JSON for `--spec` (or the built-in `.kayo` engine).
    #[arg(long)]
    pub capabilities: bool,
    /// Internal baseline specification path populated by `kayo mcp` (`kayo_diff_spec`).
    #[arg(skip)]
    pub diff_spec: Option<PathBuf>,
    /// Internal corpus path populated by `kayo mcp` (`kayo_diff_spec`).
    #[arg(skip)]
    pub corpus: Option<PathBuf>,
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
    /// Optional `.kayo` specification or `kayo.toml` to inspect a user DSL file or specification.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations.
    #[arg(long)]
    pub grammar: Option<String>,
    /// Explicit `[tools]` `IdeCore` handler name (`<Handler>` or `<tool>::<Handler>`) when `--spec` exports multiple `IdeCore` handlers.
    #[arg(long)]
    pub handler: Option<String>,
    /// Semantic provider sandbox backend (`wasm` by default when `wasm-hooks` is enabled, else `core`; `native` requires explicit opt-in).
    #[arg(long, value_enum, default_value_t = IdeSandbox::default())]
    pub sandbox: IdeSandbox,
    /// Optional per-call Wasmtime fuel ceiling when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_fuel: Option<u64>,
    /// Optional per-call Wasmtime linear-memory cap in bytes when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_max_memory_bytes: Option<usize>,
    /// Internal confinement root propagated by `kayo serve mcp --workspace-root`.
    #[arg(skip)]
    pub(crate) workspace_root: Option<PathBuf>,
}

/// Symbol-name addressing result returned by `--symbol <NAME>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IdeSymbolLookup {
    /// Queried symbol name.
    pub query: String,
    /// Matching document symbols.
    pub matches: Vec<IdeSymbol>,
    /// Resolved primary definition location, if found.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub definition: Option<IdeLocation>,
    /// All resolved references to the symbol.
    pub references: Vec<IdeLocation>,
    /// Hover documentation at the symbol's definition site, if available.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hover: Option<IdeHover>,
}

#[derive(Debug, Serialize)]
struct InspectReport {
    schema: &'static str,
    file: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    capabilities: Option<IdeCapabilities>,
    #[serde(skip_serializing_if = "Option::is_none")]
    diagnostics: Option<Vec<IdeDiagnostic>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbols: Option<Vec<IdeSymbol>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    hover: Option<IdeHover>,
    #[serde(skip_serializing_if = "Option::is_none")]
    definition: Option<IdeLocation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbol_lookup: Option<IdeSymbolLookup>,
    #[serde(skip_serializing_if = "Option::is_none")]
    query_result: Option<JsonValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    try_law: Option<TryLawVerdict>,
    #[serde(skip_serializing_if = "Option::is_none")]
    blast_radius: Option<IdeBlastRadius>,
    #[serde(skip_serializing_if = "Option::is_none")]
    laws: Option<Vec<LawProofEntry>>,
}

enum InspectOutcome {
    Capabilities(IdeCapabilities),
    DiffSpec(Box<DiffSpecReport>),
    Report(Box<InspectReport>),
}

/// Composite BLAKE3 fingerprint covering all loaded `.kayo` module sources (including imports and
/// World-2 `query` bodies), `kayo.toml` raw bytes (root + path dependencies), and selected grammar.
#[derive(Debug, Clone)]
pub(crate) struct SpecFingerprint {
    pub(crate) spec_digest: String,
    pub(crate) world1_digest: String,
    pub(crate) manifest_path: Option<PathBuf>,
    pub(crate) manifest_hash: Option<[u8; 32]>,
    pub(crate) dep_manifests: BTreeMap<PathBuf, [u8; 32]>,
    pub(crate) module_files: BTreeMap<PathBuf, [u8; 32]>,
    pub(crate) absent_manifests: BTreeSet<PathBuf>,
}

impl SpecFingerprint {
    /// Verifies that every manifest and `.kayo` module file hashed into [`Self::spec_digest`] is
    /// still present and byte-for-byte identical on disk (single pass, no re-elaboration).
    #[must_use]
    pub(crate) fn is_unchanged_on_disk(&self) -> bool {
        if let (Some(path), Some(expected)) = (&self.manifest_path, &self.manifest_hash) {
            let Ok(bytes) = fs::read(path) else {
                return false;
            };
            if blake3::hash(&bytes).as_bytes() != expected {
                return false;
            }
        }
        for (path, expected) in &self.dep_manifests {
            let Ok(bytes) = fs::read(path) else {
                return false;
            };
            if blake3::hash(&bytes).as_bytes() != expected {
                return false;
            }
        }
        for (path, expected) in &self.module_files {
            let Ok(bytes) = fs::read(path) else {
                return false;
            };
            if blake3::hash(&bytes).as_bytes() != expected {
                return false;
            }
        }
        for path in &self.absent_manifests {
            if path.exists() {
                return false;
            }
        }
        true
    }
}

/// Canonical effective-formatter helper shared across `kayo lsp` and `kayo inspect --diff-spec`.
///
/// Precedence: `ide_format_fn` (`IdeCore` + `IdeFormatProvider`) -> standalone `ide_format_tool`
/// (honoring `sandbox` and `WasmToolLimits`) -> grammar fallback (`engine.format_document`).
/// When `check_safety` is `true` (LSP editing), rejects whitespace-only erasure of non-blank
/// input and non-idempotent formatter output (`fmt(fmt(x)) != fmt(x)`).
pub(crate) fn format_generic_document(
    engine: &GenericDslEngine,
    uri: &str,
    ide_format_fn: Option<&str>,
    ide_format_tool: Option<&DiscoveredToolHandler>,
    sandbox: IdeSandbox,
    wasm_limits: Option<WasmToolLimits>,
    check_safety: bool,
) -> Result<Option<String>, String> {
    let Some(src) = engine.source_text(uri) else {
        return Ok(None);
    };
    if let Some(fmt_fn) = ide_format_fn {
        let invoke = |input: &str| -> Result<String, String> {
            let val = engine
                .eval_query(fmt_fn, &[JsonValue::String(input.to_owned())])
                .map_err(|e| format!("formatter `{fmt_fn}` failed: {e}"))?;
            match val {
                JsonValue::String(out) => Ok(out),
                other => Err(format!(
                    "formatter `{fmt_fn}` returned non-string value: {other}"
                )),
            }
        };
        let formatted = run_formatter_with_guard(fmt_fn, src, invoke, check_safety)?;
        return Ok(Some(formatted));
    }
    if let Some(fmt_tool) = ide_format_tool {
        let tool_sandbox = match sandbox {
            IdeSandbox::Core => ToolSandbox::Core,
            IdeSandbox::Wasm => ToolSandbox::Wasm,
            IdeSandbox::Native => ToolSandbox::Auto,
        };
        let label = format!("{}::fmt", fmt_tool.info.handler);
        let invoke = |input: &str| -> Result<String, String> {
            let outcome = call_tool_rule_with_wasm_limits(
                fmt_tool,
                "fmt",
                &json!([input]),
                None,
                tool_sandbox,
                NormativeLimits::DEFAULT,
                wasm_limits,
            )
            .map_err(|e| format!("formatter tool `{label}` failed: {e}"))?;
            match outcome.result {
                JsonValue::String(out) => Ok(out),
                other => Err(format!(
                    "formatter tool `{label}` returned non-string value: {other}"
                )),
            }
        };
        let formatted = run_formatter_with_guard(&label, src, invoke, check_safety)?;
        return Ok(Some(formatted));
    }
    Ok(engine.format_document(uri).ok())
}

fn run_formatter_with_guard(
    label: &str,
    src: &str,
    invoke: impl Fn(&str) -> Result<String, String>,
    check_safety: bool,
) -> Result<String, String> {
    let first = invoke(src)?;
    if check_safety {
        if !src.trim().is_empty() && first.trim().is_empty() {
            return Err(format!(
                "formatter `{label}` produced empty output (or whitespace-only) for non-empty input"
            ));
        }
        if first != src {
            let second = invoke(&first)?;
            if second != first {
                return Err(format!(
                    "formatter `{label}` is not idempotent: fmt(fmt(x)) != fmt(x)"
                ));
            }
        }
    }
    Ok(first)
}

/// Loaded `--spec` engine bundle combining [`GenericDslEngine`], the configured
/// [`IdeSemanticProvider`], [`CachedVerifyOverlayProvider`], and composite [`SpecFingerprint`].
pub(crate) struct LoadedSpecEngine {
    pub(crate) core: Arc<CoreProgram>,
    pub(crate) engine: GenericDslEngine,
    pub(crate) verify: Arc<CachedVerifyOverlayProvider>,
    pub(crate) fingerprint: SpecFingerprint,
    pub(crate) extensions: Vec<String>,
    pub(crate) ide_format_fn: Option<String>,
    pub(crate) ide_format_tool: Option<DiscoveredToolHandler>,
    selected_grammar: Option<CoreGrammar>,
    ide_spec: Option<IdeManifestSpec>,
    spec_name: String,
    pub(crate) sandbox: IdeSandbox,
    pub(crate) wasm_fuel: Option<u64>,
    pub(crate) wasm_max_memory_bytes: Option<usize>,
    has_stateful_ide_core: bool,
}

impl LoadedSpecEngine {
    /// Formats `uri` using the spec's effective formatter (`ide_format_fn`, `ide_format_tool`, or
    /// grammar fallback) for differential inspection (`--diff-spec`).
    pub(crate) fn format_document_for_diff(&self, uri: &str) -> Result<Option<String>, String> {
        let wasm_limits = (self.wasm_fuel.is_some() || self.wasm_max_memory_bytes.is_some())
            .then_some(WasmToolLimits {
                fuel: self.wasm_fuel,
                max_memory_bytes: self.wasm_max_memory_bytes,
            });
        format_generic_document(
            &self.engine,
            uri,
            self.ide_format_fn.as_deref(),
            self.ide_format_tool.as_ref(),
            self.sandbox,
            wasm_limits,
            false,
        )
    }

    /// Rebuilds the [`GenericDslEngine`] with fresh machine state when this spec uses a stateful
    /// `IdeCore` machine handler, reusing the already-elaborated `core` and `verify` provider.
    pub(crate) fn reset_stateful_engine(&mut self) -> Result<(), CliError> {
        if !self.has_stateful_ide_core {
            return Ok(());
        }
        let semantic = build_ide_semantic_provider(
            Arc::clone(&self.core),
            self.ide_spec.clone(),
            self.spec_name.clone(),
            self.sandbox,
            self.wasm_fuel,
            self.wasm_max_memory_bytes,
        )?;
        let verify_dyn: Arc<dyn IdeVerifyOverlayProvider> =
            Arc::clone(&self.verify) as Arc<dyn IdeVerifyOverlayProvider>;
        self.engine = GenericDslEngine::with_providers(
            self.selected_grammar.clone(),
            Some(semantic),
            Some(verify_dyn),
        );
        Ok(())
    }
}

/// Evaluates `kayo inspect` in-process and returns `(clean, structured_json_value)` for
/// `kayo mcp` (`T2.4`) and programmatic callers.
///
/// # Errors
/// Returns [`CliError`] on invalid arguments, I/O errors, spec loading errors, or JSON failure.
pub fn inspect_report_json(args: &InspectArgs) -> Result<(bool, JsonValue), CliError> {
    inspect_report_json_with_loaded(args, None)
}

/// Evaluates `kayo inspect` reusing an already-loaded [`LoadedSpecEngine`] when provided
/// (eliminating TOCTOU double-read and cold re-elaboration in warm `kayo mcp` sessions).
pub(crate) fn inspect_report_json_with_loaded(
    args: &InspectArgs,
    loaded: Option<&mut LoadedSpecEngine>,
) -> Result<(bool, JsonValue), CliError> {
    let (clean, outcome) = execute_inspect_with_loaded(args, loaded)?;
    let value = match outcome {
        InspectOutcome::Capabilities(caps) => serde_json::to_value(caps),
        InspectOutcome::DiffSpec(diff) => serde_json::to_value(diff),
        InspectOutcome::Report(report) => serde_json::to_value(report),
    }
    .map_err(|e| CliError::InvalidArgument(format!("inspect JSON: {e}")))?;
    Ok((clean, value))
}

/// Runs 1-shot `kayo inspect` and returns `(clean, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid arguments, I/O errors, or JSON serialization failure.
pub fn run_inspect(args: &InspectArgs, json_output: bool) -> Result<(bool, String), CliError> {
    if let Some(sub) = &args.subcommand {
        return match sub {
            InspectSubcommand::Explain(explain_args) => {
                crate::explain_cmd::run(explain_args, json_output)
            }
            InspectSubcommand::Trace(trace_args) => crate::trace_cmd::run(trace_args, json_output),
            InspectSubcommand::Tools(tools_args) => crate::tools_cmd::run(tools_args, json_output),
        };
    }
    let (clean, outcome) = execute_inspect_with_loaded(args, None)?;
    match outcome {
        InspectOutcome::Capabilities(caps) => {
            render_capabilities(&caps, json_output).map(|s| (clean, s))
        }
        InspectOutcome::DiffSpec(diff) => {
            inspect_diff::render_diff_spec_report(&diff, json_output).map(|s| (clean, s))
        }
        InspectOutcome::Report(report) => render_inspect_report(&report, clean, json_output),
    }
}

fn execute_inspect_with_loaded(
    args: &InspectArgs,
    loaded: Option<&mut LoadedSpecEngine>,
) -> Result<(bool, InspectOutcome), CliError> {
    validate_ide_sandbox(args.sandbox)?;
    kayo_dsl::lang::prove::register_ide_law_prover();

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

    if let Some(old_spec) = args.diff_spec.as_deref() {
        let new_spec = args.spec.as_deref().ok_or_else(|| {
            CliError::InvalidArgument("`--diff-spec` requires `--spec <NEW_SPEC>`".to_owned())
        })?;
        let corpus = args.corpus.as_deref().ok_or_else(|| {
            CliError::InvalidArgument("`--diff-spec` requires `--corpus <DIR_OR_FILE>`".to_owned())
        })?;
        let report = inspect_diff::run_diff_spec_with_options(
            old_spec,
            new_spec,
            corpus,
            DiffSpecOptions {
                grammar: args.grammar.as_deref(),
                handler: args.handler.as_deref(),
                sandbox: args.sandbox,
                wasm_fuel: args.wasm_fuel,
                wasm_max_memory_bytes: args.wasm_max_memory_bytes,
                new_loaded: loaded,
                workspace_root: args.workspace_root.as_deref(),
            },
        )?;
        return Ok((true, InspectOutcome::DiffSpec(Box::new(report))));
    }

    if args.corpus.is_some() {
        return Err(CliError::InvalidArgument(
            "`--corpus` requires `--diff-spec <OLD_SPEC>`".to_owned(),
        ));
    }

    let only_capabilities = args.capabilities
        && !args.symbols
        && !args.diagnostics
        && args.at.is_none()
        && args.symbol.is_none()
        && args.query.is_none()
        && args.try_law.is_none()
        && args.blast_radius.is_none()
        && !args.prove;

    if only_capabilities {
        let caps = compute_capabilities_with_loaded(args, loaded.as_deref())?;
        return Ok((true, InspectOutcome::Capabilities(caps)));
    }

    if let Some(spec_path) = args.spec.as_deref() {
        return execute_spec_inspect(args, spec_path, loaded);
    }

    let file = args.file.as_deref().ok_or_else(|| {
        CliError::InvalidArgument(
            "missing target file (provide `<FILE>`, or use `--capabilities` / `--diff-spec`)"
                .to_owned(),
        )
    })?;
    execute_kayo_inspect(args, file)
}

fn compute_capabilities_with_loaded(
    args: &InspectArgs,
    loaded: Option<&LoadedSpecEngine>,
) -> Result<IdeCapabilities, CliError> {
    if let Some(spec_path) = args.spec.as_deref() {
        if let Some(cached) = loaded {
            return Ok(cached.engine.capabilities());
        }
        let fresh = load_spec_engine_for_args(spec_path, args)?;
        return Ok(fresh.engine.capabilities());
    }
    if let Some(file) = args.file.as_deref() {
        let src = read_bounded_utf8(file)?;
        let uri = local_file_uri(file);
        let mut engine = match args.workspace_root.as_ref() {
            Some(root) => WorkspaceEngine::new().with_confined_root(root.clone()),
            None => WorkspaceEngine::new(),
        };
        let snap = engine.update_document(&uri, src);
        if let Some(escape) = snap
            .diagnostics
            .iter()
            .find(|d| d.code.as_deref() == Some(WORKSPACE_ROOT_ESCAPE_CODE))
        {
            return Err(CliError::InvalidArgument(escape.message.clone()));
        }
        let spec_name = file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("kayo")
            .to_owned();
        let (world1_digest, law_count, machine_count) = snap.core.as_ref().map_or_else(
            || (String::new(), 0, 0),
            |core| {
                (
                    core.compute_world1_digest(),
                    core.laws.len(),
                    core.machines.len(),
                )
            },
        );
        return Ok(IdeCapabilities {
            spec_name,
            world1_digest,
            has_grammar: true,
            grammar_name: Some("KayoLang".to_owned()),
            extensions: vec!["kayo".to_owned()],
            has_diag: true,
            has_symbols: true,
            has_refs: true,
            has_hover: true,
            law_count,
            machine_count,
        });
    }
    Ok(IdeCapabilities {
        spec_name: "kayo".to_owned(),
        world1_digest: String::new(),
        has_grammar: true,
        grammar_name: Some("KayoLang".to_owned()),
        extensions: vec!["kayo".to_owned()],
        has_diag: true,
        has_symbols: true,
        has_refs: true,
        has_hover: true,
        law_count: 0,
        machine_count: 0,
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "orchestrates spec-backed diagnostics, symbols, hover, query, prove, and try-law in one pass"
)]
fn execute_spec_inspect(
    args: &InspectArgs,
    spec_path: &Path,
    cached_loaded: Option<&mut LoadedSpecEngine>,
) -> Result<(bool, InspectOutcome), CliError> {
    if let Some(decl) = args.blast_radius.as_deref() {
        return Err(CliError::InvalidArgument(format!(
            "`--blast-radius {decl}` is only supported for native `.kayo` files without `--spec`"
        )));
    }

    let has_doc_queries = args.symbols
        || args.diagnostics
        || args.at.is_some()
        || args.symbol.is_some()
        || args.blast_radius.is_some();
    let has_spec_queries = args.query.is_some() || args.try_law.is_some() || args.prove;

    if args.file.is_none() && (has_doc_queries || !has_spec_queries) {
        return Err(CliError::InvalidArgument(
            "missing target file (provide `<FILE>`, or use `--capabilities` / `--diff-spec`)"
                .to_owned(),
        ));
    }

    let parsed_at = args.at.as_deref().map(parse_line_col).transpose()?;

    let mut owned_loaded;
    let loaded = if let Some(cached) = cached_loaded {
        cached
    } else {
        owned_loaded = load_spec_engine_for_args(spec_path, args)?;
        &mut owned_loaded
    };
    let show_all = !args.symbols
        && !args.diagnostics
        && args.at.is_none()
        && args.symbol.is_none()
        && args.query.is_none()
        && args.try_law.is_none()
        && args.blast_radius.is_none()
        && !args.prove;

    let laws = if args.prove {
        Some(loaded.verify.try_warm_prove_laws(args.rlimit)?)
    } else {
        None
    };

    let (file_label, diags, syms, hover, definition, symbol_lookup, query_result, try_law) =
        if let Some(file) = args.file.as_deref() {
            let src = read_bounded_utf8(file)?;
            let uri = local_file_uri(file);
            let diags = loaded.engine.update_document(&uri, src.clone());
            let doc_outcome = (|| -> Result<_, CliError> {
                let syms = loaded.engine.document_symbols(&uri);
                let (hover, definition) = if let Some((line, col)) = parsed_at {
                    (
                        loaded.engine.hover(&uri, line, col),
                        loaded.engine.goto_definition(&uri, line, col),
                    )
                } else {
                    (None, None)
                };
                let symbol_lookup = args
                    .symbol
                    .as_deref()
                    .map(|name| lookup_symbol_generic(&loaded.engine, &uri, name));
                let query_result = match args.query.as_deref() {
                    Some(expr) => Some(eval_query_expr(
                        &loaded.core,
                        &loaded.engine,
                        expr,
                        Some((uri.as_str(), src.as_str())),
                    )?),
                    None => None,
                };
                let try_law = match args.try_law.as_deref() {
                    Some(expr) => Some(
                        loaded
                            .engine
                            .try_law(&TryLawRequest {
                                law_expr: expr.to_owned(),
                                rlimit: args.rlimit,
                            })
                            .map_err(|e| CliError::InvalidArgument(e.to_string()))?,
                    ),
                    None => None,
                };
                Ok((
                    syms,
                    hover,
                    definition,
                    symbol_lookup,
                    query_result,
                    try_law,
                ))
            })();
            loaded.engine.close_document(&uri);
            let (syms, hover, definition, symbol_lookup, query_result, try_law) = doc_outcome?;
            (
                file.display().to_string(),
                Some(diags),
                Some(syms),
                hover,
                definition,
                symbol_lookup,
                query_result,
                try_law,
            )
        } else {
            let query_result = match args.query.as_deref() {
                Some(expr) => Some(eval_query_expr(&loaded.core, &loaded.engine, expr, None)?),
                None => None,
            };
            let try_law = match args.try_law.as_deref() {
                Some(expr) => Some(
                    loaded
                        .engine
                        .try_law(&TryLawRequest {
                            law_expr: expr.to_owned(),
                            rlimit: args.rlimit,
                        })
                        .map_err(|e| CliError::InvalidArgument(e.to_string()))?,
                ),
                None => None,
            };
            (
                spec_path.display().to_string(),
                None,
                None,
                None,
                None,
                None,
                query_result,
                try_law,
            )
        };

    let no_diag_errors = diags
        .as_ref()
        .is_none_or(|ds| !ds.iter().any(|d| d.severity == IdeSeverity::Error));
    let try_law_clean = try_law
        .as_ref()
        .is_none_or(|verdict| verdict.status == "proved");
    let laws_clean = laws.as_ref().is_none_or(|entries| {
        entries
            .iter()
            .all(|e| matches!(e.status, LawProofStatus::Proved | LawProofStatus::Unknown))
    });
    let clean = no_diag_errors && try_law_clean && laws_clean;

    let report = InspectReport {
        schema: "kayo-inspect/1",
        file: file_label,
        capabilities: args.capabilities.then(|| loaded.engine.capabilities()),
        diagnostics: (args.diagnostics || show_all).then_some(diags).flatten(),
        symbols: (args.symbols || show_all).then_some(syms).flatten(),
        hover,
        definition,
        symbol_lookup,
        query_result,
        try_law,
        blast_radius: None,
        laws,
    };
    Ok((clean, InspectOutcome::Report(Box::new(report))))
}

#[expect(
    clippy::too_many_lines,
    reason = "orchestrates standalone .kayo diagnostics, symbols, hover, blast-radius, prove, query, and try-law"
)]
fn execute_kayo_inspect(args: &InspectArgs, file: &Path) -> Result<(bool, InspectOutcome), CliError> {
    let parsed_at = args.at.as_deref().map(parse_line_col).transpose()?;
    let src = read_bounded_utf8(file)?;
    let uri = local_file_uri(file);
    let show_all = !args.symbols
        && !args.diagnostics
        && args.at.is_none()
        && args.symbol.is_none()
        && args.query.is_none()
        && args.try_law.is_none()
        && args.blast_radius.is_none()
        && !args.prove;

    let mut engine = match args.workspace_root.as_ref() {
        Some(root) => WorkspaceEngine::new().with_confined_root(root.clone()),
        None => WorkspaceEngine::new(),
    };
    let (diags, syms, core_opt) = {
        let snap = engine.update_document(&uri, src.clone());
        if let Some(escape) = snap
            .diagnostics
            .iter()
            .find(|d| d.code.as_deref() == Some(WORKSPACE_ROOT_ESCAPE_CODE))
        {
            return Err(CliError::InvalidArgument(escape.message.clone()));
        }
        (
            snap.diagnostics.clone(),
            snap.symbols.clone(),
            snap.core.clone(),
        )
    };
    let no_diag_errors = !diags.iter().any(|d| d.severity == IdeSeverity::Error);

    let (hover, definition) = if let Some((line, col)) = parsed_at {
        (
            engine.hover(&uri, line, col, args.prove, None),
            engine.goto_definition(&uri, line, col),
        )
    } else {
        (None, None)
    };

    let symbol_lookup = args
        .symbol
        .as_deref()
        .map(|name| lookup_symbol_workspace(&engine, &uri, name, args.prove));

    let blast_radius = match args.blast_radius.as_deref() {
        Some(decl) => Some(engine.blast_radius_of(&uri, decl).ok_or_else(|| {
            CliError::InvalidArgument(format!(
                "declaration `{decl}` not found for `--blast-radius` in `{}`",
                file.display()
            ))
        })?),
        None => None,
    };

    let artifact_cache = open_default_artifact_cache();
    let laws = if args.prove {
        if let Some(core) = core_opt.as_ref() {
            let mut verify = CachedVerifyOverlayProvider::new(Arc::new(core.clone()))
                .with_spec_source(src.clone())
                .with_entry_path(file.to_path_buf())
                .with_confined_root(args.workspace_root.clone());
            if let Some(cache) = artifact_cache.as_ref() {
                verify = verify.with_cache(Arc::clone(cache));
            }
            Some(verify.try_warm_prove_laws(args.rlimit)?)
        } else {
            Some(Vec::new())
        }
    } else {
        None
    };

    let (query_result, try_law) = eval_kayo_query_and_try_law(
        args,
        file,
        &uri,
        &src,
        core_opt.as_ref(),
        artifact_cache.as_ref(),
    )?;

    let capabilities = args
        .capabilities
        .then(|| kayo_file_capabilities(file, core_opt.as_ref()));

    let try_law_clean = try_law
        .as_ref()
        .is_none_or(|verdict| verdict.status == "proved");
    let laws_clean = laws.as_ref().is_none_or(|entries| {
        entries
            .iter()
            .all(|e| matches!(e.status, LawProofStatus::Proved | LawProofStatus::Unknown))
    });
    let clean = no_diag_errors && try_law_clean && laws_clean;

    let report = InspectReport {
        schema: "kayo-inspect/1",
        file: file.display().to_string(),
        capabilities,
        diagnostics: (args.diagnostics || show_all).then_some(diags),
        symbols: (args.symbols || show_all).then_some(syms),
        hover,
        definition,
        symbol_lookup,
        query_result,
        try_law,
        blast_radius,
        laws,
    };
    Ok((clean, InspectOutcome::Report(Box::new(report))))
}

fn eval_kayo_query_and_try_law(
    args: &InspectArgs,
    file: &Path,
    uri: &str,
    src: &str,
    core_opt: Option<&CoreProgram>,
    artifact_cache: Option<&Arc<dyn ArtifactCache>>,
) -> Result<(Option<JsonValue>, Option<TryLawVerdict>), CliError> {
    let query_result = match args.query.as_deref() {
        Some(expr) => {
            let core = core_opt.ok_or_else(|| {
                CliError::InvalidArgument(format!(
                    "cannot evaluate `--query` because `{}` failed to elaborate",
                    file.display()
                ))
            })?;
            let core_arc = Arc::new(core.clone());
            let spec_name = file
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("kayo")
                .to_owned();
            let provider = build_ide_semantic_provider(
                Arc::clone(&core_arc),
                None,
                spec_name,
                args.sandbox,
                args.wasm_fuel,
                args.wasm_max_memory_bytes,
            )?;
            Some(eval_query_on_provider(
                &core_arc,
                provider.as_ref(),
                expr,
                Some((uri, src)),
            )?)
        }
        None => None,
    };

    let try_law = match args.try_law.as_deref() {
        Some(expr) => {
            let core = core_opt.ok_or_else(|| {
                CliError::InvalidArgument(format!(
                    "cannot run `--try-law` because `{}` failed to elaborate",
                    file.display()
                ))
            })?;
            let mut verify = CachedVerifyOverlayProvider::new(Arc::new(core.clone()))
                .with_spec_source(src.to_owned())
                .with_entry_path(file.to_path_buf())
                .with_confined_root(args.workspace_root.clone());
            if let Some(cache) = artifact_cache {
                verify = verify.with_cache(Arc::clone(cache));
            }
            Some(
                verify
                    .try_law(
                        &TryLawRequest {
                            law_expr: expr.to_owned(),
                            rlimit: args.rlimit,
                        },
                        &CancelToken::new(),
                    )
                    .map_err(|e| CliError::InvalidArgument(e.to_string()))?,
            )
        }
        None => None,
    };

    Ok((query_result, try_law))
}

fn kayo_file_capabilities(file: &Path, core_opt: Option<&CoreProgram>) -> IdeCapabilities {
    let spec_name = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("kayo")
        .to_owned();
    let (world1_digest, law_count, machine_count) = core_opt.map_or_else(
        || (String::new(), 0, 0),
        |c| (c.compute_world1_digest(), c.laws.len(), c.machines.len()),
    );
    IdeCapabilities {
        spec_name,
        world1_digest,
        has_grammar: true,
        grammar_name: Some("KayoLang".to_owned()),
        extensions: vec!["kayo".to_owned()],
        has_diag: true,
        has_symbols: true,
        has_refs: true,
        has_hover: true,
        law_count,
        machine_count,
    }
}

fn load_spec_engine_for_args(
    spec_path: &Path,
    args: &InspectArgs,
) -> Result<LoadedSpecEngine, CliError> {
    load_spec_engine_with_options_confined(
        spec_path,
        args.grammar.as_deref(),
        args.handler.as_deref(),
        args.sandbox,
        args.wasm_fuel,
        args.wasm_max_memory_bytes,
        args.workspace_root.as_deref(),
    )
}

#[cfg(test)]
pub(crate) fn load_spec_engine_with_sandbox(
    spec_path: &Path,
    grammar_name: Option<&str>,
    sandbox: IdeSandbox,
    wasm_fuel: Option<u64>,
    wasm_max_memory_bytes: Option<usize>,
) -> Result<LoadedSpecEngine, CliError> {
    load_spec_engine_with_options_confined(
        spec_path,
        grammar_name,
        None,
        sandbox,
        wasm_fuel,
        wasm_max_memory_bytes,
        None,
    )
}

pub(crate) fn check_path_confined(path: &Path, confined_root: Option<&Path>) -> Result<(), CliError> {
    let Some(root) = confined_root else {
        return Ok(());
    };
    let canon_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let canon_path = fs::canonicalize(path).map_err(|e| {
        CliError::InvalidArgument(format!("spec `{}`: {e}", path.display()))
    })?;
    if !canon_path.starts_with(&canon_root) {
        return Err(CliError::InvalidArgument(format!(
            "path `{}` escapes configured `--workspace-root`",
            path.display()
        )));
    }
    Ok(())
}

#[expect(
    clippy::large_stack_frames,
    clippy::too_many_lines,
    reason = "loads and elaborates a user specification project once with atomic composite fingerprint and CAS"
)]
pub(crate) fn load_spec_engine_with_options_confined(
    spec_path: &Path,
    grammar_name: Option<&str>,
    handler_name: Option<&str>,
    sandbox: IdeSandbox,
    wasm_fuel: Option<u64>,
    wasm_max_memory_bytes: Option<usize>,
    confined_root: Option<&Path>,
) -> Result<LoadedSpecEngine, CliError> {
    validate_ide_sandbox(sandbox)?;
    let canon_confined = confined_root
        .map(|r| fs::canonicalize(r).unwrap_or_else(|_| r.to_path_buf()));
    let confined = canon_confined.as_deref();
    let is_manifest = spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"));

    let (
        core,
        mut ide_spec,
        ide_format_fn,
        ide_format_tool,
        spec_name,
        entry_path,
        spec_source,
        sources_digest,
        module_files,
        manifest_path_opt,
        manifest_bytes_opt,
        dep_manifests,
        absent_manifests,
    ) = if is_manifest {
        let manifest_path = if spec_path.is_dir() {
            spec_path.join("kayo.toml")
        } else {
            spec_path.to_path_buf()
        };
        check_path_confined(&manifest_path, confined)?;
        let manifest_bytes = read_bounded_bytes(&manifest_path).map_err(|e| {
            CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
        })?;
        let manifest_str = String::from_utf8(manifest_bytes.clone()).map_err(|e| {
            CliError::InvalidArgument(format!(
                "spec `{}`: kayo.toml is not valid UTF-8: {e}",
                spec_path.display()
            ))
        })?;
        let root_dir = manifest_path
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let manifest = KayoManifest::parse(&manifest_str, root_dir).map_err(|e| {
            CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
        })?;
        let name = if manifest.name.is_empty() {
            spec_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("spec")
                .to_owned()
        } else {
            manifest.name.clone()
        };

        match try_discover_ide_tool_confined(
            &manifest,
            grammar_name,
            handler_name,
            confined,
            spec_path,
        )? {
            IdeToolDiscovery::IdeCore(discovered) => (
                discovered.core,
                Some(discovered.ide_spec),
                discovered.ide_format_fn,
                discovered.ide_format_tool,
                name,
                discovered.entry_path,
                discovered.entry_src,
                discovered.sources_digest,
                discovered.module_files,
                Some(manifest_path),
                Some(manifest_bytes),
                discovered.dep_manifests,
                discovered.absent_manifests,
            ),
            IdeToolDiscovery::FormatOnly(fmt_tool) => {
                let DiscoveredFormatTool {
                    tool,
                    module_files: fmt_files,
                    dep_manifests: fmt_deps,
                    absent_manifests: fmt_absent,
                } = *fmt_tool;
                if let Some(explicit) = handler_name {
                    return Err(CliError::InvalidArgument(format!(
                        "spec `{}`: `--handler {explicit}` requires `[tools]` exporting a matching `IdeCore` handler",
                        spec_path.display()
                    )));
                }
                if manifest.ide.is_some() {
                    eprintln!(
                        "warning: `[ide]` in `{}` is deprecated; migrate to `[tools]` with `pub machine <Name> : IdeCore`",
                        manifest_path.display()
                    );
                }
                let entry_path = manifest.ide_entry_path();
                check_path_confined(&entry_path, confined)?;
                let mut deps = collect_dep_manifest_bytes_confined(&manifest, confined, false)?;
                deps.extend(fmt_deps);
                let (_, sources) =
                    ModuleSources::load_confined(&entry_path, confined).map_err(|e| {
                        CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
                    })?;
                let pinned = sources.pinned(&BTreeMap::new());
                let entry_src = pinned.get(&entry_path).cloned();
                let (_, core) =
                    load_and_elaborate_with_overrides_confined(&entry_path, &pinned, confined)
                        .map_err(|e| {
                            CliError::InvalidArgument(format!(
                                "spec `{}`: {e}",
                                spec_path.display()
                            ))
                        })?;
                let ide = if let Some(legacy_ide) = manifest.ide.clone() {
                    Some(legacy_ide)
                } else if !manifest.grammars.is_empty() {
                    let (grammar, extensions) = resolve_tool_grammar_and_extensions(
                        &manifest,
                        &core,
                        grammar_name,
                        spec_path,
                    )?;
                    Some(IdeManifestSpec {
                        grammar,
                        extensions,
                        ..IdeManifestSpec::default()
                    })
                } else {
                    None
                };
                let mut mod_files = collect_pinned_module_files(&pinned);
                let base_digest = sources.digest(&BTreeMap::new()).to_string();
                let mut h = blake3::Hasher::new();
                h.update(b"kayo-ide:world1-with-fmt-tool:v2\0");
                hash_framed(&mut h, base_digest.as_bytes());
                let mut portable_fmt_entries: Vec<(String, [u8; 32])> = fmt_files
                    .iter()
                    .map(|(p, hash)| (portable_rel_path(&manifest.root_dir, p), *hash))
                    .collect();
                portable_fmt_entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
                for (rel_path, hash) in &portable_fmt_entries {
                    hash_framed(&mut h, rel_path.as_bytes());
                    hash_framed(&mut h, hash);
                }
                mod_files.extend(fmt_files);
                let digest_str = h.finalize().to_hex().to_string();
                (
                    Arc::new(core),
                    ide,
                    None,
                    Some(tool),
                    name,
                    entry_path,
                    entry_src,
                    digest_str,
                    mod_files,
                    Some(manifest_path),
                    Some(manifest_bytes),
                    deps,
                    fmt_absent,
                )
            }
            IdeToolDiscovery::None(tool_absent) => {
                if let Some(explicit) = handler_name {
                    return Err(CliError::InvalidArgument(format!(
                        "spec `{}`: `--handler {explicit}` requires `[tools]` exporting a matching `IdeCore` handler",
                        spec_path.display()
                    )));
                }
                if manifest.ide.is_some() {
                    eprintln!(
                        "warning: `[ide]` in `{}` is deprecated; migrate to `[tools]` with `pub machine <Name> : IdeCore`",
                        manifest_path.display()
                    );
                }
                let entry_path = manifest.ide_entry_path();
                check_path_confined(&entry_path, confined)?;
                let deps = collect_dep_manifest_bytes_confined(&manifest, confined, false)?;
                let (_, sources) =
                    ModuleSources::load_confined(&entry_path, confined).map_err(|e| {
                        CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
                    })?;
                let pinned = sources.pinned(&BTreeMap::new());
                let entry_src = pinned.get(&entry_path).cloned();
                let (_, core) =
                    load_and_elaborate_with_overrides_confined(&entry_path, &pinned, confined)
                        .map_err(|e| {
                            CliError::InvalidArgument(format!(
                                "spec `{}`: {e}",
                                spec_path.display()
                            ))
                        })?;
                let ide = if let Some(legacy_ide) = manifest.ide.clone() {
                    Some(legacy_ide)
                } else if !manifest.grammars.is_empty() {
                    let (grammar, extensions) = resolve_tool_grammar_and_extensions(
                        &manifest,
                        &core,
                        grammar_name,
                        spec_path,
                    )?;
                    Some(IdeManifestSpec {
                        grammar,
                        extensions,
                        ..IdeManifestSpec::default()
                    })
                } else {
                    None
                };
                let digest_str = sources.digest(&BTreeMap::new()).to_string();
                let mod_files = collect_pinned_module_files(&pinned);
                (
                    Arc::new(core),
                    ide,
                    None,
                    None,
                    name,
                    entry_path,
                    entry_src,
                    digest_str,
                    mod_files,
                    Some(manifest_path),
                    Some(manifest_bytes),
                    deps,
                    tool_absent,
                )
            }
        }
    } else {
        if let Some(explicit) = handler_name {
            return Err(CliError::InvalidArgument(format!(
                "spec `{}`: `--handler {explicit}` requires a `kayo.toml` manifest with `[tools]`",
                spec_path.display()
            )));
        }
        check_path_confined(spec_path, confined)?;
        let (_, sources) = ModuleSources::load_confined(spec_path, confined).map_err(|e| {
            CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
        })?;
        let pinned = sources.pinned(&BTreeMap::new());
        let src = pinned.get(spec_path).cloned();
        let (_, core) =
            load_and_elaborate_with_overrides_confined(spec_path, &pinned, confined).map_err(
                |e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())),
            )?;
        let name = spec_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("spec")
            .to_owned();
        let digest_str = sources.digest(&BTreeMap::new()).to_string();
        let mod_files = collect_pinned_module_files(&pinned);
        (
            Arc::new(core),
            None,
            None,
            None,
            name,
            spec_path.to_path_buf(),
            src,
            digest_str,
            mod_files,
            None,
            None,
            BTreeMap::new(),
            BTreeSet::new(),
        )
    };

    let selected_grammar = select_spec_grammar(&core, ide_spec.as_ref(), grammar_name, spec_path)?;
    validate_ide_hooks(&core, ide_spec.as_ref(), spec_path)?;
    if let Some(g) = &selected_grammar {
        let effective = ide_spec.get_or_insert_with(IdeManifestSpec::default);
        if grammar_name.is_some() || effective.grammar.is_none() {
            effective.grammar = Some(g.name.clone());
        }
    }
    let extensions = ide_spec
        .as_ref()
        .map(|i| i.extensions.clone())
        .unwrap_or_default();

    let fingerprint = build_spec_fingerprint(
        &core,
        &sources_digest,
        module_files,
        manifest_path_opt,
        manifest_bytes_opt.as_deref(),
        &dep_manifests,
        absent_manifests,
        selected_grammar.as_ref().map(|g| g.name.as_str()),
    );

    let has_stateful_ide_core = ide_spec
        .as_ref()
        .is_some_and(|spec| ide_spec_uses_stateful_machine_rule(&core, spec));
    let semantic = build_ide_semantic_provider(
        Arc::clone(&core),
        ide_spec.clone(),
        spec_name.clone(),
        sandbox,
        wasm_fuel,
        wasm_max_memory_bytes,
    )?;
    let mut verify_provider = CachedVerifyOverlayProvider::new(Arc::clone(&core))
        .with_entry_path(entry_path)
        .with_confined_root(confined.map(Path::to_path_buf));
    if let Some(src) = spec_source {
        verify_provider = verify_provider.with_spec_source(src);
    }
    if let Some(cache) = open_default_artifact_cache() {
        verify_provider = verify_provider.with_cache(cache);
    }
    let verify = Arc::new(verify_provider);
    let verify_dyn: Arc<dyn IdeVerifyOverlayProvider> =
        Arc::clone(&verify) as Arc<dyn IdeVerifyOverlayProvider>;

    let engine =
        GenericDslEngine::with_providers(selected_grammar.clone(), Some(semantic), Some(verify_dyn));
    Ok(LoadedSpecEngine {
        core,
        engine,
        verify,
        fingerprint,
        extensions,
        ide_format_fn,
        ide_format_tool,
        selected_grammar,
        ide_spec,
        spec_name,
        sandbox,
        wasm_fuel,
        wasm_max_memory_bytes,
        has_stateful_ide_core,
    })
}

struct DiscoveredFormatTool {
    tool: DiscoveredToolHandler,
    module_files: BTreeMap<PathBuf, [u8; 32]>,
    dep_manifests: BTreeMap<PathBuf, Vec<u8>>,
    absent_manifests: BTreeSet<PathBuf>,
}

enum IdeToolDiscovery {
    IdeCore(Box<DiscoveredIdeTool>),
    FormatOnly(Box<DiscoveredFormatTool>),
    None(BTreeSet<PathBuf>),
}

struct DiscoveredIdeTool {
    core: Arc<CoreProgram>,
    entry_path: PathBuf,
    entry_src: Option<String>,
    ide_spec: IdeManifestSpec,
    ide_format_fn: Option<String>,
    ide_format_tool: Option<DiscoveredToolHandler>,
    sources_digest: String,
    module_files: BTreeMap<PathBuf, [u8; 32]>,
    dep_manifests: BTreeMap<PathBuf, Vec<u8>>,
    absent_manifests: BTreeSet<PathBuf>,
}

struct LoadedToolEntry {
    tool_name: String,
    entry_path: PathBuf,
    core: Arc<CoreProgram>,
    handlers: Vec<ToolHandlerInfo>,
    sources: CollectedToolSources,
}

fn handler_implements_effect(handler: &ToolHandlerInfo, effect: &str) -> bool {
    handler.effects.iter().any(|e| e.effect == effect)
}

fn matches_handler_override(core: &CoreProgram, handler: &ToolHandlerInfo, explicit: &str) -> bool {
    let source_name = core.decl_modules.source_name(&handler.handler);
    handler.handler == explicit
        || source_name == explicit
        || format!("{}::{}", handler.tool, handler.handler) == explicit
        || format!("{}::{source_name}", handler.tool) == explicit
}

fn resolve_ide_tool_rule(
    handler: &ToolHandlerInfo,
    rule_name: &str,
    spec_path: &Path,
) -> Result<String, CliError> {
    let Some(rule) = handler.rules.iter().find(|r| r.name == rule_name) else {
        return Err(CliError::InvalidArgument(format!(
            "spec `{}`: IDE tool handler `{}::{}` is missing rule `{rule_name}`",
            spec_path.display(),
            handler.tool,
            handler.handler
        )));
    };
    if handler.stateless
        && let Some(synth_fn) = &rule.synthetic_fn
    {
        return Ok(synth_fn.clone());
    }
    Ok(format!("{}::{rule_name}", handler.handler))
}

fn resolve_tool_grammar_and_extensions(
    manifest: &KayoManifest,
    core: &CoreProgram,
    grammar_override: Option<&str>,
    spec_path: &Path,
) -> Result<(Option<String>, Vec<String>), CliError> {
    if !manifest.grammars.is_empty() {
        if let Some(override_name) = grammar_override {
            let exts = manifest
                .grammars
                .iter()
                .find(|g| g.name == override_name)
                .map_or_else(
                    || {
                        manifest
                            .grammars
                            .iter()
                            .flat_map(|g| g.extensions.iter().cloned())
                            .collect()
                    },
                    |g| g.extensions.clone(),
                );
            return Ok((Some(override_name.to_owned()), exts));
        }
        return match manifest.grammars.as_slice() {
            [only] => Ok((Some(only.name.clone()), only.extensions.clone())),
            many => {
                let avail: Vec<&str> = many.iter().map(|g| g.name.as_str()).collect();
                Err(CliError::InvalidArgument(format!(
                    "spec `{}` declares multiple `[[grammar]]` entries ({}); specify `--grammar <Name>`",
                    spec_path.display(),
                    avail.join(", ")
                )))
            }
        };
    }
    if let Some(legacy_ide) = &manifest.ide {
        return Ok((legacy_ide.grammar.clone(), legacy_ide.extensions.clone()));
    }
    if grammar_override.is_some() {
        return Ok((None, Vec::new()));
    }
    match core.grammars.as_slice() {
        [] => Ok((None, Vec::new())),
        [only] => Ok((Some(only.name.clone()), Vec::new())),
        _ => {
            let avail = available_grammar_names(core).join(", ");
            Err(CliError::InvalidArgument(format!(
                "spec `{}` defines multiple grammars ({avail}); specify `--grammar <Name>`",
                spec_path.display()
            )))
        }
    }
}

pub(crate) struct CollectedToolSources {
    pub(crate) pinned: BTreeMap<PathBuf, String>,
    pub(crate) module_files: BTreeMap<PathBuf, [u8; 32]>,
    pub(crate) dep_manifests: BTreeMap<PathBuf, Vec<u8>>,
    pub(crate) absent_manifests: BTreeSet<PathBuf>,
    pub(crate) sources_digest: String,
    pub(crate) entry_src: Option<String>,
}

struct EnclosingToolManifest {
    found: Option<(PathBuf, Vec<u8>, KayoManifest)>,
    absent_candidates: BTreeSet<PathBuf>,
}

fn find_enclosing_tool_manifest(
    entry_path: &Path,
    confined: Option<&Path>,
) -> Result<EnclosingToolManifest, CliError> {
    let canon_entry = fs::canonicalize(entry_path).unwrap_or_else(|_| entry_path.to_path_buf());
    let mut absent_candidates = BTreeSet::new();
    let mut found_dir = None;
    for dir in canon_entry
        .ancestors()
        .skip(1)
        .take_while(|dir| confined.is_none_or(|root| dir.starts_with(root)))
    {
        let candidate = dir.join("kayo.toml");
        if candidate.is_file() {
            found_dir = Some(dir);
            break;
        }
        absent_candidates.insert(candidate);
    }
    let Some(dir) = found_dir else {
        return Ok(EnclosingToolManifest {
            found: None,
            absent_candidates,
        });
    };
    let manifest_path = dir.join("kayo.toml");
    check_path_confined(&manifest_path, confined)?;
    let bytes = read_bounded_bytes(&manifest_path)?;
    let text = String::from_utf8(bytes.clone()).map_err(|e| {
        CliError::InvalidArgument(format!(
            "manifest `{}` is not valid UTF-8: {e}",
            manifest_path.display()
        ))
    })?;
    let manifest = KayoManifest::parse(&text, dir.to_path_buf()).map_err(|e| {
        CliError::InvalidArgument(format!("manifest `{}`: {e}", manifest_path.display()))
    })?;
    check_path_confined(&manifest.entry_path(), confined)?;
    Ok(EnclosingToolManifest {
        found: Some((manifest_path, bytes, manifest)),
        absent_candidates,
    })
}

fn resolve_tool_import_path(
    importer: &str,
    package: Option<&str>,
    module: &str,
    base_dir: &Path,
    ws: Option<&KayoWorkspace>,
) -> Option<(String, PathBuf)> {
    const EMBEDDED_VIRTUAL: &[&str] = &["kayo_ide", "kayo_dap", "kayo_fmt"];
    match package {
        Some("crate") => {
            let ws = ws?;
            let (importer_pkg, _) = QualKey::split_module_id(importer);
            let owner_key = if importer_pkg.is_empty() {
                ws.root.as_str()
            } else {
                importer_pkg
            };
            let pkg = ws.packages.get(owner_key)?;
            let target_id = if importer_pkg.is_empty() {
                module.to_owned()
            } else {
                format!("{importer_pkg}::{module}")
            };
            Some((
                target_id,
                pkg.manifest.module_dir().join(format!("{module}.kayo")),
            ))
        }
        Some(alias) => {
            if let Some(ws) = ws {
                let (importer_pkg, _) = QualKey::split_module_id(importer);
                let importer_pkg = if importer_pkg.is_empty() {
                    ws.root.as_str()
                } else {
                    importer_pkg
                };
                if let Some((id, dep)) = ws.dependency_of(importer_pkg, alias) {
                    let target_id = qualified_module_id(importer, Some(id), module);
                    return Some((
                        target_id,
                        dep.manifest.module_dir().join(format!("{module}.kayo")),
                    ));
                }
                if EMBEDDED_VIRTUAL.contains(&alias)
                    && let Some(dep) = ws.packages.get(alias)
                {
                    let target_id = qualified_module_id(importer, Some(alias), module);
                    return Some((
                        target_id,
                        dep.manifest.module_dir().join(format!("{module}.kayo")),
                    ));
                }
            }
            None
        }
        None if module == "crate" => {
            if let Some(ws) = ws {
                let (importer_pkg, _) = QualKey::split_module_id(importer);
                let owner_key = if importer_pkg.is_empty() {
                    ws.root.as_str()
                } else {
                    importer_pkg
                };
                if let Some(pkg) = ws.packages.get(owner_key) {
                    let entry_path = pkg.manifest.entry_path();
                    let stem = entry_path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("main")
                        .to_owned();
                    let target_id = if importer_pkg.is_empty() {
                        stem
                    } else {
                        format!("{importer_pkg}::{stem}")
                    };
                    return Some((target_id, entry_path));
                }
            }
            let target_id = qualified_module_id(importer, None, module);
            Some((target_id, base_dir.join(format!("{module}.kayo"))))
        }
        None => {
            let target_id = qualified_module_id(importer, None, module);
            Some((target_id, base_dir.join(format!("{module}.kayo"))))
        }
    }
}

pub(crate) fn collect_tool_sources_confined(
    entry_path: &Path,
    confined: Option<&Path>,
) -> Result<CollectedToolSources, CliError> {
    check_path_confined(entry_path, confined)?;
    let mut dep_manifests = BTreeMap::new();
    let enclosing_res = find_enclosing_tool_manifest(entry_path, confined)?;
    let absent_manifests = enclosing_res.absent_candidates;
    let ws = if let Some((mpath, mbytes, enclosing)) = enclosing_res.found {
        let deps = collect_dep_manifest_bytes_confined(&enclosing, confined, true)?;
        dep_manifests.extend(deps);
        dep_manifests.insert(mpath, mbytes);
        KayoWorkspace::load_confined_with_mode(enclosing, confined, LoadMode::Tool).ok()
    } else {
        None
    };

    let root_id = entry_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("main")
        .to_owned();
    let mut visited = BTreeSet::new();
    let mut pinned = BTreeMap::new();
    let mut module_files = BTreeMap::new();
    let mut ordered = Vec::new();
    let mut entry_src = None;

    let mut stack = vec![(root_id, entry_path.to_path_buf(), true)];
    while let Some((mod_id, file_path, is_entry)) = stack.pop() {
        if !file_path.exists() {
            continue;
        }
        check_path_confined(&file_path, confined)?;
        let canon = fs::canonicalize(&file_path).unwrap_or_else(|_| file_path.clone());
        if !visited.insert(canon.clone()) {
            continue;
        }
        let src = read_bounded_utf8(&file_path)?;
        let hash = *blake3::hash(src.as_bytes()).as_bytes();
        if is_entry {
            entry_src = Some(src.clone());
        }
        pinned.insert(file_path.clone(), src.clone());
        if canon != file_path {
            pinned.insert(canon, src.clone());
        }
        module_files.insert(file_path.clone(), hash);
        ordered.push((mod_id.clone(), hash));

        if let Ok(parsed) = parse_program(&src) {
            let base_dir = file_path.parent().unwrap_or_else(|| Path::new("."));
            let mut next_imports = Vec::new();
            for item in &parsed.items {
                let (pkg, target_mod) = match item {
                    TopItem::Import {
                        package, module, ..
                    } => (package.as_deref(), module.as_str()),
                    TopItem::UseLawGroup(u) => (u.package.as_deref(), u.module.as_str()),
                    _ => continue,
                };
                if let Some((next_id, next_path)) =
                    resolve_tool_import_path(&mod_id, pkg, target_mod, base_dir, ws.as_ref())
                {
                    next_imports.push((next_id, next_path, false));
                }
            }
            for item in next_imports.into_iter().rev() {
                stack.push(item);
            }
        }
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-lang:tool-module-sources:v2\0");
    for (mod_id, hash) in &ordered {
        hash_framed(&mut hasher, mod_id.as_bytes());
        hash_framed(&mut hasher, hash);
    }
    for bytes in dep_manifests.values() {
        hash_framed(&mut hasher, blake3::hash(bytes).as_bytes());
    }

    Ok(CollectedToolSources {
        pinned,
        module_files,
        dep_manifests,
        absent_manifests,
        sources_digest: hasher.finalize().to_hex().to_string(),
        entry_src,
    })
}

#[expect(
    clippy::large_stack_frames,
    clippy::too_many_lines,
    reason = "tool-first discovery scans [tools] entries, enforces uniqueness or --handler selection, and synthesizes IdeManifestSpec + IdeFormatProvider"
)]
fn try_discover_ide_tool_confined(
    manifest: &KayoManifest,
    grammar_override: Option<&str>,
    handler_override: Option<&str>,
    confined: Option<&Path>,
    spec_path: &Path,
) -> Result<IdeToolDiscovery, CliError> {
    if manifest.tools.is_empty() {
        return Ok(IdeToolDiscovery::None(BTreeSet::new()));
    }
    let root_dep_manifests = collect_dep_manifest_bytes_confined(manifest, confined, true)?;
    let mut all_absent_manifests = BTreeSet::new();
    let mut loaded_tools = Vec::with_capacity(manifest.tools.len());
    for (tool_name, tool_entry_path) in manifest.tool_entries() {
        check_path_confined(&tool_entry_path, confined)?;
        let sources = collect_tool_sources_confined(&tool_entry_path, confined)?;
        all_absent_manifests.extend(sources.absent_manifests.iter().cloned());
        let (program, core) = load_and_elaborate_with_mode_confined(
            &tool_entry_path,
            &sources.pinned,
            confined,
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
        loaded_tools.push(LoadedToolEntry {
            tool_name,
            entry_path: tool_entry_path,
            core,
            handlers,
            sources,
        });
    }

    let mut ide_core_matches: Vec<(usize, usize)> = Vec::new();
    for (t_idx, entry) in loaded_tools.iter().enumerate() {
        for (h_idx, handler) in entry.handlers.iter().enumerate() {
            if handler_implements_effect(handler, "IdeCore") {
                ide_core_matches.push((t_idx, h_idx));
            }
        }
    }

    if let Some(explicit) = handler_override {
        let all_candidates: Vec<String> = ide_core_matches
            .iter()
            .map(|&(ti, hi)| {
                let h = &loaded_tools[ti].handlers[hi];
                format!("{}::{}", h.tool, h.handler)
            })
            .collect();
        ide_core_matches.retain(|&(ti, hi)| {
            matches_handler_override(&loaded_tools[ti].core, &loaded_tools[ti].handlers[hi], explicit)
        });
        if ide_core_matches.is_empty() {
            let suffix = if all_candidates.is_empty() {
                " (no `IdeCore` tool handlers discovered)".to_owned()
            } else {
                format!(" (available: {})", all_candidates.join(", "))
            };
            return Err(CliError::InvalidArgument(format!(
                "spec `{}`: no `IdeCore` tool handler matching `{explicit}`{suffix}",
                spec_path.display()
            )));
        }
        if ide_core_matches.len() > 1 {
            let candidates: Vec<String> = ide_core_matches
                .iter()
                .map(|&(ti, hi)| {
                    let h = &loaded_tools[ti].handlers[hi];
                    format!("{}::{}", h.tool, h.handler)
                })
                .collect();
            return Err(CliError::InvalidArgument(format!(
                "spec `{}`: multiple `IdeCore` tool handlers match `{explicit}` ({}); specify `--handler <tool>::<Handler>`",
                spec_path.display(),
                candidates.join(", ")
            )));
        }
    } else if ide_core_matches.len() > 1 {
        let candidates: Vec<String> = ide_core_matches
            .iter()
            .map(|&(ti, hi)| {
                let h = &loaded_tools[ti].handlers[hi];
                format!("{}::{}", h.tool, h.handler)
            })
            .collect();
        return Err(CliError::InvalidArgument(format!(
            "spec `{}` exports multiple `IdeCore` tool handlers ({}); specify `--handler <Name>`",
            spec_path.display(),
            candidates.join(", ")
        )));
    }

    if let Some(&(t_idx, h_idx)) = ide_core_matches.first() {
        let entry = &loaded_tools[t_idx];
        let handler = &entry.handlers[h_idx];
        let diag = resolve_ide_tool_rule(handler, "diag", spec_path)?;
        let symbols = resolve_ide_tool_rule(handler, "symbols", spec_path)?;
        let refs = resolve_ide_tool_rule(handler, "refs", spec_path)?;
        let hover = if handler_implements_effect(handler, "IdeHoverProvider") {
            Some(resolve_ide_tool_rule(handler, "hover", spec_path)?)
        } else {
            let sibling_hovers: Vec<&ToolHandlerInfo> = entry
                .handlers
                .iter()
                .filter(|h| handler_implements_effect(h, "IdeHoverProvider"))
                .collect();
            match sibling_hovers.as_slice() {
                [only] => Some(resolve_ide_tool_rule(only, "hover", spec_path)?),
                _ => None,
            }
        };
        let ide_format_fn = if handler_implements_effect(handler, "IdeFormatProvider") {
            Some(resolve_ide_tool_rule(handler, "fmt", spec_path)?)
        } else {
            let sibling_fmts: Vec<&ToolHandlerInfo> = entry
                .handlers
                .iter()
                .filter(|h| handler_implements_effect(h, "IdeFormatProvider"))
                .collect();
            match sibling_fmts.as_slice() {
                [only] => Some(resolve_ide_tool_rule(only, "fmt", spec_path)?),
                _ => None,
            }
        };
        let mut module_files = entry.sources.module_files.clone();
        let mut dep_manifests = root_dep_manifests;
        dep_manifests.extend(entry.sources.dep_manifests.clone());
        let mut sources_digest = entry.sources.sources_digest.clone();
        let mut ide_format_tool = None;
        if ide_format_fn.is_none() {
            let mut ext_fmts: Vec<(usize, usize)> = Vec::new();
            for (ti, e) in loaded_tools.iter().enumerate() {
                if ti == t_idx {
                    continue;
                }
                for (hi, h) in e.handlers.iter().enumerate() {
                    if (handler_implements_effect(h, "IdeFormatProvider")
                        || handler_implements_effect(h, "Formatter"))
                        && h.rules.iter().any(|r| r.name == "fmt")
                    {
                        ext_fmts.push((ti, hi));
                    }
                }
            }
            if let [(ft_idx, fh_idx)] = ext_fmts.as_slice() {
                let fmt_entry = &loaded_tools[*ft_idx];
                let fmt_handler = &fmt_entry.handlers[*fh_idx];
                module_files.extend(fmt_entry.sources.module_files.clone());
                dep_manifests.extend(fmt_entry.sources.dep_manifests.clone());
                let mut h = blake3::Hasher::new();
                h.update(b"kayo-ide:core-plus-fmt-tool:v1\0");
                hash_framed(&mut h, sources_digest.as_bytes());
                hash_framed(&mut h, fmt_entry.sources.sources_digest.as_bytes());
                sources_digest = h.finalize().to_hex().to_string();
                ide_format_tool = Some(DiscoveredToolHandler {
                    info: fmt_handler.clone(),
                    core: Arc::clone(&fmt_entry.core),
                });
            }
        }
        let (grammar, extensions) = resolve_tool_grammar_and_extensions(
            manifest,
            &entry.core,
            grammar_override,
            spec_path,
        )?;
        let ide_spec = IdeManifestSpec {
            grammar,
            extensions,
            diag: Some(diag),
            symbols: Some(symbols),
            refs: Some(refs),
            hover,
        };
        let _ = &entry.tool_name;
        return Ok(IdeToolDiscovery::IdeCore(Box::new(DiscoveredIdeTool {
            core: Arc::clone(&entry.core),
            entry_path: entry.entry_path.clone(),
            entry_src: entry.sources.entry_src.clone(),
            ide_spec,
            ide_format_fn,
            ide_format_tool,
            sources_digest,
            module_files,
            dep_manifests,
            absent_manifests: all_absent_manifests,
        })));
    }

    let mut fmt_matches: Vec<(usize, usize)> = Vec::new();
    for (t_idx, entry) in loaded_tools.iter().enumerate() {
        for (h_idx, handler) in entry.handlers.iter().enumerate() {
            if (handler_implements_effect(handler, "IdeFormatProvider")
                || handler_implements_effect(handler, "Formatter"))
                && handler.rules.iter().any(|r| r.name == "fmt")
            {
                fmt_matches.push((t_idx, h_idx));
            }
        }
    }
    if let [(t_idx, h_idx)] = fmt_matches.as_slice() {
        let entry = &loaded_tools[*t_idx];
        let handler = &entry.handlers[*h_idx];
        let mut dep_manifests = root_dep_manifests;
        dep_manifests.extend(entry.sources.dep_manifests.clone());
        return Ok(IdeToolDiscovery::FormatOnly(Box::new(DiscoveredFormatTool {
            tool: DiscoveredToolHandler {
                info: handler.clone(),
                core: Arc::clone(&entry.core),
            },
            module_files: entry.sources.module_files.clone(),
            dep_manifests,
            absent_manifests: all_absent_manifests,
        })));
    }

    Ok(IdeToolDiscovery::None(all_absent_manifests))
}

fn collect_pinned_module_files(pinned: &BTreeMap<PathBuf, String>) -> BTreeMap<PathBuf, [u8; 32]> {
    let mut module_files = BTreeMap::new();
    for (path, text) in pinned {
        if path.is_file() {
            module_files.insert(path.clone(), *blake3::hash(text.as_bytes()).as_bytes());
        }
    }
    module_files
}

fn validate_ide_hooks(
    core: &CoreProgram,
    ide_spec: Option<&IdeManifestSpec>,
    spec_path: &Path,
) -> Result<(), CliError> {
    let Some(ide) = ide_spec else {
        return Ok(());
    };
    let configured = [
        ("diag", ide.diag.as_deref()),
        ("symbols", ide.symbols.as_deref()),
        ("refs", ide.refs.as_deref()),
        ("hover", ide.hover.as_deref()),
    ];
    for (role, hook_name) in configured {
        let Some(raw) = hook_name else {
            continue;
        };
        if !ide_hook_resolves_in_core(core, raw) {
            return Err(CliError::InvalidArgument(format!(
                "[ide] `{role}` hook `{raw}` not found in `{}` (must name a `query` or `fn` declared in the specification)",
                spec_path.display()
            )));
        }
    }
    Ok(())
}

fn ide_hook_resolves_in_core(core: &CoreProgram, raw_name: &str) -> bool {
    let name = raw_name.trim();
    if name.is_empty() {
        return false;
    }
    if decl_resolves_in_list(core, DeclNamespace::Query, name, &core.queries, |q| {
        q.name.as_str()
    }) || decl_resolves_in_list(core, DeclNamespace::Value, name, &core.fns, |f| {
        f.name.as_str()
    }) {
        return true;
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
    false
}

fn decl_resolves_in_list<T>(
    core: &CoreProgram,
    ns: DeclNamespace,
    raw: &str,
    items: &[T],
    item_name: impl Fn(&T) -> &str,
) -> bool {
    if items.iter().any(|it| item_name(it) == raw) {
        return true;
    }
    if let Some((mod_prefix, local)) = raw.rsplit_once("::") {
        let mangled = format!("{}__{local}", mod_prefix.replace("::", "__"));
        if items.iter().any(|it| item_name(it) == mangled) {
            return true;
        }
        let suffix = format!("::{mod_prefix}");
        return items.iter().any(|it| {
            let cname = item_name(it);
            core.decl_modules.source_name(cname) == local
                && core
                    .decl_modules
                    .get(ns, cname)
                    .is_some_and(|owner| owner == mod_prefix || owner.ends_with(&suffix))
        });
    }
    items
        .iter()
        .any(|it| core.decl_modules.source_name(item_name(it)) == raw)
}

pub(crate) fn collect_dep_manifest_bytes_confined(
    root: &KayoManifest,
    confined_root: Option<&Path>,
    include_dev_deps: bool,
) -> Result<BTreeMap<PathBuf, Vec<u8>>, CliError> {
    let mut out = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut stack = vec![(root.clone(), include_dev_deps)];
    while let Some((manifest, with_dev)) = stack.pop() {
        let mut dep_dirs: Vec<PathBuf> = manifest
            .dependencies
            .keys()
            .filter_map(|dep_name| manifest.dependency_dir(dep_name))
            .collect();
        if with_dev {
            dep_dirs.extend(
                manifest
                    .dev_dependencies
                    .keys()
                    .filter_map(|dep_name| manifest.dev_dependency_dir(dep_name)),
            );
        }
        for dep_dir in dep_dirs {
            let dep_manifest = dep_dir.join("kayo.toml");
            if confined_root.is_some() {
                check_path_confined(&dep_dir, confined_root)?;
                check_path_confined(&dep_manifest, confined_root)?;
            }
            let canon = fs::canonicalize(&dep_manifest).unwrap_or_else(|_| dep_manifest.clone());
            if !visited.insert(canon) {
                continue;
            }
            if let Ok(bytes) = read_bounded_bytes(&dep_manifest) {
                if let Ok(text) = String::from_utf8(bytes.clone())
                    && let Ok(child) = KayoManifest::parse(&text, dep_dir)
                {
                    if confined_root.is_some() {
                        check_path_confined(&child.entry_path(), confined_root)?;
                    }
                    stack.push((child, false));
                }
                out.insert(dep_manifest, bytes);
            }
        }
    }
    Ok(out)
}

fn hash_framed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

fn portable_rel_path(base_dir: &Path, target: &Path) -> String {
    use std::path::Component;
    let base = fs::canonicalize(base_dir).unwrap_or_else(|_| base_dir.to_path_buf());
    let targ = fs::canonicalize(target).unwrap_or_else(|_| target.to_path_buf());
    let base_comps: Vec<Component<'_>> = base.components().collect();
    let targ_comps: Vec<Component<'_>> = targ.components().collect();
    let mut common = 0usize;
    while common < base_comps.len()
        && common < targ_comps.len()
        && base_comps[common] == targ_comps[common]
    {
        common += 1;
    }
    let mut parts: Vec<String> = Vec::new();
    for comp in &base_comps[common..] {
        if matches!(comp, Component::Normal(_)) {
            parts.push("..".to_owned());
        }
    }
    for comp in &targ_comps[common..] {
        if let Component::Normal(s) = comp {
            parts.push(s.to_string_lossy().into_owned());
        }
    }
    if parts.is_empty() {
        ".".to_owned()
    } else {
        parts.join("/")
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructs composite SpecFingerprint from manifest, module, dependency, and absent-manifest sets"
)]
fn build_spec_fingerprint(
    core: &CoreProgram,
    sources_digest: &str,
    module_files: BTreeMap<PathBuf, [u8; 32]>,
    manifest_path: Option<PathBuf>,
    manifest_bytes: Option<&[u8]>,
    dep_manifests: &BTreeMap<PathBuf, Vec<u8>>,
    absent_manifests: BTreeSet<PathBuf>,
    selected_grammar: Option<&str>,
) -> SpecFingerprint {
    let manifest_hash = manifest_bytes.map(|b| *blake3::hash(b).as_bytes());
    let mut dep_manifest_hashes = BTreeMap::new();
    for (path, bytes) in dep_manifests {
        dep_manifest_hashes.insert(path.clone(), *blake3::hash(bytes).as_bytes());
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-ide:spec-digest:v1\0");
    hash_framed(&mut hasher, sources_digest.as_bytes());
    match manifest_bytes {
        Some(bytes) => {
            hasher.update(&[1]);
            hash_framed(&mut hasher, bytes);
        }
        None => {
            hasher.update(&[0]);
        }
    }
    hasher.update(&(dep_manifest_hashes.len() as u64).to_le_bytes());
    for hash in dep_manifest_hashes.values() {
        hash_framed(&mut hasher, hash);
    }
    match selected_grammar {
        Some(name) => {
            hasher.update(&[1]);
            hash_framed(&mut hasher, name.as_bytes());
        }
        None => {
            hasher.update(&[0]);
        }
    }
    let spec_digest = hasher.finalize().to_hex().to_string();

    SpecFingerprint {
        spec_digest,
        world1_digest: core.compute_world1_digest(),
        manifest_path,
        manifest_hash,
        dep_manifests: dep_manifest_hashes,
        module_files,
        absent_manifests,
    }
}

/// Unified grammar selection shared between `kayo lsp` and `kayo inspect`.
pub(crate) fn select_spec_grammar(
    core: &CoreProgram,
    ide_spec: Option<&IdeManifestSpec>,
    grammar_override: Option<&str>,
    spec_path: &Path,
) -> Result<Option<CoreGrammar>, CliError> {
    if let Some(name) = grammar_override {
        return resolve_grammar_in_core(core, name)
            .cloned()
            .map(Some)
            .ok_or_else(|| {
                if core.grammars.is_empty() {
                    CliError::InvalidArgument(format!(
                        "grammar `{name}` not found in `{}` (spec defines no `grammar` declarations)",
                        spec_path.display()
                    ))
                } else {
                    let avail = available_grammar_names(core).join(", ");
                    CliError::InvalidArgument(format!(
                        "grammar `{name}` not found in `{}` (available: {avail})",
                        spec_path.display()
                    ))
                }
            });
    }

    if let Some(ide) = ide_spec {
        let Some(ide_grammar) = ide.grammar.as_deref() else {
            return Ok(None);
        };
        return resolve_grammar_in_core(core, ide_grammar)
            .cloned()
            .map(Some)
            .ok_or_else(|| {
                let avail = available_grammar_names(core).join(", ");
                CliError::InvalidArgument(format!(
                    "[ide] grammar `{ide_grammar}` not found in `{}` (available: {avail})",
                    spec_path.display()
                ))
            });
    }

    match core.grammars.as_slice() {
        [] => Ok(None),
        [only] => Ok(Some(only.clone())),
        _ => {
            let avail = available_grammar_names(core).join(", ");
            Err(CliError::InvalidArgument(format!(
                "spec `{}` defines multiple grammars ({avail}); specify `--grammar <Name>`",
                spec_path.display()
            )))
        }
    }
}

fn available_grammar_names(core: &CoreProgram) -> Vec<String> {
    core.grammars
        .iter()
        .map(|g| core.decl_modules.source_name(&g.name).into_owned())
        .collect()
}

fn resolve_grammar_in_core<'a>(core: &'a CoreProgram, raw: &str) -> Option<&'a CoreGrammar> {
    let name = raw.trim();
    if let Some(g) = core.grammars.iter().find(|g| g.name == name) {
        return Some(g);
    }
    if let Some((mod_prefix, local)) = name.rsplit_once("::") {
        let mangled = format!("{}__{local}", mod_prefix.replace("::", "__"));
        if let Some(g) = core.grammars.iter().find(|g| g.name == mangled) {
            return Some(g);
        }
        let suffix = format!("::{mod_prefix}");
        return core.grammars.iter().find(|g| {
            core.decl_modules.source_name(&g.name) == local
                && core
                    .decl_modules
                    .get(DeclNamespace::Grammar, &g.name)
                    .is_some_and(|owner| owner == mod_prefix || owner.ends_with(&suffix))
        });
    }
    core.grammars
        .iter()
        .find(|g| core.decl_modules.source_name(&g.name) == name)
}

fn lookup_symbol_workspace(
    engine: &WorkspaceEngine,
    uri: &str,
    query: &str,
    prove_laws: bool,
) -> IdeSymbolLookup {
    let Some(snap) = engine.snapshot(uri) else {
        return IdeSymbolLookup {
            query: query.to_owned(),
            matches: Vec::new(),
            definition: None,
            references: Vec::new(),
            hover: None,
        };
    };

    let matches: Vec<IdeSymbol> = snap
        .symbols
        .iter()
        .filter(|s| s.name == query || format!("{}::{}", s.kind, s.name) == query)
        .cloned()
        .collect();

    let anchor = if let Some(first) = matches.first() {
        Some((first.selection_range.start_line, first.selection_range.start_col))
    } else {
        snap.resolved
            .occurrences
            .iter()
            .find(|occ| {
                occ.module == snap.link.root_module
                    && match &occ.target {
                        ResolvedTarget::Local { name, .. } | ResolvedTarget::Decl { name, .. } => {
                            name == query
                        }
                    }
            })
            .map(|occ| snap.line_index.line_col(&snap.text, occ.span.start))
    };

    let Some((line, col)) = anchor else {
        return IdeSymbolLookup {
            query: query.to_owned(),
            matches,
            definition: None,
            references: Vec::new(),
            hover: None,
        };
    };

    let definition = engine.goto_definition(uri, line, col).or_else(|| {
        matches.first().map(|s| IdeLocation {
            uri: uri.to_owned(),
            range: s.selection_range,
            name: s.name.clone(),
            kind: s.kind.clone(),
        })
    });
    let mut references = engine.references(uri, line, col);
    sort_and_dedup_locations(&mut references);
    let hover = engine.hover(uri, line, col, prove_laws, None);

    IdeSymbolLookup {
        query: query.to_owned(),
        matches,
        definition,
        references,
        hover,
    }
}

fn lookup_symbol_generic(
    engine: &GenericDslEngine,
    uri: &str,
    query: &str,
) -> IdeSymbolLookup {
    let snap = engine.snapshot();
    let matches: Vec<IdeSymbol> = engine
        .document_symbols(uri)
        .into_iter()
        .filter(|s| s.name == query || format!("{}::{}", s.kind, s.name) == query)
        .collect();

    let mut references = Vec::new();
    for sym in &matches {
        references.extend(engine.references(
            uri,
            sym.selection_range.start_line,
            sym.selection_range.start_col,
            true,
        ));
    }
    let mut ref_def = None;
    for r in &snap.refs {
        if r.name.as_deref() == Some(query) {
            let def_uri = r.def_uri.as_deref().unwrap_or(uri);
            let use_uri = r.use_uri.as_deref().unwrap_or(def_uri);
            let name = r.name.clone().unwrap_or_else(|| query.to_owned());
            let kind = r.kind.clone().unwrap_or_else(|| "symbol".to_owned());
            if ref_def.is_none() {
                ref_def = Some(IdeLocation {
                    uri: def_uri.to_owned(),
                    range: r.def_range,
                    name: name.clone(),
                    kind: kind.clone(),
                });
            }
            references.push(IdeLocation {
                uri: def_uri.to_owned(),
                range: r.def_range,
                name: name.clone(),
                kind: kind.clone(),
            });
            references.push(IdeLocation {
                uri: use_uri.to_owned(),
                range: r.use_range,
                name,
                kind,
            });
        }
    }
    sort_and_dedup_locations(&mut references);

    let definition = ref_def.or_else(|| {
        matches.first().and_then(|sym| {
            engine
                .goto_definition(
                    uri,
                    sym.selection_range.start_line,
                    sym.selection_range.start_col,
                )
                .or_else(|| {
                    Some(IdeLocation {
                        uri: uri.to_owned(),
                        range: sym.selection_range,
                        name: sym.name.clone(),
                        kind: sym.kind.clone(),
                    })
                })
        })
    });

    let hover = if let Some(def) = &definition {
        engine.hover(&def.uri, def.range.start_line, def.range.start_col)
    } else if let Some(sym) = matches.first() {
        engine.hover(
            uri,
            sym.selection_range.start_line,
            sym.selection_range.start_col,
        )
    } else {
        None
    };

    IdeSymbolLookup {
        query: query.to_owned(),
        matches,
        definition,
        references,
        hover,
    }
}

fn sort_and_dedup_locations(locs: &mut Vec<IdeLocation>) {
    locs.sort_by(|a, b| {
        (
            a.uri.as_str(),
            a.range.start_line,
            a.range.start_col,
            a.range.end_line,
            a.range.end_col,
            a.name.as_str(),
        )
            .cmp(&(
                b.uri.as_str(),
                b.range.start_line,
                b.range.start_col,
                b.range.end_line,
                b.range.end_col,
                b.name.as_str(),
            ))
    });
    let mut seen = BTreeSet::new();
    locs.retain(|l| {
        seen.insert((
            l.uri.clone(),
            l.range.start_line,
            l.range.start_col,
            l.range.end_line,
            l.range.end_col,
        ))
    });
}

fn eval_query_expr(
    core: &CoreProgram,
    engine: &GenericDslEngine,
    expr: &str,
    doc_ctx: Option<(&str, &str)>,
) -> Result<JsonValue, CliError> {
    let args = infer_implicit_query_args(core, expr, doc_ctx);
    engine
        .eval_query(expr, &args)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))
}

fn eval_query_on_provider(
    core: &CoreProgram,
    provider: &dyn IdeSemanticProvider,
    expr: &str,
    doc_ctx: Option<(&str, &str)>,
) -> Result<JsonValue, CliError> {
    let args = infer_implicit_query_args(core, expr, doc_ctx);
    provider
        .eval_query(expr, &args, &CancelToken::new())
        .map_err(|e| CliError::InvalidArgument(e.to_string()))
}

fn infer_implicit_query_args(
    core: &CoreProgram,
    expr: &str,
    doc_ctx: Option<(&str, &str)>,
) -> Vec<JsonValue> {
    let trimmed = expr.trim();
    if trimmed.contains('(') {
        return Vec::new();
    }
    let Some((uri, text)) = doc_ctx else {
        return Vec::new();
    };
    let Some(params) = resolve_callable_params(core, trimmed) else {
        return Vec::new();
    };
    match params {
        [p] if is_files_list_type(&p.ty) => vec![json!([[uri, text]])],
        [p] if matches!(p.ty, TypeExpr::Str) || is_grammar_param(core, &p.ty) => {
            vec![JsonValue::String(text.to_owned())]
        }
        [p0, p1] if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str)) => vec![
            JsonValue::String(uri.to_owned()),
            JsonValue::String(text.to_owned()),
        ],
        _ => Vec::new(),
    }
}

fn resolve_callable_params<'a>(core: &'a CoreProgram, raw: &str) -> Option<&'a [Param]> {
    if let Some(q) = core
        .queries
        .iter()
        .find(|q| q.name == raw || core.decl_modules.source_name(&q.name) == raw)
    {
        return Some(q.params.as_slice());
    }
    if let Some(f) = core
        .fns
        .iter()
        .find(|f| f.name == raw || core.decl_modules.source_name(&f.name) == raw)
    {
        return Some(f.params.as_slice());
    }
    if let Some((mod_prefix, local)) = raw.rsplit_once("::") {
        let mangled = format!("{}__{local}", mod_prefix.replace("::", "__"));
        if let Some(q) = core.queries.iter().find(|q| q.name == mangled) {
            return Some(q.params.as_slice());
        }
        if let Some(f) = core.fns.iter().find(|f| f.name == mangled) {
            return Some(f.params.as_slice());
        }
    }
    None
}

fn is_files_list_type(ty: &TypeExpr) -> bool {
    let TypeExpr::List(inner) = ty else {
        return false;
    };
    matches!(
        inner.as_ref(),
        TypeExpr::Tuple(a, b, false)
            if matches!((a.as_ref(), b.as_ref()), (TypeExpr::Str, TypeExpr::Str))
    )
}

fn is_grammar_param(core: &CoreProgram, ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(name, args) if args.is_empty() => {
            core.grammars.iter().any(|g| g.ast_ty == *name)
        }
        TypeExpr::Named(name, args) if name == "Cst" => matches!(
            args.as_slice(),
            [TypeExpr::Named(inner, inner_args)]
                if inner_args.is_empty() && core.grammars.iter().any(|g| g.ast_ty == *inner)
        ),
        _ => false,
    }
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

#[derive(Serialize)]
struct CapabilitiesJsonReport<'a> {
    schema: &'static str,
    #[serde(flatten)]
    caps: &'a IdeCapabilities,
}

fn render_capabilities(caps: &IdeCapabilities, json_output: bool) -> Result<String, CliError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(&CapabilitiesJsonReport {
            schema: "kayo-inspect-capabilities/1",
            caps,
        })
        .map_err(|e| CliError::InvalidArgument(format!("capabilities JSON: {e}")))?;
        out.push('\n');
        return Ok(out);
    }
    let mut out = String::new();
    let _ = writeln!(out, "capabilities: {}", caps.spec_name);
    if !caps.world1_digest.is_empty() {
        let _ = writeln!(
            out,
            "  world1_digest: {}",
            &caps.world1_digest[..12.min(caps.world1_digest.len())]
        );
    }
    let _ = writeln!(
        out,
        "  grammar: {} ({})",
        caps.has_grammar,
        caps.grammar_name.as_deref().unwrap_or("none")
    );
    let _ = writeln!(out, "  extensions: [{}]", caps.extensions.join(", "));
    let _ = writeln!(
        out,
        "  hooks: diag={} symbols={} refs={} hover={}",
        caps.has_diag, caps.has_symbols, caps.has_refs, caps.has_hover
    );
    let _ = writeln!(
        out,
        "  counts: laws={} machines={}",
        caps.law_count, caps.machine_count
    );
    Ok(out)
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
    if let Some(caps) = &report.capabilities {
        let _ = writeln!(
            out,
            "capabilities: {} (grammar={}, diag={}, symbols={}, refs={}, hover={})",
            caps.spec_name, caps.has_grammar, caps.has_diag, caps.has_symbols, caps.has_refs, caps.has_hover
        );
    }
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
    if let Some(lookup) = &report.symbol_lookup {
        let _ = writeln!(
            out,
            "symbol({}): matches={} refs={}",
            lookup.query,
            lookup.matches.len(),
            lookup.references.len()
        );
        if let Some(def) = &lookup.definition {
            let _ = writeln!(
                out,
                "  definition: {} {} at {}:{}:{}",
                def.kind, def.name, def.uri, def.range.start_line, def.range.start_col
            );
        }
        if let Some(hov) = &lookup.hover {
            let _ = writeln!(out, "  hover:\n{}", hov.markdown);
        }
    }
    if let Some(val) = &report.query_result {
        let pretty = serde_json::to_string_pretty(val).unwrap_or_else(|_| val.to_string());
        let _ = writeln!(out, "query:\n{pretty}");
    }
    if let Some(verdict) = &report.try_law {
        let _ = writeln!(out, "try_law: {}", verdict.status);
        if let Some(detail) = &verdict.detail {
            let _ = writeln!(out, "  detail: {detail}");
        }
        if let Some(cex) = &verdict.counterexample {
            let _ = writeln!(out, "  counterexample: {cex}");
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_dsl::lang::prove::z3_available;
    use tempfile::tempdir;

    fn ide_fixture(name: &str) -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../kayo-lang-eval/tests/fixtures/ide")
            .join(name)
            .join("kayo.toml")
    }

    fn kayo_lang_spec_manifest() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec/kayo.toml")
    }

    #[test]
    fn missing_file_without_capabilities_or_diff_spec_returns_invalid_argument() {
        let err = run_inspect(&InspectArgs::default(), true).expect_err("must require file");
        assert!(matches!(err, CliError::InvalidArgument(_)), "{err:?}");

        let err_spec = run_inspect(
            &InspectArgs {
                spec: Some(ide_fixture("toy_lang")),
                ..InspectArgs::default()
            },
            true,
        )
        .expect_err("spec without file or query/prove/capabilities must fail");
        assert!(
            matches!(err_spec, CliError::InvalidArgument(_)),
            "{err_spec:?}"
        );
    }

    #[test]
    fn capabilities_json_works_for_archetypes_1_2_3_and_kayo_default() {
        // Default built-in .kayo capabilities without a target file.
        let (clean, rendered) = run_inspect(
            &InspectArgs {
                capabilities: true,
                ..InspectArgs::default()
            },
            true,
        )
        .expect("default capabilities");
        assert!(clean);
        let default_caps: IdeCapabilities =
            serde_json::from_str(&rendered).expect("parse default IdeCapabilities");
        assert_eq!(default_caps.spec_name, "kayo");
        assert!(default_caps.has_grammar && default_caps.has_diag && default_caps.has_hover);

        // Archetype 1: toy_lang
        let (_, toy_lang_val) = inspect_report_json(&InspectArgs {
            spec: Some(ide_fixture("toy_lang")),
            capabilities: true,
            ..InspectArgs::default()
        })
        .expect("toy_lang capabilities");
        let toy_lang: IdeCapabilities =
            serde_json::from_value(toy_lang_val).expect("parse toy_lang IdeCapabilities");
        assert_eq!(toy_lang.spec_name, "toy-lang");
        assert!(toy_lang.has_grammar);
        assert_eq!(toy_lang.grammar_name.as_deref(), Some("ToyLang"));
        assert_eq!(toy_lang.extensions, vec!["toy"]);
        assert!(toy_lang.has_diag && toy_lang.has_symbols && toy_lang.has_refs && toy_lang.has_hover);

        // Archetype 2: toy_ir
        let (_, toy_ir_val) = inspect_report_json(&InspectArgs {
            spec: Some(ide_fixture("toy_ir")),
            capabilities: true,
            ..InspectArgs::default()
        })
        .expect("toy_ir capabilities");
        let toy_ir: IdeCapabilities =
            serde_json::from_value(toy_ir_val).expect("parse toy_ir IdeCapabilities");
        assert_eq!(toy_ir.spec_name, "toy-ir");
        assert!(toy_ir.has_grammar);
        assert_eq!(toy_ir.grammar_name.as_deref(), Some("ToyIr"));
        assert_eq!(toy_ir.extensions, vec!["tir"]);
        assert!(toy_ir.has_diag && toy_ir.has_symbols && toy_ir.has_refs && toy_ir.has_hover);

        // Archetype 3: toy_isa (grammarless!)
        let (_, toy_isa_val) = inspect_report_json(&InspectArgs {
            spec: Some(ide_fixture("toy_isa")),
            capabilities: true,
            ..InspectArgs::default()
        })
        .expect("toy_isa capabilities");
        let toy_isa: IdeCapabilities =
            serde_json::from_value(toy_isa_val).expect("parse toy_isa IdeCapabilities");
        assert_eq!(toy_isa.spec_name, "toy-isa");
        assert!(!toy_isa.has_grammar);
        assert!(toy_isa.grammar_name.is_none());
        assert_eq!(toy_isa.extensions, vec!["isa"]);
        assert!(toy_isa.has_diag && toy_isa.has_symbols && !toy_isa.has_refs && !toy_isa.has_hover);
        assert_eq!(toy_isa.law_count, 2);
        assert_eq!(toy_isa.machine_count, 1);

        // Self-hosted semantics/kayo-lang/spec/kayo.toml
        let (_, kayo_spec_val) = inspect_report_json(&InspectArgs {
            spec: Some(kayo_lang_spec_manifest()),
            capabilities: true,
            ..InspectArgs::default()
        })
        .expect("kayo-lang-spec capabilities");
        let kayo_spec: IdeCapabilities =
            serde_json::from_value(kayo_spec_val).expect("parse kayo-lang-spec IdeCapabilities");
        assert_eq!(kayo_spec.spec_name, "kayo-lang-spec");
        assert!(kayo_spec.has_grammar);
        assert_eq!(kayo_spec.extensions, vec!["kayo"]);
        assert!(kayo_spec.has_diag && kayo_spec.has_symbols && kayo_spec.has_refs && kayo_spec.has_hover);
    }

    #[test]
    fn toy_lang_symbol_query_diagnostics_and_hover() {
        let tmp = tempdir().expect("tempdir");
        let sample = tmp.path().join("sample.toy");
        let src = "let x = 1;\nlet x = 2;\neval x + y;\n";
        fs::write(&sample, src).expect("write sample.toy");

        // --symbol x returns matching symbols, definition, references, and hover without LINE:COL.
        let (clean, val) = inspect_report_json(&InspectArgs {
            file: Some(sample.clone()),
            spec: Some(ide_fixture("toy_lang")),
            symbol: Some("x".to_owned()),
            ..InspectArgs::default()
        })
        .expect("toy_lang --symbol x");
        assert!(!clean, "undefined var `y` makes file unclean");
        let lookup = &val["symbol_lookup"];
        assert_eq!(lookup["query"], "x");
        assert_eq!(lookup["matches"].as_array().map(Vec::len), Some(2));
        assert!(lookup["definition"].is_object(), "{lookup}");
        assert!(
            lookup["references"].as_array().is_some_and(|r| r.len() >= 2),
            "expected def + use references: {lookup}"
        );
        assert!(
            lookup["hover"]["markdown"]
                .as_str()
                .is_some_and(|m| m.contains("let x")),
            "{lookup}"
        );

        // --query with inline call expression.
        let (_, q_inline) = inspect_report_json(&InspectArgs {
            file: Some(sample.clone()),
            spec: Some(ide_fixture("toy_lang")),
            query: Some("check(\"let x = 1;\\nlet x = 2;\\neval x + y;\\n\")".to_owned()),
            ..InspectArgs::default()
        })
        .expect("toy_lang inline --query");
        assert_eq!(
            q_inline["query_result"],
            json!(["duplicate binding: x", "undefined variable: y"])
        );

        // --query with bare function name fed from target file.
        let (_, q_bare) = inspect_report_json(&InspectArgs {
            file: Some(sample),
            spec: Some(ide_fixture("toy_lang")),
            query: Some("check".to_owned()),
            ..InspectArgs::default()
        })
        .expect("toy_lang bare --query");
        assert_eq!(
            q_bare["query_result"],
            json!(["duplicate binding: x", "undefined variable: y"])
        );
    }

    #[test]
    fn toy_ir_symbol_and_query_inspection() {
        let tmp = tempdir().expect("tempdir");
        let sample = tmp.path().join("entry.tir");
        let src = "block entry {\n  %a = const 1;\n  %b = add %a, %missing;\n  ret %b;\n}\n";
        fs::write(&sample, src).expect("write entry.tir");

        let (clean, val) = inspect_report_json(&InspectArgs {
            file: Some(sample.clone()),
            spec: Some(ide_fixture("toy_ir")),
            symbol: Some("%a".to_owned()),
            diagnostics: true,
            ..InspectArgs::default()
        })
        .expect("toy_ir --symbol %a");
        assert!(!clean);
        assert_eq!(val["diagnostics"].as_array().map(Vec::len), Some(1));
        let lookup = &val["symbol_lookup"];
        assert_eq!(lookup["matches"].as_array().map(Vec::len), Some(1));
        assert_eq!(lookup["definition"]["range"]["start_line"], 2);
        assert_eq!(lookup["references"].as_array().map(Vec::len), Some(2));
        assert!(
            lookup["hover"]["markdown"]
                .as_str()
                .is_some_and(|m| m.contains("%a = const")),
            "{lookup}"
        );

        let (_, q_val) = inspect_report_json(&InspectArgs {
            file: Some(sample),
            spec: Some(ide_fixture("toy_ir")),
            query: Some("ir_diag".to_owned()),
            ..InspectArgs::default()
        })
        .expect("toy_ir --query ir_diag");
        assert_eq!(q_val["query_result"].as_array().map(Vec::len), Some(1));
    }

    #[test]
    fn toy_isa_grammarless_diagnostics_query_prove_and_try_law() {
        let tmp = tempdir().expect("tempdir");
        let ok_isa = tmp.path().join("ok.isa");
        let bad_isa = tmp.path().join("bad.isa");
        fs::write(&ok_isa, "ISA:0102").expect("write ok.isa");
        fs::write(&bad_isa, "NOP").expect("write bad.isa");

        let (ok_clean, ok_val) = inspect_report_json(&InspectArgs {
            file: Some(ok_isa.clone()),
            spec: Some(ide_fixture("toy_isa")),
            ..InspectArgs::default()
        })
        .expect("toy_isa ok.isa");
        assert!(ok_clean);
        assert_eq!(ok_val["diagnostics"].as_array().map(Vec::len), Some(0));
        assert_eq!(ok_val["symbols"].as_array().map(Vec::len), Some(1));

        let (bad_clean, bad_val) = inspect_report_json(&InspectArgs {
            file: Some(bad_isa),
            spec: Some(ide_fixture("toy_isa")),
            ..InspectArgs::default()
        })
        .expect("toy_isa bad.isa");
        assert!(!bad_clean);
        assert_eq!(bad_val["diagnostics"].as_array().map(Vec::len), Some(1));

        let (_, q_val) = inspect_report_json(&InspectArgs {
            spec: Some(ide_fixture("toy_isa")),
            query: Some("isa_diag([[\"file:///bad.isa\", \"NOP\"]])".to_owned()),
            ..InspectArgs::default()
        })
        .expect("toy_isa --query");
        assert_eq!(q_val["query_result"].as_array().map(Vec::len), Some(1));

        if !z3_available() {
            return;
        }

        // --prove on --spec toy_isa via CachedVerifyOverlayProvider::warm_prove_laws
        let (prove_clean, prove_val) = inspect_report_json(&InspectArgs {
            file: Some(ok_isa.clone()),
            spec: Some(ide_fixture("toy_isa")),
            prove: true,
            rlimit: Some(250_000),
            ..InspectArgs::default()
        })
        .expect("toy_isa --prove");
        assert!(prove_clean, "{prove_val}");
        let laws = prove_val["laws"].as_array().expect("laws array");
        assert_eq!(laws.len(), 2, "{prove_val}");
        assert!(
            laws.iter().all(|l| l["status"] == "proved"),
            "expected all toy_isa laws proved: {prove_val}"
        );

        // --try-law proved
        let (try_ok_clean, try_ok_val) = inspect_report_json(&InspectArgs {
            file: Some(ok_isa.clone()),
            spec: Some(ide_fixture("toy_isa")),
            try_law: Some("forall [s1, s2] in ToyCpu::steps. s2.tapes.acc >= s1.tapes.acc".to_owned()),
            rlimit: Some(250_000),
            ..InspectArgs::default()
        })
        .expect("toy_isa --try-law proved");
        assert!(try_ok_clean, "{try_ok_val}");
        assert_eq!(try_ok_val["try_law"]["status"], "proved");

        // --try-law refuted
        let (refuted_clean, refuted_val) = inspect_report_json(&InspectArgs {
            file: Some(ok_isa),
            spec: Some(ide_fixture("toy_isa")),
            try_law: Some("forall [s1, s2] in ToyCpu::steps. s2.tapes.pc == s1.tapes.pc".to_owned()),
            rlimit: Some(250_000),
            ..InspectArgs::default()
        })
        .expect("toy_isa --try-law refuted");
        assert!(!refuted_clean, "{refuted_val}");
        assert_eq!(refuted_val["try_law"]["status"], "refuted");
        assert!(
            refuted_val["try_law"]["counterexample"]
                .as_str()
                .is_some_and(|c| !c.trim().is_empty()),
            "expected non-empty counterexample: {refuted_val}"
        );
    }

    #[test]
    fn standalone_kayo_in_tempdir_supports_existing_flags_symbol_query_prove_and_try_law() {
        let tmp = tempdir().expect("tempdir");
        let file = tmp.path().join("standalone.kayo");
        let src = "\
pub fn double(x: Int) -> Int {
    x + x
}

pub fn quad(y: Int) -> Int {
    double(double(y))
}

law double_eq: forall x: Int . double(x) == x * 2;
";
        fs::write(&file, src).expect("write standalone.kayo");

        // Default inspection + --at + --blast-radius intact.
        let (clean, base) = inspect_report_json(&InspectArgs {
            file: Some(file.clone()),
            at: Some("6:6".to_owned()),
            blast_radius: Some("double".to_owned()),
            symbols: true,
            diagnostics: true,
            ..InspectArgs::default()
        })
        .expect("standalone kayo inspect");
        assert!(clean, "{base}");
        assert_eq!(base["diagnostics"].as_array().map(Vec::len), Some(0));
        assert_eq!(base["symbols"].as_array().map(Vec::len), Some(3));
        assert_eq!(base["definition"]["name"], "double");
        assert!(
            base["hover"]["markdown"]
                .as_str()
                .is_some_and(|m| m.contains("fn double"))
        );
        assert!(
            base["blast_radius"]["reverse_cone"]
                .to_string()
                .contains("quad"),
            "{base}"
        );

        // --symbol double without LINE:COL.
        let (_, sym_val) = inspect_report_json(&InspectArgs {
            file: Some(file.clone()),
            symbol: Some("double".to_owned()),
            ..InspectArgs::default()
        })
        .expect("standalone --symbol double");
        let lookup = &sym_val["symbol_lookup"];
        assert_eq!(lookup["matches"].as_array().map(Vec::len), Some(1));
        assert_eq!(lookup["definition"]["range"]["start_line"], 1);
        assert!(
            lookup["references"].as_array().is_some_and(|r| r.len() >= 2),
            "expected references to double in quad & law: {lookup}"
        );
        assert!(
            lookup["hover"]["markdown"]
                .as_str()
                .is_some_and(|m| m.contains("fn double"))
        );

        // --query double(21) -> 42.
        let (_, q_val) = inspect_report_json(&InspectArgs {
            file: Some(file.clone()),
            query: Some("double(21)".to_owned()),
            ..InspectArgs::default()
        })
        .expect("standalone --query double(21)");
        assert_eq!(q_val["query_result"], json!(42));

        if !z3_available() {
            return;
        }

        // --prove on standalone .kayo.
        let (prove_clean, prove_val) = inspect_report_json(&InspectArgs {
            file: Some(file.clone()),
            prove: true,
            rlimit: Some(250_000),
            ..InspectArgs::default()
        })
        .expect("standalone --prove");
        assert!(prove_clean, "{prove_val}");
        assert_eq!(prove_val["laws"][0]["name"], "double_eq");
        assert_eq!(prove_val["laws"][0]["status"], "proved");

        // --try-law proved + refuted on standalone .kayo.
        let (ok_proved, val_proved) = inspect_report_json(&InspectArgs {
            file: Some(file.clone()),
            try_law: Some("forall x: Int . quad(x) == x * 4".to_owned()),
            rlimit: Some(250_000),
            ..InspectArgs::default()
        })
        .expect("standalone --try-law proved");
        assert!(ok_proved, "{val_proved}");
        assert_eq!(val_proved["try_law"]["status"], "proved");

        let (ok_refuted, val_refuted) = inspect_report_json(&InspectArgs {
            file: Some(file),
            try_law: Some("forall x: Int . double(x) > 10".to_owned()),
            rlimit: Some(250_000),
            ..InspectArgs::default()
        })
        .expect("standalone --try-law refuted");
        assert!(!ok_refuted, "{val_refuted}");
        assert_eq!(val_refuted["try_law"]["status"], "refuted");
        assert!(
            val_refuted["try_law"]["counterexample"]
                .as_str()
                .is_some_and(|c| !c.trim().is_empty())
        );
    }

    #[test]
    fn kayo_inspect_prove_refuted_law_is_unclean_and_blast_radius_errors_are_explicit() {
        let tmp = tempdir().expect("tempdir");
        let file = tmp.path().join("refuted_law.kayo");
        fs::write(
            &file,
            "pub fn f(x: Int) -> Int { x + 1 }\nlaw bad_law: forall x: Int . f(x) == x;\n",
        )
        .expect("write refuted_law.kayo");

        // Unknown decl in --blast-radius returns InvalidArgument.
        let err_unknown = inspect_report_json(&InspectArgs {
            file: Some(file.clone()),
            blast_radius: Some("does_not_exist".to_owned()),
            ..InspectArgs::default()
        })
        .expect_err("unknown decl must error");
        assert!(matches!(err_unknown, CliError::InvalidArgument(_)), "{err_unknown:?}");

        // --blast-radius paired with --spec returns InvalidArgument.
        let toy_file = tmp.path().join("a.toy");
        fs::write(&toy_file, "let x = 1;\n").expect("write a.toy");
        let err_spec_br = inspect_report_json(&InspectArgs {
            file: Some(toy_file),
            spec: Some(ide_fixture("toy_lang")),
            blast_radius: Some("x".to_owned()),
            ..InspectArgs::default()
        })
        .expect_err("--blast-radius with --spec must error");
        assert!(matches!(err_spec_br, CliError::InvalidArgument(_)), "{err_spec_br:?}");

        // Relative path produces valid RFC 3986 file:/// URI.
        let rel_uri = local_file_uri(Path::new("relative_sample.kayo"));
        assert!(rel_uri.starts_with("file:///"), "expected absolute file URI, got {rel_uri}");

        if !z3_available() {
            return;
        }

        let (clean, val) = inspect_report_json(&InspectArgs {
            file: Some(file),
            prove: true,
            rlimit: Some(250_000),
            ..InspectArgs::default()
        })
        .expect("prove refuted_law.kayo");
        assert!(!clean, "refuted law must make `kayo inspect --prove` unclean: {val}");
        assert_eq!(val["laws"][0]["status"], "refuted", "{val}");
    }

    #[test]
    fn rejects_unresolvable_ide_hook_names_in_kayo_toml() {
        let tmp = tempdir().expect("tempdir");
        fs::write(
            tmp.path().join("kayo.toml"),
            "[package]\nname = \"bad-hook\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [ide]\nextensions = [\"toy\"]\ndiag = \"chekc\"\n",
        )
        .expect("write kayo.toml");
        fs::write(
            tmp.path().join("main.kayo"),
            "pub fn check(src: Str) -> List<Str> { [] }\n",
        )
        .expect("write main.kayo");

        let Err(err) = load_spec_engine_with_sandbox(
            &tmp.path().join("kayo.toml"),
            None,
            IdeSandbox::Core,
            None,
            None,
        ) else {
            panic!("mistyped diag = \"chekc\" must fail instead of silently producing clean docs");
        };
        let msg = err.to_string();
        assert!(
            msg.contains("diag") && msg.contains("chekc"),
            "expected descriptive hook error, got: {msg}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn read_bounded_utf8_rejects_dev_zero_and_non_regular_files() {
        let dev_zero = Path::new("/dev/zero");
        if dev_zero.exists() {
            let err = read_bounded_utf8(dev_zero).expect_err("/dev/zero must be rejected");
            assert!(
                err.to_string().contains("not a regular file"),
                "unexpected error for /dev/zero: {err}"
            );
        }
        let tmp = tempdir().expect("tempdir");
        let dir_err = read_bounded_utf8(tmp.path()).expect_err("directory must be rejected");
        assert!(
            dir_err.to_string().contains("not a regular file"),
            "unexpected error for directory: {dir_err}"
        );
    }

    #[test]
    fn inspect_tools_only_toy_lang_tools_capabilities_diagnostics_symbols_hover_and_query() {
        let spec_manifest = ide_fixture("toy_lang_tools");
        let (_, caps_val) = inspect_report_json(&InspectArgs {
            spec: Some(spec_manifest.clone()),
            capabilities: true,
            ..InspectArgs::default()
        })
        .expect("toy_lang_tools capabilities");
        let caps: IdeCapabilities =
            serde_json::from_value(caps_val).expect("parse toy_lang_tools IdeCapabilities");
        assert_eq!(caps.spec_name, "toy-lang-tools");
        assert!(caps.has_grammar);
        assert_eq!(caps.grammar_name.as_deref(), Some("ToyLang"));
        assert_eq!(caps.extensions, vec!["toy"]);
        assert!(caps.has_diag && caps.has_symbols && caps.has_refs && caps.has_hover);

        let tmp = tempdir().expect("tempdir");
        let sample = tmp.path().join("sample.toy");
        fs::write(&sample, "let x = 1;\nlet x = 2;\neval x + y;\n").expect("write sample.toy");

        let (clean, report) = inspect_report_json(&InspectArgs {
            file: Some(sample.clone()),
            spec: Some(spec_manifest.clone()),
            diagnostics: true,
            symbols: true,
            symbol: Some("x".to_owned()),
            at: Some("3:6".to_owned()),
            ..InspectArgs::default()
        })
        .expect("inspect toy_lang_tools sample");
        assert!(!clean, "undefined var y must mark report unclean");
        assert!(report["diagnostics"].as_array().is_some_and(|d| d.len() >= 2));
        assert_eq!(report["symbols"].as_array().map(Vec::len), Some(2));
        assert!(report["definition"].is_object());
        assert!(
            report["symbol_lookup"]["hover"]["markdown"]
                .as_str()
                .is_some_and(|m| m.contains("let x")),
            "{report}"
        );

        let (_, q_val) = inspect_report_json(&InspectArgs {
            file: Some(sample),
            spec: Some(spec_manifest),
            query: Some("check".to_owned()),
            ..InspectArgs::default()
        })
        .expect("inspect toy_lang_tools --query check");
        assert_eq!(
            q_val["query_result"],
            json!(["duplicate binding: x", "undefined variable: y"])
        );
    }

    #[test]
    fn inspect_handler_selects_between_multiple_ide_core_handlers_and_runs_stateful_handler() {
        let tmp = tempdir().expect("tempdir");
        let spec_dir = tmp.path().join("multi_ide");
        fs::create_dir_all(spec_dir.join("src")).expect("mkdir src");
        fs::create_dir_all(spec_dir.join("tools")).expect("mkdir tools");
        fs::write(
            spec_dir.join("kayo.toml"),
            "[package]\nname = \"multi-ide\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(spec_dir.join("src/main.kayo"), "pub fn noop() -> U8 { 0 }\n")
            .expect("write main.kayo");
        fs::write(
            spec_dir.join("tools/ide.kayo"),
            r#"
import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};

fn toy_diag(files: List<(Str, Str)>) -> List<IdeDiag> {
    [new IdeDiag {
        span: span_of(files),
        message: "from ToyIde",
        severity: "warning",
        code: Option::Some("TOY"),
        hint: Option::None,
        uri: Option::None,
        related: [],
    }]
}
fn toy_symbols(files: List<(Str, Str)>) -> List<IdeSymbol> {
    [new IdeSymbol {
        name: "toy_sym",
        kind: "function",
        span: span_of(files),
        selection_span: Option::Some(span_of(files)),
        uri: Option::None,
        detail: Option::None,
        container: Option::None,
    }]
}
fn toy_refs(files: List<(Str, Str)>) -> List<IdeRef> { [] }

pub machine ToyIde : IdeCore {
    rule diag = toy_diag;
    rule symbols = toy_symbols;
    rule refs = toy_refs;
}

pub machine CachedIde : IdeCore {
    tapes { count: U64 }
    rule diag(files: List<(Str, Str)>) -> List<IdeDiag> { count: c => c + 1 } where {
        [new IdeDiag {
            span: span_of(files),
            message: "from CachedIde",
            severity: "warning",
            code: Option::Some("CACHED"),
            hint: Option::None,
            uri: Option::None,
            related: [],
        }]
    }
    rule symbols(files: List<(Str, Str)>) -> List<IdeSymbol> { count: c => c + 1 } where {
        [new IdeSymbol {
            name: "cached_sym",
            kind: "function",
            span: span_of(files),
            selection_span: Option::Some(span_of(files)),
            uri: Option::None,
            detail: Option::None,
            container: Option::None,
        }]
    }
    rule refs(files: List<(Str, Str)>) -> List<IdeRef> { count: c => c + 1 } where { [] }
}
"#,
        )
        .expect("write tools/ide.kayo");

        let sample = tmp.path().join("sample.dsl");
        fs::write(&sample, "hello\n").expect("write sample.dsl");

        // Ambiguous without `--handler` lists both candidates.
        let ambig = inspect_report_json(&InspectArgs {
            file: Some(sample.clone()),
            spec: Some(spec_dir.clone()),
            diagnostics: true,
            sandbox: IdeSandbox::Core,
            ..InspectArgs::default()
        })
        .expect_err("ambiguous IdeCore handlers must error");
        let ambig_msg = ambig.to_string();
        assert!(
            ambig_msg.contains("ToyIde") && ambig_msg.contains("CachedIde"),
            "expected both candidates: {ambig_msg}"
        );

        // `--handler ToyIde` selects the stateless handler.
        let (clean_toy, toy_report) = inspect_report_json(&InspectArgs {
            file: Some(sample.clone()),
            spec: Some(spec_dir.clone()),
            handler: Some("ToyIde".to_owned()),
            diagnostics: true,
            symbols: true,
            sandbox: IdeSandbox::Core,
            ..InspectArgs::default()
        })
        .expect("inspect --handler ToyIde");
        assert!(clean_toy);
        assert_eq!(toy_report["diagnostics"][0]["message"], json!("from ToyIde"));
        assert_eq!(toy_report["symbols"][0]["name"], json!("toy_sym"));

        // `--handler CachedIde --sandbox core` runs the stateful IdeCore handler via CoreEval!
        let (clean_cached, cached_report) = inspect_report_json(&InspectArgs {
            file: Some(sample.clone()),
            spec: Some(spec_dir.clone()),
            handler: Some("CachedIde".to_owned()),
            diagnostics: true,
            symbols: true,
            sandbox: IdeSandbox::Core,
            ..InspectArgs::default()
        })
        .expect("inspect --handler CachedIde --sandbox core");
        assert!(clean_cached);
        assert_eq!(
            cached_report["diagnostics"][0]["message"],
            json!("from CachedIde")
        );
        assert_eq!(cached_report["symbols"][0]["name"], json!("cached_sym"));

        // Under strict `--sandbox native`, stateful CachedIde loads cleanly (`--capabilities` works)
        // and refuses cleanly at execution time with an explicit message (never failing at load time).
        let (clean_caps, caps_val) = inspect_report_json(&InspectArgs {
            spec: Some(spec_dir.clone()),
            handler: Some("CachedIde".to_owned()),
            capabilities: true,
            sandbox: IdeSandbox::Native,
            ..InspectArgs::default()
        })
        .expect("stateful CachedIde --capabilities must not fail at load time");
        assert!(clean_caps);
        assert_eq!(caps_val["has_diag"], json!(true));
        assert_eq!(caps_val["has_symbols"], json!(true));

        let (clean_native, native_report) = inspect_report_json(&InspectArgs {
            file: Some(sample),
            spec: Some(spec_dir),
            handler: Some("CachedIde".to_owned()),
            diagnostics: true,
            sandbox: IdeSandbox::Native,
            ..InspectArgs::default()
        })
        .expect("stateful CachedIde under --sandbox native must not fail at load time");
        assert!(!clean_native);
        assert!(
            native_report["diagnostics"][0]["message"]
                .as_str()
                .is_some_and(|m| m.contains("stateful") && m.contains("--sandbox core")),
            "expected explicit stateful refusal diagnostic: {native_report}"
        );
    }

    #[test]
    fn format_only_tool_preserves_world1_grammar_and_queries() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("fmt_only_world1");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"fmt-only-w1\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"VSrc\"\nextensions = [\"v\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(
            proj.join("src/main.kayo"),
            "enum VNode { Atom(Str) }\n\
             tokens VLex {\n\
                 #[skip] Ws = \"[ \\t\\r\\n]+\",\n\
                 Ident: Str = \"[a-z]+\",\n\
             }\n\
             grammar VSrc: VLex <-> VNode {\n\
                 Ident(x) \";\" <-> VNode::Atom(x);\n\
             }\n\
             pub fn world1_fn(x: U64) -> U64 { x + 1 }\n",
        )
        .expect("write main.kayo");
        fs::write(
            proj.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_v(src: Str) -> Str {\n\
                 if Str::starts_with(src, \"FMT:\") { src } else { \"FMT:\" ++ src }\n\
             }\n\
             pub machine VFmt : IdeFormatProvider { rule fmt = fmt_v; }\n",
        )
        .expect("write tools/fmt.kayo");

        let loaded = load_spec_engine_with_options_confined(
            &proj,
            None,
            None,
            IdeSandbox::Core,
            None,
            None,
            None,
        )
        .expect("load format-only [tools] spec preserving World-1 engine");
        assert!(
            loaded.ide_format_tool.is_some(),
            "format-only tool must be attached separately"
        );
        assert_eq!(loaded.extensions, vec!["v".to_owned()]);

        let (caps_ok, caps) = inspect_report_json(&InspectArgs {
            spec: Some(proj.clone()),
            capabilities: true,
            sandbox: IdeSandbox::Core,
            ..InspectArgs::default()
        })
        .expect("capabilities on format-only [tools]");
        assert!(caps_ok);
        assert_eq!(caps["has_grammar"], json!(true), "{caps}");
        assert_eq!(caps["grammar_name"], json!("VSrc"), "{caps}");
        assert_eq!(caps["extensions"], json!(["v"]), "{caps}");

        let (q_ok, q_report) = inspect_report_json(&InspectArgs {
            spec: Some(proj),
            query: Some("world1_fn(3)".to_owned()),
            sandbox: IdeSandbox::Core,
            ..InspectArgs::default()
        })
        .expect("world1_fn query must keep working alongside format-only [tools]");
        assert!(q_ok);
        assert_eq!(q_report["query_result"], json!(4), "{q_report}");
    }

    #[test]
    fn diff_spec_propagates_handler_flag_for_multiple_ide_core_handlers() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let write_spec = |dir: &Path, i1_msg: &str, i2_msg: &str| {
            fs::create_dir_all(dir.join("src")).expect("mkdir src");
            fs::create_dir_all(dir.join("tools")).expect("mkdir tools");
            fs::write(
                dir.join("kayo.toml"),
                "[package]\nname = \"two-ide\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
                 [tools]\nide = \"tools/ide.kayo\"\n",
            )
            .expect("write kayo.toml");
            fs::write(dir.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n")
                .expect("write main.kayo");
            fs::write(
                dir.join("tools/ide.kayo"),
                format!(
                    "import kayo_ide::ide::{{IdeCore, IdeDiag, IdeRef, IdeSymbol}};\n\
                     fn mk_diag(msg: Str, files: List<(Str, Str)>) -> List<IdeDiag> {{\n\
                         [new IdeDiag {{\n\
                             span: span_of(files),\n\
                             message: msg,\n\
                             severity: \"warning\",\n\
                             code: Option::Some(\"D\"),\n\
                             hint: Option::None,\n\
                             uri: Option::None,\n\
                             related: [],\n\
                         }}]\n\
                     }}\n\
                     fn d1(files: List<(Str, Str)>) -> List<IdeDiag> {{ mk_diag(\"{i1_msg}\", files) }}\n\
                     fn d2(files: List<(Str, Str)>) -> List<IdeDiag> {{ mk_diag(\"{i2_msg}\", files) }}\n\
                     fn no_syms(files: List<(Str, Str)>) -> List<IdeSymbol> {{ [] }}\n\
                     fn no_refs(files: List<(Str, Str)>) -> List<IdeRef> {{ [] }}\n\
                     pub machine I1 : IdeCore {{ rule diag = d1; rule symbols = no_syms; rule refs = no_refs; }}\n\
                     pub machine I2 : IdeCore {{ rule diag = d2; rule symbols = no_syms; rule refs = no_refs; }}\n"
                ),
            )
            .expect("write tools/ide.kayo");
        };

        let old_dir = tmp.path().join("old");
        let new_dir = tmp.path().join("new");
        write_spec(&old_dir, "i1-old", "i2-same");
        write_spec(&new_dir, "i1-new", "i2-same");
        let corpus = tmp.path().join("corpus");
        fs::create_dir_all(&corpus).expect("mkdir corpus");
        fs::write(corpus.join("sample.txt"), "hello\n").expect("write corpus file");

        let ambig = inspect_report_json(&InspectArgs {
            diff_spec: Some(old_dir.clone()),
            spec: Some(new_dir.clone()),
            corpus: Some(corpus.clone()),
            sandbox: IdeSandbox::Core,
            ..InspectArgs::default()
        })
        .expect_err("diff-spec without --handler must error on ambiguous IdeCore handlers");
        assert!(
            ambig.to_string().contains("--handler"),
            "expected --handler hint: {ambig}"
        );

        let (ok, report) = inspect_report_json(&InspectArgs {
            diff_spec: Some(old_dir),
            spec: Some(new_dir),
            corpus: Some(corpus),
            handler: Some("I1".to_owned()),
            sandbox: IdeSandbox::Core,
            ..InspectArgs::default()
        })
        .expect("diff-spec --handler I1 must succeed");
        assert!(ok);
        assert_eq!(report["summary"]["files_changed"], json!(1), "{report}");
        assert_eq!(
            report["files"][0]["diagnostics_added"][0]["message"],
            json!("i1-new"),
            "{report}"
        );
        assert_eq!(
            report["files"][0]["diagnostics_removed"][0]["message"],
            json!("i1-old"),
            "{report}"
        );
    }

    #[test]
    fn r2b_m3_and_m6_minor_absent_manifest_drift_and_portable_format_only_digest() {
        let tmp = tempdir().expect("tempdir");

        // R2B-m3: creating a new enclosing tools/kayo.toml invalidates SpecFingerprint.
        let proj = tmp.path().join("absent_manifest_drift");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"drift-pkg\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn val() -> U64 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/ide.kayo"),
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             import crate::main::{val};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> { let _ = val(); [] }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine DriftIde : IdeCore { rule diag = d; rule symbols = s; rule refs = r; }\n",
        )
        .expect("write tools/ide.kayo");

        let loaded = load_spec_engine_with_sandbox(&proj, None, IdeSandbox::Core, None, None)
            .expect("load drift-pkg");
        assert!(loaded.fingerprint.is_unchanged_on_disk());
        fs::write(
            proj.join("tools/kayo.toml"),
            "[package]\nname = \"tools-pkg\"\nversion = \"0.1.0\"\nentry = \"ide.kayo\"\n",
        )
        .expect("create tools/kayo.toml");
        assert!(
            !loaded.fingerprint.is_unchanged_on_disk(),
            "creating new enclosing tools/kayo.toml must invalidate SpecFingerprint"
        );

        // R2B-m6: FormatOnly spec_digest is identical across two different checkout directories.
        let write_format_only_checkout = |root: &Path| {
            fs::create_dir_all(root.join("src")).expect("mkdir src");
            fs::create_dir_all(root.join("tools")).expect("mkdir tools");
            fs::write(
                root.join("kayo.toml"),
                "[package]\nname = \"portable-fmt\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
                 [[grammar]]\nname = \"Mini\"\nextensions = [\"mini\"]\n\n\
                 [tools]\nfmt = \"tools/fmt.kayo\"\n",
            )
            .expect("write kayo.toml");
            fs::write(
                root.join("src/main.kayo"),
                "enum E { Id(Str) }\n\
                 tokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Ident: Str = \"[a-z]+\", }\n\
                 grammar Mini: L <-> E { Ident(x) \";\" <-> E::Id(x); }\n",
            )
            .expect("write main.kayo");
            fs::write(
                root.join("tools/fmt.kayo"),
                "import kayo_ide::ide::{IdeFormatProvider};\n\
                 fn f(src: Str) -> Str { src }\n\
                 pub machine MiniFmt : IdeFormatProvider { rule fmt = f; }\n",
            )
            .expect("write tools/fmt.kayo");
        };
        let checkout_a = tmp.path().join("checkout_alpha/repo");
        let checkout_b = tmp.path().join("checkout_beta/nested/repo");
        write_format_only_checkout(&checkout_a);
        write_format_only_checkout(&checkout_b);

        let loaded_a =
            load_spec_engine_with_sandbox(&checkout_a, None, IdeSandbox::Core, None, None)
                .expect("load checkout_a");
        let loaded_b =
            load_spec_engine_with_sandbox(&checkout_b, None, IdeSandbox::Core, None, None)
                .expect("load checkout_b");
        assert!(loaded_a.ide_format_tool.is_some());
        assert_eq!(
            loaded_a.fingerprint.spec_digest, loaded_b.fingerprint.spec_digest,
            "FormatOnly spec_digest must be portable across checkout paths"
        );
    }
}
