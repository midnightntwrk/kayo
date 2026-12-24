#![forbid(unsafe_code)]
//! `kayo inspect`: 1-shot structured semantic, diagnostic, symbol, hover, blast-radius, query,
//! capabilities, spec-diff, and Z3 proof inspection for humans and AI agents.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use clap::Args;
use kayo_dsl::lang::cache::ArtifactCache;
use kayo_dsl::lang::core_ir::{CoreGrammar, CoreProgram, DeclNamespace, Param, TypeExpr};
use kayo_dsl::lang::ide::{
    CancelToken, GenericDslEngine, IdeBlastRadius, IdeCapabilities, IdeDiagnostic, IdeHover,
    IdeLocation, IdeSemanticProvider, IdeSeverity, IdeSymbol, IdeVerifyOverlayProvider,
    LawProofEntry, LawProofStatus, TryLawRequest, TryLawVerdict, WorkspaceEngine,
    file_uri_from_path,
};
use kayo_dsl::lang::load_and_elaborate_with_overrides;
use kayo_dsl::lang::manifest::{IdeManifestSpec, KayoManifest};
use kayo_dsl::lang::module_sources::ModuleSources;
use kayo_dsl::lang::resolve::ResolvedTarget;
use kayo_lang_verify::lang::ide_verify::CachedVerifyOverlayProvider;
use serde::Serialize;
use serde_json::{Value as JsonValue, json};

use crate::CliError;
use crate::inspect_diff::{self, DiffSpecOptions, DiffSpecReport};
use crate::lsp_cmd::{IdeSandbox, build_ide_semantic_provider, validate_ide_sandbox};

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

/// Reads a UTF-8 file from disk while enforcing [`MAX_INSPECT_FILE_BYTES`].
pub(crate) fn read_bounded_utf8(path: &Path) -> Result<String, CliError> {
    let meta = fs::metadata(path)?;
    if meta.len() > MAX_INSPECT_FILE_BYTES {
        return Err(CliError::InvalidArgument(format!(
            "file `{}` exceeds maximum inspect size of {} bytes",
            path.display(),
            MAX_INSPECT_FILE_BYTES
        )));
    }
    Ok(fs::read_to_string(path)?)
}

/// Opens the default per-user CAS store as an [`ArtifactCache`], returning `None` if unavailable.
#[must_use]
pub(crate) fn open_default_artifact_cache() -> Option<Arc<dyn ArtifactCache>> {
    let dir = crate::cache_adapter::default_user_cas_dir()?;
    kayo_cas_core::store::CasStore::open(&dir)
        .ok()
        .map(|store| Arc::new(store) as Arc<dyn ArtifactCache>)
}

/// Command-line arguments for `kayo inspect` (dual human/agent query CLI).
#[derive(Debug, Clone, Default, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "CLI argument struct exposes independent boolean flags for `kayo inspect`"
)]
pub struct InspectArgs {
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
    /// Baseline specification path to compare against `--spec` across every file in `--corpus`.
    #[arg(long)]
    pub diff_spec: Option<PathBuf>,
    /// Corpus file or directory inspected by `--diff-spec`.
    #[arg(long)]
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
        true
    }
}

/// Loaded `--spec` engine bundle combining [`GenericDslEngine`], the configured
/// [`IdeSemanticProvider`], [`CachedVerifyOverlayProvider`], and composite [`SpecFingerprint`].
pub(crate) struct LoadedSpecEngine {
    pub(crate) core: Arc<CoreProgram>,
    pub(crate) engine: GenericDslEngine,
    pub(crate) verify: Arc<CachedVerifyOverlayProvider>,
    pub(crate) fingerprint: SpecFingerprint,
    pub(crate) extensions: Vec<String>,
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
                sandbox: args.sandbox,
                wasm_fuel: args.wasm_fuel,
                wasm_max_memory_bytes: args.wasm_max_memory_bytes,
                new_loaded: loaded,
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
        let mut engine = WorkspaceEngine::new();
        let snap = engine.update_document(&uri, src);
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

    let (file_label, doc_ctx, diags, syms) = if let Some(file) = args.file.as_deref() {
        let src = read_bounded_utf8(file)?;
        let uri = local_file_uri(file);
        let diags = loaded.engine.update_document(&uri, src.clone());
        let syms = loaded.engine.document_symbols(&uri);
        (
            file.display().to_string(),
            Some((uri, src)),
            Some(diags),
            Some(syms),
        )
    } else {
        (spec_path.display().to_string(), None, None, None)
    };

    let (hover, definition) = match (&args.at, &doc_ctx) {
        (Some(at), Some((uri, _))) => {
            let (line, col) = parse_line_col(at)?;
            (
                loaded.engine.hover(uri, line, col),
                loaded.engine.goto_definition(uri, line, col),
            )
        }
        _ => (None, None),
    };

    let symbol_lookup = match (args.symbol.as_deref(), &doc_ctx) {
        (Some(name), Some((uri, _))) => Some(lookup_symbol_generic(&loaded.engine, uri, name)),
        _ => None,
    };

    let query_result = match args.query.as_deref() {
        Some(expr) => {
            let ctx_ref = doc_ctx
                .as_ref()
                .map(|(u, s)| (u.as_str(), s.as_str()));
            Some(eval_query_expr(&loaded.core, &loaded.engine, expr, ctx_ref)?)
        }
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

    if let Some((ref uri, _)) = doc_ctx {
        loaded.engine.close_document(uri);
    }

    let no_diag_errors = diags
        .as_ref()
        .is_none_or(|ds| !ds.iter().any(|d| d.severity == IdeSeverity::Error));
    let try_law_clean = try_law
        .as_ref()
        .is_none_or(|verdict| verdict.status == "proved");
    let laws_clean = laws.as_ref().is_none_or(|entries| {
        entries
            .iter()
            .all(|e| !matches!(e.status, LawProofStatus::Refuted | LawProofStatus::ToolError))
    });
    let clean = no_diag_errors && try_law_clean && laws_clean;

    let report = InspectReport {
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

fn execute_kayo_inspect(args: &InspectArgs, file: &Path) -> Result<(bool, InspectOutcome), CliError> {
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

    let mut engine = WorkspaceEngine::new();
    let (diags, syms, core_opt) = {
        let snap = engine.update_document(&uri, src.clone());
        (
            snap.diagnostics.clone(),
            snap.symbols.clone(),
            snap.core.clone(),
        )
    };
    let no_diag_errors = !diags.iter().any(|d| d.severity == IdeSeverity::Error);

    let (hover, definition) = if let Some(at) = &args.at {
        let (line, col) = parse_line_col(at)?;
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
                .with_entry_path(file.to_path_buf());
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
            .all(|e| !matches!(e.status, LawProofStatus::Refuted | LawProofStatus::ToolError))
    });
    let clean = no_diag_errors && try_law_clean && laws_clean;

    let report = InspectReport {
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
                .with_entry_path(file.to_path_buf());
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
    load_spec_engine_with_sandbox(
        spec_path,
        args.grammar.as_deref(),
        args.sandbox,
        args.wasm_fuel,
        args.wasm_max_memory_bytes,
    )
}

#[expect(
    clippy::large_stack_frames,
    clippy::too_many_lines,
    reason = "loads and elaborates a user specification project once with composite fingerprint and CAS"
)]
pub(crate) fn load_spec_engine_with_sandbox(
    spec_path: &Path,
    grammar_name: Option<&str>,
    sandbox: IdeSandbox,
    wasm_fuel: Option<u64>,
    wasm_max_memory_bytes: Option<usize>,
) -> Result<LoadedSpecEngine, CliError> {
    validate_ide_sandbox(sandbox)?;
    let is_manifest = spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"));

    let (
        core,
        mut ide_spec,
        spec_name,
        entry_path,
        spec_source,
        manifest_path_opt,
        manifest_bytes_opt,
        dep_manifests,
    ) = if is_manifest {
        let manifest_path = if spec_path.is_dir() {
            spec_path.join("kayo.toml")
        } else {
            spec_path.to_path_buf()
        };
        let manifest_bytes = fs::read(&manifest_path).map_err(|e| {
            CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
        })?;
        let loaded = Box::new(
            kayo_dsl::lang::project::load_project(&manifest_path).map_err(|e| {
                CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
            })?,
        );
        let name = if loaded.manifest.name.is_empty() {
            spec_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("spec")
                .to_owned()
        } else {
            loaded.manifest.name.clone()
        };
        let entry_path = loaded.manifest.entry_path();
        let entry_src = fs::read_to_string(&entry_path).ok();
        let ide = loaded.manifest.ide.clone();
        let deps = collect_dep_manifest_bytes(&loaded.manifest);
        (
            Arc::new(loaded.core),
            ide,
            name,
            entry_path,
            entry_src,
            Some(manifest_path),
            Some(manifest_bytes),
            deps,
        )
    } else {
        let (_, core) =
            load_and_elaborate_with_overrides(spec_path, &BTreeMap::new()).map_err(|e| {
                CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
            })?;
        let name = spec_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("spec")
            .to_owned();
        let src = fs::read_to_string(spec_path).ok();
        (
            Arc::new(core),
            None,
            name,
            spec_path.to_path_buf(),
            src,
            None,
            None,
            BTreeMap::new(),
        )
    };

    let selected_grammar = select_spec_grammar(&core, ide_spec.as_ref(), grammar_name, spec_path)?;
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
        &entry_path,
        manifest_path_opt,
        manifest_bytes_opt.as_deref(),
        &dep_manifests,
        selected_grammar.as_ref().map(|g| g.name.as_str()),
    )?;

    let semantic = build_ide_semantic_provider(
        Arc::clone(&core),
        ide_spec,
        spec_name,
        sandbox,
        wasm_fuel,
        wasm_max_memory_bytes,
    )?;
    let mut verify_provider =
        CachedVerifyOverlayProvider::new(Arc::clone(&core)).with_entry_path(entry_path);
    if let Some(src) = spec_source {
        verify_provider = verify_provider.with_spec_source(src);
    }
    if let Some(cache) = open_default_artifact_cache() {
        verify_provider = verify_provider.with_cache(cache);
    }
    let verify = Arc::new(verify_provider);
    let verify_dyn: Arc<dyn IdeVerifyOverlayProvider> =
        Arc::clone(&verify) as Arc<dyn IdeVerifyOverlayProvider>;

    let engine = GenericDslEngine::with_providers(selected_grammar, Some(semantic), Some(verify_dyn));
    Ok(LoadedSpecEngine {
        core,
        engine,
        verify,
        fingerprint,
        extensions,
    })
}

fn collect_dep_manifest_bytes(root: &KayoManifest) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut stack = vec![root.clone()];
    while let Some(manifest) = stack.pop() {
        for dep_name in manifest.dependencies.keys() {
            let Some(dep_dir) = manifest.dependency_dir(dep_name) else {
                continue;
            };
            let dep_manifest = dep_dir.join("kayo.toml");
            let canon = fs::canonicalize(&dep_manifest).unwrap_or_else(|_| dep_manifest.clone());
            if !visited.insert(canon) {
                continue;
            }
            if let Ok(bytes) = fs::read(&dep_manifest) {
                out.insert(dep_manifest.clone(), bytes);
                if let Ok(child) = KayoManifest::load(&dep_manifest) {
                    stack.push(child);
                }
            }
        }
    }
    out
}

fn hash_framed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

fn build_spec_fingerprint(
    core: &CoreProgram,
    entry_path: &Path,
    manifest_path: Option<PathBuf>,
    manifest_bytes: Option<&[u8]>,
    dep_manifests: &BTreeMap<PathBuf, Vec<u8>>,
    selected_grammar: Option<&str>,
) -> Result<SpecFingerprint, CliError> {
    let (_, sources) = ModuleSources::load(entry_path).map_err(|e| {
        CliError::InvalidArgument(format!("spec `{}`: {e}", entry_path.display()))
    })?;
    let sources_digest = sources.digest(&BTreeMap::new());
    let pinned = sources.pinned(&BTreeMap::new());
    let mut module_files = BTreeMap::new();
    for (path, text) in pinned {
        // Skip virtual `<embedded>/...` stdlib modules that live in binary memory rather than on disk.
        if path.is_file() {
            module_files.insert(path, *blake3::hash(text.as_bytes()).as_bytes());
        }
    }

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

    Ok(SpecFingerprint {
        spec_digest,
        world1_digest: core.compute_world1_digest(),
        manifest_path,
        manifest_hash,
        dep_manifests: dep_manifest_hashes,
        module_files,
    })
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
            let use_uri = r.use_uri.as_deref().unwrap_or(uri);
            if ref_def.is_none() {
                ref_def = engine.goto_definition(use_uri, r.use_range.start_line, r.use_range.start_col);
            }
            references.extend(engine.references(
                use_uri,
                r.use_range.start_line,
                r.use_range.start_col,
                true,
            ));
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

fn render_capabilities(caps: &IdeCapabilities, json_output: bool) -> Result<String, CliError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(caps)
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
}
