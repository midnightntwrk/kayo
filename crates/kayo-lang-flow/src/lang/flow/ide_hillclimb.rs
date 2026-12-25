#![forbid(unsafe_code)]
//! Self-hillclimbing algebraic invariant suite for automatically generated Kayo language servers.

use std::collections::BTreeMap;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex, OnceLock};

use serde::{Deserialize, Serialize};

use crate::lang::core_ir::{CoreGrammar, CoreProgram};
use crate::lang::cst::{
    cst_tree_from_green, extract_resilient_source_view, parse_grammar_cst_resilient, unparse_cst,
};
use crate::lang::ide::{
    CancelToken, GenericDslEngine, IdeHover, IdeProviderError, IdeSemanticOutput,
    IdeSemanticProvider, IdeSymbol, LineIndex,
};
use crate::lang::ide_native::NativeIdeProvider;
use crate::lang::ide_provider::CoreEvalIdeProvider;
#[cfg(feature = "wasm-hooks")]
use crate::lang::ide_wasm::WasmComponentIdeProvider;
use crate::lang::manifest::IdeManifestSpec;
use crate::lang::project::LoadedProject;

/// Which algebraic LSP invariant failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IdeInvariantKind {
    /// Multi-step incremental `update_document` sequence diverged from a fresh engine.
    IncrementalEquivalence,
    /// A UTF-8 char-boundary prefix panicked or failed lossless CST byte roundtrip.
    Utf8PrefixLossless,
    /// `CoreEvalIdeProvider`, `NativeIdeProvider`, or `WasmComponentIdeProvider` disagreed.
    ProviderParity,
    /// Injecting a syntax error broke CPCT+ diagnostics or healthy sibling recoverability.
    HealthySiblingMonotonicity,
}

impl fmt::Display for IdeInvariantKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IncrementalEquivalence => f.write_str("incremental_equivalence"),
            Self::Utf8PrefixLossless => f.write_str("utf8_prefix_lossless"),
            Self::ProviderParity => f.write_str("provider_parity"),
            Self::HealthySiblingMonotonicity => f.write_str("healthy_sibling_monotonicity"),
        }
    }
}

/// One target document input fed to [`verify_ide_invariants`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeCorpusInput {
    /// Document URI (e.g. `"file:///sample.toy"`).
    pub uri: String,
    /// Primary corpus source text.
    pub text: String,
    /// Optional explicit edit sequence replayed before checking final equivalence.
    #[serde(default)]
    pub edit_sequence: Vec<String>,
    /// Optional 1-based `(line, col)` hover probe positions.
    #[serde(default)]
    pub hover_points: Vec<(u32, u32)>,
    /// Optional explicit multi-item buffers with a syntax error injected into one item.
    #[serde(default)]
    pub broken_sibling_variants: Vec<String>,
}

impl IdeCorpusInput {
    /// Creates a corpus input with default synthesized edit sequences and probes.
    #[must_use]
    pub fn new(uri: impl Into<String>, text: impl Into<String>) -> Self {
        Self {
            uri: uri.into(),
            text: text.into(),
            edit_sequence: Vec::new(),
            hover_points: Vec::new(),
            broken_sibling_variants: Vec::new(),
        }
    }

    /// Attaches an explicit multi-step edit sequence for incremental-equivalence checking.
    #[must_use]
    pub fn with_edits(mut self, edits: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.edit_sequence = edits.into_iter().map(Into::into).collect();
        self
    }

    /// Attaches explicit 1-based `(line, col)` hover probe coordinates.
    #[must_use]
    pub fn with_hover_points(mut self, points: impl IntoIterator<Item = (u32, u32)>) -> Self {
        self.hover_points = points.into_iter().collect();
        self
    }

    /// Attaches explicit syntax-error-injected multi-item buffers for monotonicity checking.
    #[must_use]
    pub fn with_broken_variants(
        mut self,
        variants: impl IntoIterator<Item = impl Into<String>>,
    ) -> Self {
        self.broken_sibling_variants = variants.into_iter().map(Into::into).collect();
        self
    }
}

/// Configuration selecting which algebraic IDE invariants [`verify_ide_invariants`] executes.
#[expect(
    clippy::struct_excessive_bools,
    reason = "explicit per-invariant toggles for the algebraic IDE verification runner"
)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeInvariantConfig {
    /// Verify incremental `update_document` replay equals fresh from-scratch analysis.
    pub check_incremental: bool,
    /// Verify every UTF-8 char-boundary prefix parses without panics and roundtrips losslessly.
    pub check_utf8_prefixes: bool,
    /// Verify `CoreEvalIdeProvider == NativeIdeProvider` (and `== WasmComponentIdeProvider`).
    pub check_provider_parity: bool,
    /// Verify syntax errors in one item preserve CPCT+ diagnostics and healthy siblings.
    pub check_healthy_sibling: bool,
    /// Include `WasmComponentIdeProvider` in provider parity when built with `wasm-hooks`.
    pub check_wasm_leg: bool,
    /// Optional byte ceiling for prefix sweeps (`None` sweeps `0..=src.len()`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_prefix_bytes: Option<usize>,
}

impl Default for IdeInvariantConfig {
    fn default() -> Self {
        Self {
            check_incremental: true,
            check_utf8_prefixes: true,
            check_provider_parity: true,
            check_healthy_sibling: true,
            check_wasm_leg: cfg!(feature = "wasm-hooks"),
            max_prefix_bytes: None,
        }
    }
}

/// Single algebraic invariant violation recorded by [`verify_ide_invariants`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeInvariantViolation {
    /// Which invariant failed.
    pub invariant: IdeInvariantKind,
    /// Document URI (or `"<workspace>"` for cross-document checks).
    pub uri: String,
    /// Step, prefix offset, or leg pair identifying where the failure occurred.
    pub step: String,
    /// Human-readable failure summary.
    pub message: String,
    /// Optional serialized expected value.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected: Option<String>,
    /// Optional serialized actual value.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actual: Option<String>,
}

/// Summary report produced by [`verify_ide_invariants`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeInvariantReport {
    /// Specification package or module name.
    pub spec_name: String,
    /// Active target grammar name, if grammar-backed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub grammar_name: Option<String>,
    /// Number of corpus inputs checked.
    pub cases_checked: usize,
    /// Number of UTF-8 char-boundary prefixes verified.
    pub prefixes_checked: usize,
    /// Number of incremental edit steps compared against fresh engines.
    pub edit_steps_checked: usize,
    /// Number of cross-leg provider comparisons executed where the candidate leg ran natively or in Wasm.
    pub parity_checks: usize,
    /// Number of parity checks where `NativeIdeProvider` actually executed natively.
    #[serde(default)]
    pub native_executed: usize,
    /// Number of parity checks where `WasmComponentIdeProvider` actually executed inside Wasmtime.
    #[serde(default)]
    pub wasm_executed: usize,
    /// Number of healthy-sibling error-injection checks executed.
    pub sibling_checks: usize,
    /// Whether the WebAssembly Component provider leg actually executed in Wasm during this verification pass.
    pub wasm_leg_checked: bool,
    /// All invariant violations observed (empty means 100% pass).
    pub violations: Vec<IdeInvariantViolation>,
}

impl IdeInvariantReport {
    /// Returns `true` iff zero invariant violations were found.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.violations.is_empty()
    }

    /// Returns the total number of recorded violations.
    #[must_use]
    pub const fn violation_count(&self) -> usize {
        self.violations.len()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ProviderCacheKey {
    world1_digest: String,
    queries_digest: [u8; 32],
    spec_name: String,
    grammar: Option<String>,
    extensions: Vec<String>,
    diag: Option<String>,
    symbols: Option<String>,
    refs: Option<String>,
    hover: Option<String>,
}

fn compute_queries_digest(core: &CoreProgram) -> [u8; 32] {
    let mut queries: Vec<_> = core.queries.iter().collect();
    queries.sort_by(|a, b| a.name.cmp(&b.name));
    let mut hasher = blake3::Hasher::new();
    kayo_cas_core::update_len_prefixed(&mut hasher, b"kayo-ide-hillclimb-queries/1");
    for q in queries {
        let bytes = serde_json::to_vec(q).unwrap_or_else(|_| format!("{q:?}").into_bytes());
        kayo_cas_core::update_len_prefixed(&mut hasher, &bytes);
    }
    *hasher.finalize().as_bytes()
}

#[derive(Clone)]
struct CachedSpecProviders {
    grammar: Option<CoreGrammar>,
    core_eval: Arc<CoreEvalIdeProvider>,
    native: Arc<NativeIdeProvider>,
    #[cfg(feature = "wasm-hooks")]
    wasm: Arc<WasmComponentIdeProvider>,
}

static SPEC_PROVIDER_CACHE: OnceLock<Mutex<BTreeMap<ProviderCacheKey, CachedSpecProviders>>> =
    OnceLock::new();

fn cached_providers_for(
    core: &Arc<CoreProgram>,
    ide: Option<&IdeManifestSpec>,
    spec_name: &str,
) -> CachedSpecProviders {
    let ide_spec = ide.cloned().unwrap_or_default();
    let key = ProviderCacheKey {
        world1_digest: core.compute_world1_digest(),
        queries_digest: compute_queries_digest(core),
        spec_name: spec_name.to_owned(),
        grammar: ide_spec.grammar.clone(),
        extensions: ide_spec.extensions.clone(),
        diag: ide_spec.diag.clone(),
        symbols: ide_spec.symbols.clone(),
        refs: ide_spec.refs.clone(),
        hover: ide_spec.hover.clone(),
    };
    let cache = SPEC_PROVIDER_CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    {
        let guard = cache
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(hit) = guard.get(&key) {
            return hit.clone();
        }
    }

    let grammar = resolve_active_grammar(core, ide);
    let ide_opt = ide.cloned();
    let core_eval = Arc::new(CoreEvalIdeProvider::new(
        Arc::clone(core),
        ide_opt.clone(),
        spec_name.to_owned(),
    ));
    let native = Arc::new(NativeIdeProvider::new(
        Arc::clone(core),
        ide_opt.clone(),
        spec_name.to_owned(),
    ));
    #[cfg(feature = "wasm-hooks")]
    let wasm = Arc::new(WasmComponentIdeProvider::new(
        Arc::clone(core),
        ide_opt,
        spec_name.to_owned(),
    ));

    let bundle = CachedSpecProviders {
        grammar,
        core_eval,
        native,
        #[cfg(feature = "wasm-hooks")]
        wasm,
    };

    let mut guard = cache
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    guard.entry(key).or_insert_with(|| bundle.clone()).clone()
}

fn resolve_active_grammar(core: &CoreProgram, ide: Option<&IdeManifestSpec>) -> Option<CoreGrammar> {
    let name = ide?.grammar.as_deref()?.trim();
    if name.is_empty() {
        return None;
    }
    if let Some(found) = core.grammars.iter().find(|g| g.name == name) {
        return Some(found.clone());
    }
    core.grammars
        .iter()
        .find(|g| core.decl_modules.source_name(&g.name) == name)
        .cloned()
}

/// Verifies all configured algebraic IDE invariants for a loaded [`LoadedProject`].
#[must_use]
pub fn verify_project_ide_invariants(
    project: &LoadedProject,
    corpus: &[IdeCorpusInput],
    config: &IdeInvariantConfig,
) -> IdeInvariantReport {
    let core = Arc::new(project.core.clone());
    verify_ide_invariants(
        &core,
        project.manifest.ide.as_ref(),
        &project.manifest.name,
        corpus,
        config,
    )
}

/// Runs the V1 algebraic LSP invariant suite over `(core, ide)` and `corpus`, caching providers
/// once per specification so repeated invocations stay fast and memory-light.
#[must_use]
pub fn verify_ide_invariants(
    core: &Arc<CoreProgram>,
    ide: Option<&IdeManifestSpec>,
    spec_name: &str,
    corpus: &[IdeCorpusInput],
    config: &IdeInvariantConfig,
) -> IdeInvariantReport {
    let providers = cached_providers_for(core, ide, spec_name);
    let mut report = IdeInvariantReport {
        spec_name: spec_name.to_owned(),
        grammar_name: providers.grammar.as_ref().map(|g| g.name.clone()),
        cases_checked: corpus.len(),
        prefixes_checked: 0,
        edit_steps_checked: 0,
        parity_checks: 0,
        native_executed: 0,
        wasm_executed: 0,
        sibling_checks: 0,
        wasm_leg_checked: false,
        violations: Vec::new(),
    };

    if config.check_incremental {
        check_incremental_equivalence(&providers, corpus, &mut report);
    }
    if config.check_utf8_prefixes {
        check_utf8_prefix_roundtrip(&providers, corpus, config.max_prefix_bytes, &mut report);
    }
    if config.check_provider_parity {
        check_provider_parity(&providers, corpus, config.check_wasm_leg, &mut report);
    }
    if config.check_healthy_sibling {
        check_healthy_sibling_monotonicity(&providers, corpus, &mut report);
    }

    report
}

fn new_engine_with_core_eval(providers: &CachedSpecProviders) -> GenericDslEngine {
    let sem: Arc<dyn IdeSemanticProvider> =
        Arc::clone(&providers.core_eval) as Arc<dyn IdeSemanticProvider>;
    GenericDslEngine::with_providers(providers.grammar.clone(), Some(sem), None)
}

fn to_json_bytes<T: Serialize>(value: &T) -> Vec<u8> {
    serde_json::to_vec(value).unwrap_or_default()
}

fn to_json_pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string(value).unwrap_or_else(|_| "<serialization-error>".to_owned())
}

fn floor_char_boundary(s: &str, idx: usize) -> usize {
    let mut i = idx.min(s.len());
    while i > 0 && !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn build_edit_sequence(input: &IdeCorpusInput) -> Vec<String> {
    let mut steps = Vec::new();
    if input.edit_sequence.is_empty() {
        steps.push(String::new());
        let third = floor_char_boundary(&input.text, input.text.len() / 3);
        let two_thirds = floor_char_boundary(&input.text, (input.text.len() * 2) / 3);
        if third > 0 && third < input.text.len() {
            steps.push(input.text[..third].to_owned());
        }
        if two_thirds > third && two_thirds < input.text.len() {
            steps.push(input.text[..two_thirds].to_owned());
        }
        steps.push(input.text.clone());
    } else {
        steps.extend(input.edit_sequence.iter().cloned());
        if steps.last().map(String::as_str) != Some(input.text.as_str()) {
            steps.push(input.text.clone());
        }
    }

    let mutated = if input.text.is_empty() {
        "@@@".to_owned()
    } else {
        format!("{}\n@@@", input.text)
    };
    steps.push(mutated);
    steps.push(input.text.clone());
    steps
}

fn probe_positions(
    text: &str,
    explicit: &[(u32, u32)],
    symbols: &[IdeSymbol],
) -> Vec<(u32, u32)> {
    let mut points = Vec::new();
    for &pt in explicit {
        if !points.contains(&pt) {
            points.push(pt);
        }
    }
    let idx = LineIndex::new(text);
    let line_count = u32::try_from(idx.line_count()).unwrap_or(1).max(1);
    for pt in [
        (1, 1),
        (line_count.div_ceil(2), 1),
        (line_count, 1),
    ] {
        if !points.contains(&pt) {
            points.push(pt);
        }
    }
    for sym in symbols.iter().take(4) {
        let pt = (sym.selection_range.start_line, sym.selection_range.start_col);
        if !points.contains(&pt) {
            points.push(pt);
        }
    }
    points
}

fn compare_engine_outputs_for_uri(
    inc: &GenericDslEngine,
    fresh: &GenericDslEngine,
    uri: &str,
    step_label: &str,
    text: &str,
    explicit_hovers: &[(u32, u32)],
    report: &mut IdeInvariantReport,
) {
    let inc_diags = inc.diagnostics(uri);
    let fresh_diags = fresh.diagnostics(uri);
    if to_json_bytes(&inc_diags) != to_json_bytes(&fresh_diags) {
        report.violations.push(IdeInvariantViolation {
            invariant: IdeInvariantKind::IncrementalEquivalence,
            uri: uri.to_owned(),
            step: step_label.to_owned(),
            message: "incremental diagnostics differ from fresh engine".to_owned(),
            expected: Some(to_json_pretty(&fresh_diags)),
            actual: Some(to_json_pretty(&inc_diags)),
        });
    }

    let inc_syms = inc.document_symbols(uri);
    let fresh_syms = fresh.document_symbols(uri);
    if to_json_bytes(&inc_syms) != to_json_bytes(&fresh_syms) {
        report.violations.push(IdeInvariantViolation {
            invariant: IdeInvariantKind::IncrementalEquivalence,
            uri: uri.to_owned(),
            step: step_label.to_owned(),
            message: "incremental symbols differ from fresh engine".to_owned(),
            expected: Some(to_json_pretty(&fresh_syms)),
            actual: Some(to_json_pretty(&inc_syms)),
        });
    }

    let inc_refs = &inc.snapshot().refs;
    let fresh_refs = &fresh.snapshot().refs;
    if to_json_bytes(inc_refs) != to_json_bytes(fresh_refs) {
        report.violations.push(IdeInvariantViolation {
            invariant: IdeInvariantKind::IncrementalEquivalence,
            uri: uri.to_owned(),
            step: step_label.to_owned(),
            message: "incremental refs differ from fresh engine".to_owned(),
            expected: Some(to_json_pretty(fresh_refs)),
            actual: Some(to_json_pretty(inc_refs)),
        });
    }

    for (line, col) in probe_positions(text, explicit_hovers, &fresh_syms) {
        let inc_hover: Option<IdeHover> = inc.hover(uri, line, col);
        let fresh_hover: Option<IdeHover> = fresh.hover(uri, line, col);
        if to_json_bytes(&inc_hover) != to_json_bytes(&fresh_hover) {
            report.violations.push(IdeInvariantViolation {
                invariant: IdeInvariantKind::IncrementalEquivalence,
                uri: uri.to_owned(),
                step: format!("{step_label} hover({line}:{col})"),
                message: "incremental hover differs from fresh engine".to_owned(),
                expected: Some(to_json_pretty(&fresh_hover)),
                actual: Some(to_json_pretty(&inc_hover)),
            });
        }
    }
}

fn check_incremental_equivalence(
    providers: &CachedSpecProviders,
    corpus: &[IdeCorpusInput],
    report: &mut IdeInvariantReport,
) {
    for input in corpus {
        let steps = build_edit_sequence(input);
        let mut inc_engine = new_engine_with_core_eval(providers);

        for (step_idx, step_text) in steps.iter().enumerate() {
            report.edit_steps_checked += 1;
            let _ = inc_engine.update_document(&input.uri, step_text.clone());

            let mut fresh_engine = new_engine_with_core_eval(providers);
            let _ = fresh_engine.update_document(&input.uri, step_text.clone());

            compare_engine_outputs_for_uri(
                &inc_engine,
                &fresh_engine,
                &input.uri,
                &format!("edit[{step_idx}]"),
                step_text,
                &input.hover_points,
                report,
            );
        }

        report.edit_steps_checked += 1;
        inc_engine.close_document(&input.uri);
        let _ = inc_engine.update_document(&input.uri, input.text.clone());
        let mut fresh_engine = new_engine_with_core_eval(providers);
        let _ = fresh_engine.update_document(&input.uri, input.text.clone());
        compare_engine_outputs_for_uri(
            &inc_engine,
            &fresh_engine,
            &input.uri,
            "close-reopen",
            &input.text,
            &input.hover_points,
            report,
        );
    }

    if corpus.len() > 1 {
        let mut inc_ws = new_engine_with_core_eval(providers);
        for input in corpus {
            let _ = inc_ws.update_document(&input.uri, String::new());
        }
        for input in corpus {
            let _ = inc_ws.update_document(&input.uri, input.text.clone());
        }
        let first = &corpus[0];
        let _ = inc_ws.update_document(&first.uri, "@@@".to_owned());
        let _ = inc_ws.update_document(&first.uri, first.text.clone());

        let mut fresh_ws = new_engine_with_core_eval(providers);
        for input in corpus {
            let _ = fresh_ws.update_document(&input.uri, input.text.clone());
        }

        for input in corpus {
            report.edit_steps_checked += 1;
            compare_engine_outputs_for_uri(
                &inc_ws,
                &fresh_ws,
                &input.uri,
                "multi-doc-restore",
                &input.text,
                &input.hover_points,
                report,
            );
        }
    }
}

fn utf8_prefix_offsets(src: &str, max_bytes: Option<usize>) -> Vec<usize> {
    let limit = max_bytes.map_or(src.len(), |cap| cap.min(src.len()));
    let mut offsets: Vec<usize> = src
        .char_indices()
        .map(|(i, _)| i)
        .filter(|&i| i <= limit)
        .collect();
    if limit == src.len() {
        offsets.push(src.len());
    } else if src.is_char_boundary(limit) && offsets.last().copied() != Some(limit) {
        offsets.push(limit);
    }
    offsets
}

fn panic_payload_message(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<&str>()
        .map(|s| (*s).to_owned())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "<non-string panic payload>".to_owned())
}

fn check_utf8_prefix_roundtrip(
    providers: &CachedSpecProviders,
    corpus: &[IdeCorpusInput],
    max_prefix_bytes: Option<usize>,
    report: &mut IdeInvariantReport,
) {
    for input in corpus {
        let mut engine = new_engine_with_core_eval(providers);
        for end in utf8_prefix_offsets(&input.text, max_prefix_bytes) {
            let prefix = &input.text[..end];
            report.prefixes_checked += 1;
            let step = format!("prefix[byte={end}]");

            let outcome = catch_unwind(AssertUnwindSafe(|| -> Vec<String> {
                let mut errs = Vec::new();
                if let Some(grammar) = &providers.grammar {
                    let parsed = parse_grammar_cst_resilient(grammar, prefix);
                    let arena_text = parsed.arena.full_text();
                    if arena_text != prefix {
                        errs.push(format!(
                            "lossless SyntaxArena roundtrip mismatch: len {} != {}",
                            arena_text.len(),
                            prefix.len()
                        ));
                    }
                    if parsed.is_ok()
                        && let Some(cst_tree) = cst_tree_from_green(grammar, prefix)
                    {
                        let unparsed = unparse_cst(&cst_tree);
                        if unparsed != prefix {
                            errs.push(format!(
                                "unparse_cst mismatch on clean prefix: len {} != {}",
                                unparsed.len(),
                                prefix.len()
                            ));
                        }
                    }
                    let view = extract_resilient_source_view(grammar, prefix);
                    if parsed.is_ok() {
                        if view.repaired_source.as_deref() != Some(prefix) {
                            errs.push(
                                "clean prefix repaired_source did not match verbatim prefix"
                                    .to_owned(),
                            );
                        }
                        if !view.parse_diagnostics.is_empty() {
                            errs.push("clean prefix emitted unexpected parse diagnostics".to_owned());
                        }
                    } else if view.parse_diagnostics.is_empty() {
                        errs.push("broken prefix dropped parse diagnostics in resilient view".to_owned());
                    }
                }
                let _ = engine.update_document(&input.uri, prefix.to_owned());
                if engine.source_text(&input.uri) != Some(prefix) {
                    errs.push("GenericDslEngine source_text did not match prefix".to_owned());
                }
                errs
            }));

            match outcome {
                Ok(errs) => {
                    for msg in errs {
                        report.violations.push(IdeInvariantViolation {
                            invariant: IdeInvariantKind::Utf8PrefixLossless,
                            uri: input.uri.clone(),
                            step: step.clone(),
                            message: msg,
                            expected: Some(prefix.to_owned()),
                            actual: None,
                        });
                    }
                }
                Err(payload) => {
                    report.violations.push(IdeInvariantViolation {
                        invariant: IdeInvariantKind::Utf8PrefixLossless,
                        uri: input.uri.clone(),
                        step,
                        message: format!(
                            "panic while parsing/updating UTF-8 prefix: {}",
                            panic_payload_message(payload.as_ref())
                        ),
                        expected: Some("zero panics".to_owned()),
                        actual: Some(prefix.to_owned()),
                    });
                }
            }
        }
    }
}

fn compare_semantic_outputs(
    leg_name: &str,
    uri: &str,
    step: &str,
    reference: &Result<IdeSemanticOutput, IdeProviderError>,
    candidate: &Result<IdeSemanticOutput, IdeProviderError>,
    report: &mut IdeInvariantReport,
) {
    match (reference, candidate) {
        (
            Err(IdeProviderError::BudgetExceeded(_)),
            Err(IdeProviderError::BudgetExceeded(_)),
        ) => {}
        (Ok(expected), Ok(actual)) => {
            if actual.diagnostics != expected.diagnostics {
                report.violations.push(IdeInvariantViolation {
                    invariant: IdeInvariantKind::ProviderParity,
                    uri: uri.to_owned(),
                    step: format!("{leg_name} {step} diagnostics"),
                    message: format!("{leg_name} diagnostics diverged from CoreEvalIdeProvider"),
                    expected: Some(to_json_pretty(&expected.diagnostics)),
                    actual: Some(to_json_pretty(&actual.diagnostics)),
                });
            }
            if actual.symbols != expected.symbols {
                report.violations.push(IdeInvariantViolation {
                    invariant: IdeInvariantKind::ProviderParity,
                    uri: uri.to_owned(),
                    step: format!("{leg_name} {step} symbols"),
                    message: format!("{leg_name} symbols diverged from CoreEvalIdeProvider"),
                    expected: Some(to_json_pretty(&expected.symbols)),
                    actual: Some(to_json_pretty(&actual.symbols)),
                });
            }
            if actual.refs != expected.refs {
                report.violations.push(IdeInvariantViolation {
                    invariant: IdeInvariantKind::ProviderParity,
                    uri: uri.to_owned(),
                    step: format!("{leg_name} {step} refs"),
                    message: format!("{leg_name} refs diverged from CoreEvalIdeProvider"),
                    expected: Some(to_json_pretty(&expected.refs)),
                    actual: Some(to_json_pretty(&actual.refs)),
                });
            }
        }
        (Err(exp_err), Err(act_err))
            if exp_err == act_err && !matches!(exp_err, IdeProviderError::SoundnessFault(_)) => {}
        (expected, actual) => {
            let message = if matches!(expected, Err(IdeProviderError::BudgetExceeded(_)))
                || matches!(actual, Err(IdeProviderError::BudgetExceeded(_)))
            {
                format!(
                    "asymmetric budget exhaustion: {leg_name} diverged from CoreEvalIdeProvider"
                )
            } else {
                format!("{leg_name} outcome diverged from CoreEvalIdeProvider")
            };
            report.violations.push(IdeInvariantViolation {
                invariant: IdeInvariantKind::ProviderParity,
                uri: uri.to_owned(),
                step: format!("{leg_name} {step}"),
                message,
                expected: Some(format!("{expected:?}")),
                actual: Some(format!("{actual:?}")),
            });
        }
    }
}

fn compare_hover_outputs(
    leg_name: &str,
    uri: &str,
    line: u32,
    col: u32,
    reference: &Result<Option<IdeHover>, IdeProviderError>,
    candidate: &Result<Option<IdeHover>, IdeProviderError>,
    report: &mut IdeInvariantReport,
) {
    if matches!(
        (reference, candidate),
        (
            Err(IdeProviderError::BudgetExceeded(_)),
            Err(IdeProviderError::BudgetExceeded(_))
        )
    ) {
        return;
    }
    if reference != candidate || matches!(reference, Err(IdeProviderError::SoundnessFault(_))) {
        let message = if matches!(reference, Err(IdeProviderError::BudgetExceeded(_)))
            || matches!(candidate, Err(IdeProviderError::BudgetExceeded(_)))
        {
            format!(
                "asymmetric budget exhaustion: {leg_name} hover diverged from CoreEvalIdeProvider"
            )
        } else {
            format!("{leg_name} hover diverged from CoreEvalIdeProvider")
        };
        report.violations.push(IdeInvariantViolation {
            invariant: IdeInvariantKind::ProviderParity,
            uri: uri.to_owned(),
            step: format!("{leg_name} hover({line}:{col})"),
            message,
            expected: Some(format!("{reference:?}")),
            actual: Some(format!("{candidate:?}")),
        });
    }
}

fn run_parity_for_docs(
    providers: &CachedSpecProviders,
    docs: &BTreeMap<String, String>,
    focus: Option<&str>,
    step_label: &str,
    check_wasm: bool,
    report: &mut IdeInvariantReport,
) -> Vec<IdeSymbol> {
    let cancel = CancelToken::new();
    let uri_label = focus.unwrap_or("<workspace>");
    let core_res = providers.core_eval.analyze(docs, focus, &cancel);
    let native_before = providers.native.native_execution_count();
    let native_res = providers.native.analyze(docs, focus, &cancel);
    if providers.native.native_execution_count() > native_before {
        report.native_executed += 1;
        report.parity_checks += 1;
    }
    compare_semantic_outputs(
        "native",
        uri_label,
        step_label,
        &core_res,
        &native_res,
        report,
    );

    #[cfg(feature = "wasm-hooks")]
    if check_wasm {
        let wasm_before = providers.wasm.wasm_execution_count();
        let wasm_res = providers.wasm.analyze(docs, focus, &cancel);
        if providers.wasm.wasm_execution_count() > wasm_before {
            report.wasm_executed += 1;
            report.parity_checks += 1;
            report.wasm_leg_checked = true;
        }
        compare_semantic_outputs(
            "wasm",
            uri_label,
            step_label,
            &core_res,
            &wasm_res,
            report,
        );
    }
    #[cfg(not(feature = "wasm-hooks"))]
    let _ = check_wasm;

    core_res.map(|out| out.symbols).unwrap_or_default()
}

fn check_provider_parity(
    providers: &CachedSpecProviders,
    corpus: &[IdeCorpusInput],
    check_wasm_leg: bool,
    report: &mut IdeInvariantReport,
) {
    let core_caps = providers.core_eval.capabilities();
    let native_caps = providers.native.capabilities();
    if native_caps != core_caps {
        report.violations.push(IdeInvariantViolation {
            invariant: IdeInvariantKind::ProviderParity,
            uri: "<capabilities>".to_owned(),
            step: "native capabilities".to_owned(),
            message: "NativeIdeProvider capabilities diverged from CoreEvalIdeProvider".to_owned(),
            expected: Some(to_json_pretty(&core_caps)),
            actual: Some(to_json_pretty(&native_caps)),
        });
    }

    #[cfg(feature = "wasm-hooks")]
    if check_wasm_leg {
        let wasm_caps = providers.wasm.capabilities();
        if wasm_caps != core_caps {
            report.violations.push(IdeInvariantViolation {
                invariant: IdeInvariantKind::ProviderParity,
                uri: "<capabilities>".to_owned(),
                step: "wasm capabilities".to_owned(),
                message: "WasmComponentIdeProvider capabilities diverged from CoreEvalIdeProvider"
                    .to_owned(),
                expected: Some(to_json_pretty(&core_caps)),
                actual: Some(to_json_pretty(&wasm_caps)),
            });
        }
    }

    let cancel = CancelToken::new();
    for input in corpus {
        let single_docs = BTreeMap::from([(input.uri.clone(), input.text.clone())]);
        let core_symbols = run_parity_for_docs(
            providers,
            &single_docs,
            Some(&input.uri),
            "single-doc",
            check_wasm_leg,
            report,
        );

        if core_caps.has_hover {
            for (line, col) in probe_positions(&input.text, &input.hover_points, &core_symbols) {
                let core_h = providers
                    .core_eval
                    .hover(&single_docs, &input.uri, line, col, &cancel);
                let native_before = providers.native.native_execution_count();
                let native_h = providers
                    .native
                    .hover(&single_docs, &input.uri, line, col, &cancel);
                if providers.native.native_execution_count() > native_before {
                    report.native_executed += 1;
                    report.parity_checks += 1;
                }
                compare_hover_outputs("native", &input.uri, line, col, &core_h, &native_h, report);

                #[cfg(feature = "wasm-hooks")]
                if check_wasm_leg {
                    let wasm_before = providers.wasm.wasm_execution_count();
                    let wasm_h = providers
                        .wasm
                        .hover(&single_docs, &input.uri, line, col, &cancel);
                    if providers.wasm.wasm_execution_count() > wasm_before {
                        report.wasm_executed += 1;
                        report.parity_checks += 1;
                        report.wasm_leg_checked = true;
                    }
                    compare_hover_outputs("wasm", &input.uri, line, col, &core_h, &wasm_h, report);
                }
            }
        }
    }

    if corpus.len() > 1 {
        let all_docs: BTreeMap<String, String> = corpus
            .iter()
            .map(|c| (c.uri.clone(), c.text.clone()))
            .collect();
        let _ = run_parity_for_docs(
            providers,
            &all_docs,
            None,
            "workspace-all",
            check_wasm_leg,
            report,
        );
        for input in corpus {
            let _ = run_parity_for_docs(
                providers,
                &all_docs,
                Some(&input.uri),
                "workspace-focus",
                check_wasm_leg,
                report,
            );
        }
    }
}

fn synthesize_broken_sibling_variants(grammar: &CoreGrammar, src: &str) -> Vec<String> {
    let lines: Vec<&str> = src.lines().collect();
    let non_empty: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| {
            let trimmed = line.trim();
            !trimmed.is_empty() && !trimmed.starts_with("//")
        })
        .map(|(i, _)| i)
        .collect();
    if non_empty.len() < 2 {
        return Vec::new();
    }
    let target_line = if non_empty.len() >= 3 {
        non_empty[non_empty.len() / 2]
    } else {
        non_empty[0]
    };

    let mut out = Vec::new();
    let orig = lines[target_line];

    let cut = floor_char_boundary(orig, (orig.len() / 2).max(1));
    if cut < orig.len() {
        let mut broken_lines = lines.clone();
        broken_lines[target_line] = &orig[..cut];
        let candidate = format!("{}\n", broken_lines.join("\n"));
        if !parse_grammar_cst_resilient(grammar, &candidate).is_ok() {
            out.push(candidate);
        }
    }

    let injected_line = format!("{orig} @@@");
    let mut broken_lines: Vec<String> = lines.iter().map(|&l| l.to_owned()).collect();
    broken_lines[target_line] = injected_line;
    let candidate = format!("{}\n", broken_lines.join("\n"));
    if !parse_grammar_cst_resilient(grammar, &candidate).is_ok() && !out.contains(&candidate) {
        out.push(candidate);
    }

    out
}

fn unchanged_baseline_line_map(clean: &str, broken: &str) -> BTreeMap<u32, u32> {
    let clean_lines: Vec<&str> = clean.lines().collect();
    let broken_lines: Vec<&str> = broken.lines().collect();
    let n = clean_lines.len();
    let m = broken_lines.len();
    let mut line_map = BTreeMap::new();
    if n == 0 || m == 0 {
        return line_map;
    }
    if n.saturating_mul(m) > 250_000 {
        let prefix = clean_lines
            .iter()
            .zip(&broken_lines)
            .take_while(|(a, b)| a == b)
            .count();
        let suffix = clean_lines[prefix..]
            .iter()
            .rev()
            .zip(broken_lines[prefix..].iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        for idx in 0..prefix {
            if let Ok(line) = u32::try_from(idx + 1) {
                line_map.insert(line, line);
            }
        }
        for offset in 0..suffix {
            if let (Ok(c_line), Ok(b_line)) = (
                u32::try_from(n - suffix + offset + 1),
                u32::try_from(m - suffix + offset + 1),
            ) {
                line_map.insert(c_line, b_line);
            }
        }
        return line_map;
    }
    let mut dp = vec![vec![0_u32; m + 1]; n + 1];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            dp[i][j] = if clean_lines[i] == broken_lines[j] {
                dp[i + 1][j + 1] + 1
            } else {
                dp[i + 1][j].max(dp[i][j + 1])
            };
        }
    }
    let (mut i, mut j) = (0, 0);
    while i < n && j < m {
        if clean_lines[i] == broken_lines[j] {
            if let (Ok(c_line), Ok(b_line)) = (u32::try_from(i + 1), u32::try_from(j + 1)) {
                line_map.insert(c_line, b_line);
            }
            i += 1;
            j += 1;
        } else if dp[i + 1][j] >= dp[i][j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    line_map
}

fn check_preserved_healthy_siblings(
    baseline_symbols: &[IdeSymbol],
    clean: &str,
    broken: &str,
    actual_symbols: &[IdeSymbol],
    has_repaired_source: bool,
) -> Vec<String> {
    let line_map = unchanged_baseline_line_map(clean, broken);
    let healthy_baseline: Vec<(&IdeSymbol, u32, u32)> = baseline_symbols
        .iter()
        .filter_map(|sym| {
            if sym.range.start_line == 0 || sym.range.end_line < sym.range.start_line {
                return None;
            }
            if !(sym.range.start_line..=sym.range.end_line)
                .all(|line| line_map.contains_key(&line))
            {
                return None;
            }
            let mapped_start = *line_map.get(&sym.range.start_line)?;
            let mapped_end = *line_map.get(&sym.range.end_line)?;
            Some((sym, mapped_start, mapped_end))
        })
        .collect();

    if healthy_baseline.is_empty() {
        return Vec::new();
    }

    let is_cst_fallback = !has_repaired_source
        && !actual_symbols.is_empty()
        && actual_symbols.iter().all(|s| s.kind == "nonterminal");

    let mut errs = Vec::new();
    if is_cst_fallback {
        for (sym, mapped_start, mapped_end) in healthy_baseline {
            let covered = actual_symbols.iter().any(|actual| {
                actual.range.start_line == mapped_start && actual.range.end_line == mapped_end
            });
            if !covered {
                errs.push(format!(
                    "healthy sibling `{}` ({}) at mapped lines {}..={} was lost in CST fallback symbols",
                    sym.name, sym.kind, mapped_start, mapped_end
                ));
            }
        }
        return errs;
    }

    let mut expected_counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    for (sym, _, _) in healthy_baseline {
        *expected_counts
            .entry((sym.name.as_str(), sym.kind.as_str()))
            .or_insert(0) += 1;
    }
    let mut actual_counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    for sym in actual_symbols {
        *actual_counts
            .entry((sym.name.as_str(), sym.kind.as_str()))
            .or_insert(0) += 1;
    }
    for ((name, kind), needed) in expected_counts {
        let got = actual_counts.get(&(name, kind)).copied().unwrap_or(0);
        if got < needed {
            errs.push(format!(
                "healthy sibling symbol `{name}` ({kind}) outside mutated lines was lost (expected >= {needed}, got {got})"
            ));
        }
    }
    errs
}

fn check_grammar_sibling_monotonicity(
    providers: &CachedSpecProviders,
    grammar: &CoreGrammar,
    corpus: &[IdeCorpusInput],
    report: &mut IdeInvariantReport,
) {
    for input in corpus {
        let variants = if input.broken_sibling_variants.is_empty() {
            synthesize_broken_sibling_variants(grammar, &input.text)
        } else {
            input.broken_sibling_variants.clone()
        };
        if variants.is_empty() {
            continue;
        }

        let mut base_engine = new_engine_with_core_eval(providers);
        let _ = base_engine.update_document(&input.uri, input.text.clone());
        let baseline_symbols = base_engine.document_symbols(&input.uri);

        for (idx, broken) in variants.iter().enumerate() {
            report.sibling_checks += 1;
            let step = format!("broken-sibling[{idx}]");
            let outcome = catch_unwind(AssertUnwindSafe(|| -> Vec<String> {
                let mut errs = Vec::new();
                let parsed = parse_grammar_cst_resilient(grammar, broken);
                if parsed.arena.full_text() != *broken {
                    errs.push("broken sibling CST roundtrip was not lossless".to_owned());
                }
                if parsed.is_ok() || parsed.diagnostics.is_empty() {
                    errs.push("injected syntax error was not reported by resilient CST parser".to_owned());
                }
                let view = extract_resilient_source_view(grammar, broken);
                if view.parse_diagnostics.is_empty() {
                    errs.push("extract_resilient_source_view dropped CPCT+ parse diagnostics".to_owned());
                }

                let mut engine = new_engine_with_core_eval(providers);
                let diags = engine.update_document(&input.uri, broken.clone());
                if diags.is_empty() {
                    errs.push("GenericDslEngine silently dropped all diagnostics on broken sibling".to_owned());
                }
                if !diags
                    .iter()
                    .any(|d| d.code.as_deref() == Some("cpct-recovery"))
                {
                    errs.push("GenericDslEngine omitted `cpct-recovery` diagnostic".to_owned());
                }
                let syms = engine.document_symbols(&input.uri);
                let recoverable = view.repaired_source.is_some()
                    || !view.healthy_slices.is_empty()
                    || !syms.is_empty();
                if !recoverable {
                    errs.push(
                        "no healthy sibling items were recoverable via repaired_source, healthy_slices, or symbols"
                            .to_owned(),
                    );
                }
                if baseline_symbols.len() >= 2 && syms.is_empty() {
                    errs.push(
                        "multi-item buffer lost all outline symbols after single-item syntax error"
                            .to_owned(),
                    );
                }
                errs.extend(check_preserved_healthy_siblings(
                    &baseline_symbols,
                    &input.text,
                    broken,
                    &syms,
                    view.repaired_source.is_some(),
                ));
                errs
            }));

            match outcome {
                Ok(errs) => {
                    for msg in errs {
                        report.violations.push(IdeInvariantViolation {
                            invariant: IdeInvariantKind::HealthySiblingMonotonicity,
                            uri: input.uri.clone(),
                            step: step.clone(),
                            message: msg,
                            expected: Some("CPCT+ diagnostics + recoverable healthy siblings".to_owned()),
                            actual: Some(broken.clone()),
                        });
                    }
                }
                Err(payload) => {
                    report.violations.push(IdeInvariantViolation {
                        invariant: IdeInvariantKind::HealthySiblingMonotonicity,
                        uri: input.uri.clone(),
                        step,
                        message: format!(
                            "panic on broken sibling input: {}",
                            panic_payload_message(payload.as_ref())
                        ),
                        expected: Some("zero panics".to_owned()),
                        actual: Some(broken.clone()),
                    });
                }
            }
        }
    }
}

fn check_grammarless_sibling_monotonicity(
    providers: &CachedSpecProviders,
    corpus: &[IdeCorpusInput],
    report: &mut IdeInvariantReport,
) {
    if corpus.is_empty() {
        return;
    }
    let mut base_engine = new_engine_with_core_eval(providers);
    for input in corpus {
        let _ = base_engine.update_document(&input.uri, input.text.clone());
    }
    let baseline: BTreeMap<String, (Vec<u8>, Vec<u8>)> = corpus
        .iter()
        .map(|c| {
            (
                c.uri.clone(),
                (
                    to_json_bytes(&base_engine.diagnostics(&c.uri)),
                    to_json_bytes(&base_engine.document_symbols(&c.uri)),
                ),
            )
        })
        .collect();

    for (idx, target) in corpus.iter().enumerate() {
        let variants = if target.broken_sibling_variants.is_empty() {
            vec!["@@@CORRUPT@@@".to_owned()]
        } else {
            target.broken_sibling_variants.clone()
        };
        for (v_idx, broken) in variants.iter().enumerate() {
            report.sibling_checks += 1;
            let step = format!("grammarless-sibling[{idx}.{v_idx}]");
            let outcome = catch_unwind(AssertUnwindSafe(|| -> Vec<String> {
                let mut errs = Vec::new();
                let mut engine = new_engine_with_core_eval(providers);
                for input in corpus {
                    let _ = engine.update_document(&input.uri, input.text.clone());
                }
                let broken_diags = engine.update_document(&target.uri, broken.clone());
                if providers.core_eval.capabilities().has_diag
                    && !target.broken_sibling_variants.is_empty()
                    && broken_diags.is_empty()
                {
                    errs.push(
                        "explicit broken variant produced zero diagnostics on grammarless spec"
                            .to_owned(),
                    );
                }
                for sibling in corpus {
                    if sibling.uri == target.uri {
                        continue;
                    }
                    let Some((base_diags, base_syms)) = baseline.get(&sibling.uri) else {
                        continue;
                    };
                    if to_json_bytes(&engine.diagnostics(&sibling.uri)) != *base_diags {
                        errs.push(format!(
                            "corrupting `{}` altered healthy sibling `{}` diagnostics",
                            target.uri, sibling.uri
                        ));
                    }
                    if to_json_bytes(&engine.document_symbols(&sibling.uri)) != *base_syms {
                        errs.push(format!(
                            "corrupting `{}` altered healthy sibling `{}` symbols",
                            target.uri, sibling.uri
                        ));
                    }
                }
                errs
            }));

            match outcome {
                Ok(errs) => {
                    for msg in errs {
                        report.violations.push(IdeInvariantViolation {
                            invariant: IdeInvariantKind::HealthySiblingMonotonicity,
                            uri: target.uri.clone(),
                            step: step.clone(),
                            message: msg,
                            expected: Some("healthy sibling diagnostics & symbols preserved".to_owned()),
                            actual: Some(broken.clone()),
                        });
                    }
                }
                Err(payload) => {
                    report.violations.push(IdeInvariantViolation {
                        invariant: IdeInvariantKind::HealthySiblingMonotonicity,
                        uri: target.uri.clone(),
                        step,
                        message: format!(
                            "panic on broken grammarless sibling: {}",
                            panic_payload_message(payload.as_ref())
                        ),
                        expected: Some("zero panics".to_owned()),
                        actual: Some(broken.clone()),
                    });
                }
            }
        }
    }
}

fn check_healthy_sibling_monotonicity(
    providers: &CachedSpecProviders,
    corpus: &[IdeCorpusInput],
    report: &mut IdeInvariantReport,
) {
    if let Some(grammar) = &providers.grammar {
        check_grammar_sibling_monotonicity(providers, grammar, corpus, report);
    } else {
        check_grammarless_sibling_monotonicity(providers, corpus, report);
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::lang::project;

    fn load_fixture(name: &str) -> LoadedProject {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../kayo-lang-eval/tests/fixtures/ide")
            .join(name);
        project::load_project(&dir).expect("load IDE fixture project")
    }

    #[test]
    fn ide_invariants_toy_lang_zero_violations() {
        let proj = load_fixture("toy_lang");
        let corpus = vec![
            IdeCorpusInput::new(
                "file:///sample.toy",
                "// λ🦀 comment\nlet x = 1;\nlet x = 2;\neval x + y;\n",
            )
            .with_edits([
                "let x = ",
                "let x = 1;\nlet z = ",
                "let x = 1;\neval x + y;\n",
            ])
            .with_hover_points([(2, 5), (3, 5), (4, 6)])
            .with_broken_variants([
                "let x = 1;\nlet broken = ;\neval x + y;\n",
                "let x = 1;\nlet @@@ = 2;\neval x + 3;\n",
            ]),
            IdeCorpusInput::new("file:///clean.toy", "let a = 10;\nlet b = a + 20;\neval b;\n"),
        ];

        let report =
            verify_project_ide_invariants(&proj, &corpus, &IdeInvariantConfig::default());
        assert!(
            report.is_clean(),
            "toy_lang invariant violations: {:#?}",
            report.violations
        );
        assert_eq!(report.grammar_name.as_deref(), Some("ToyLang"));
        assert_eq!(report.cases_checked, 2);
        assert!(report.prefixes_checked > 50);
        assert!(report.edit_steps_checked >= 10);
        assert_eq!(report.native_executed, 0);
        assert_eq!(report.wasm_executed, 0);
        assert_eq!(report.parity_checks, 0);
        assert!(!report.wasm_leg_checked);
        assert!(report.sibling_checks >= 3);
    }

    #[test]
    fn ide_invariants_toy_ir_zero_violations() {
        let proj = load_fixture("toy_ir");
        let corpus = vec![
            IdeCorpusInput::new(
                "file:///entry.tir",
                "// IR block é\nblock entry {\n  %a = const 1;\n  %b = add %a, %missing;\n  ret %b;\n}\n",
            )
            .with_edits([
                "block entry {\n  %a = ",
                "block entry {\n  %a = const 1;\n  ret %a;\n}\n",
            ])
            .with_hover_points([(2, 1), (3, 3), (4, 3), (5, 3)])
            .with_broken_variants([
                "block entry {\n  %a = const 1;\n  %b = add %a, ;\n  ret %a;\n}\n",
                "block entry {\n  %a = const 1;\n  %b = @@@;\n  ret %missing;\n}\n",
            ]),
            IdeCorpusInput::new(
                "file:///clean.tir",
                "block ok {\n  %x = const 7;\n  %y = add %x, %x;\n  ret %y;\n}\n",
            ),
        ];

        let report =
            verify_project_ide_invariants(&proj, &corpus, &IdeInvariantConfig::default());
        assert!(
            report.is_clean(),
            "toy_ir invariant violations: {:#?}",
            report.violations
        );
        assert_eq!(report.grammar_name.as_deref(), Some("ToyIr"));
        assert_eq!(report.cases_checked, 2);
        assert!(report.prefixes_checked > 80);
        assert!(report.edit_steps_checked >= 10);
        assert_eq!(report.native_executed, 0);
        assert_eq!(report.wasm_executed, 0);
        assert_eq!(report.parity_checks, 0);
        assert!(!report.wasm_leg_checked);
        assert!(report.sibling_checks >= 3);
    }

    #[test]
    fn ide_invariants_toy_isa_zero_violations() {
        let proj = load_fixture("toy_isa");
        let corpus = vec![
            IdeCorpusInput::new("file:///ok.isa", "ISA:0102-λ")
                .with_edits(["", "IS", "ISA:", "NOP", "ISA:0102-λ"])
                .with_broken_variants(["BAD:00"]),
            IdeCorpusInput::new("file:///bad.isa", "NOP")
                .with_edits(["ISA:FF", "NO", "NOP"])
                .with_broken_variants(["BROKEN"]),
            IdeCorpusInput::new("file:///empty.isa", ""),
        ];

        let report =
            verify_project_ide_invariants(&proj, &corpus, &IdeInvariantConfig::default());
        assert!(
            report.is_clean(),
            "toy_isa invariant violations: {:#?}",
            report.violations
        );
        assert_eq!(report.grammar_name, None);
        assert_eq!(report.cases_checked, 3);
        assert!(report.prefixes_checked >= 15);
        assert!(report.edit_steps_checked >= 12);
        assert!(report.native_executed >= 7);
        assert_eq!(
            report.parity_checks,
            report.native_executed + report.wasm_executed
        );
        assert!(report.sibling_checks >= 3);

        let core = Arc::new(proj.core.clone());
        let cached = cached_providers_for(&core, proj.manifest.ide.as_ref(), &proj.manifest.name);
        assert!(
            cached.native.ran_natively(),
            "toy_isa must exercise compiled native runner during parity checks"
        );
        #[cfg(feature = "wasm-hooks")]
        {
            assert!(report.wasm_leg_checked);
            assert!(report.wasm_executed >= 7);
            assert!(
                cached.wasm.ran_in_wasm(),
                "toy_isa must exercise Wasmtime Component sandbox under wasm-hooks"
            );
        }
        #[cfg(not(feature = "wasm-hooks"))]
        {
            assert!(!report.wasm_leg_checked);
            assert_eq!(report.wasm_executed, 0);
        }
    }

    #[test]
    fn asymmetric_budget_exceeded_is_a_provider_parity_violation() {
        let mut report = IdeInvariantReport {
            spec_name: "budget-test".to_owned(),
            grammar_name: None,
            cases_checked: 1,
            prefixes_checked: 0,
            edit_steps_checked: 0,
            parity_checks: 0,
            native_executed: 0,
            wasm_executed: 0,
            sibling_checks: 0,
            wasm_leg_checked: false,
            violations: Vec::new(),
        };
        let ok_sem: Result<IdeSemanticOutput, IdeProviderError> = Ok(IdeSemanticOutput::default());
        let budget_sem: Result<IdeSemanticOutput, IdeProviderError> =
            Err(IdeProviderError::BudgetExceeded("fuel exhausted".to_owned()));
        compare_semantic_outputs("wasm", "file:///a.toy", "single-doc", &ok_sem, &budget_sem, &mut report);
        assert_eq!(report.violations.len(), 1);
        assert_eq!(report.violations[0].invariant, IdeInvariantKind::ProviderParity);

        compare_semantic_outputs("wasm", "file:///a.toy", "single-doc", &budget_sem, &ok_sem, &mut report);
        assert_eq!(report.violations.len(), 2);

        compare_semantic_outputs("wasm", "file:///a.toy", "single-doc", &budget_sem, &budget_sem, &mut report);
        assert_eq!(report.violations.len(), 2, "symmetric budget exhaustion should not flag parity");

        let ok_hover: Result<Option<IdeHover>, IdeProviderError> = Ok(None);
        let budget_hover: Result<Option<IdeHover>, IdeProviderError> =
            Err(IdeProviderError::BudgetExceeded("timeout".to_owned()));
        compare_hover_outputs("native", "file:///a.toy", 1, 1, &ok_hover, &budget_hover, &mut report);
        assert_eq!(report.violations.len(), 3);
        compare_hover_outputs("native", "file:///a.toy", 1, 1, &budget_hover, &budget_hover, &mut report);
        assert_eq!(report.violations.len(), 3);
    }

    #[test]
    fn healthy_sibling_preservation_flags_dropped_sibling_outside_mutated_line() {
        use crate::lang::ide::IdeRange;
        let sym = |name: &str, line: u32| IdeSymbol {
            name: name.to_owned(),
            kind: "variable".to_owned(),
            range: IdeRange {
                start_line: line,
                start_col: 1,
                end_line: line,
                end_col: 10,
            },
            selection_range: IdeRange {
                start_line: line,
                start_col: 5,
                end_line: line,
                end_col: 6,
            },
        };
        let clean = "let a = 1;\nlet b = 2;\nlet c = 3;\n";
        let broken = "let a = 1;\nlet b = @@@;\nlet c = 3;\n";
        let baseline = vec![sym("a", 1), sym("b", 2), sym("c", 3)];

        let only_a = vec![sym("a", 1)];
        let errs = check_preserved_healthy_siblings(&baseline, clean, broken, &only_a, true);
        assert_eq!(errs.len(), 1, "{errs:?}");
        assert!(errs[0].contains("`c`"), "{errs:?}");

        let both_healthy = vec![sym("a", 1), sym("c", 3)];
        assert!(
            check_preserved_healthy_siblings(&baseline, clean, broken, &both_healthy, true)
                .is_empty()
        );

        let cst_only_a = vec![IdeSymbol {
            name: "Stmt".to_owned(),
            kind: "nonterminal".to_owned(),
            range: IdeRange {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 10,
            },
            selection_range: IdeRange {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 10,
            },
        }];
        let cst_errs =
            check_preserved_healthy_siblings(&baseline, clean, broken, &cst_only_a, false);
        assert_eq!(cst_errs.len(), 1, "{cst_errs:?}");
        assert!(cst_errs[0].contains("`c`"), "{cst_errs:?}");
    }

    #[test]
    fn ide_invariants_report_serializes_and_caches_providers_per_spec() {
        let proj = load_fixture("toy_lang");
        let core = Arc::new(proj.core.clone());
        let first = cached_providers_for(&core, proj.manifest.ide.as_ref(), &proj.manifest.name);
        let second = cached_providers_for(&core, proj.manifest.ide.as_ref(), &proj.manifest.name);
        assert!(Arc::ptr_eq(&first.core_eval, &second.core_eval));
        assert!(Arc::ptr_eq(&first.native, &second.native));
        #[cfg(feature = "wasm-hooks")]
        assert!(Arc::ptr_eq(&first.wasm, &second.wasm));

        let corpus = vec![IdeCorpusInput::new("file:///tiny.toy", "let a = 1;\n")];
        let cfg = IdeInvariantConfig {
            max_prefix_bytes: Some(8),
            ..IdeInvariantConfig::default()
        };
        let report = verify_ide_invariants(
            &core,
            proj.manifest.ide.as_ref(),
            &proj.manifest.name,
            &corpus,
            &cfg,
        );
        assert!(report.is_clean(), "{:#?}", report.violations);
        assert_eq!(report.violation_count(), 0);
        let json = serde_json::to_string(&report).expect("serialize report");
        let roundtrip: IdeInvariantReport =
            serde_json::from_str(&json).expect("deserialize report");
        assert_eq!(roundtrip, report);
    }

    #[test]
    fn provider_cache_invalidates_on_world2_query_hook_edit() {
        let spec_v1 = r#"
pub struct QSpan {
    start: U64,
    end: U64,
}

pub struct QDiag {
    span: QSpan,
    message: Str,
}

query q_diag(text: Str) -> List<QDiag> {
    let _ = text;
    [new QDiag {
        span: new QSpan { start: 0, end: 0 },
        message: "v1-query-diag",
    }]
}
"#;
        let spec_v2 = r#"
pub struct QSpan {
    start: U64,
    end: U64,
}

pub struct QDiag {
    span: QSpan,
    message: Str,
}

query q_diag(text: Str) -> List<QDiag> {
    let _ = text;
    [new QDiag {
        span: new QSpan { start: 0, end: 0 },
        message: "v2-query-diag-mutated",
    }]
}
"#;
        let core_v1 = Arc::new(
            kayo_lang_verify::lang::elaborate_spec(spec_v1).expect("elaborate query spec v1"),
        );
        let core_v2 = Arc::new(
            kayo_lang_verify::lang::elaborate_spec(spec_v2).expect("elaborate query spec v2"),
        );
        assert_eq!(
            core_v1.compute_world1_digest(),
            core_v2.compute_world1_digest(),
            "World-2 query edit leaves World-1 digest unchanged"
        );
        assert_ne!(
            compute_queries_digest(&core_v1),
            compute_queries_digest(&core_v2),
            "queries digest must change when query hook body is mutated"
        );

        let ide = IdeManifestSpec {
            diag: Some("q_diag".to_owned()),
            ..IdeManifestSpec::default()
        };
        let p1 = cached_providers_for(&core_v1, Some(&ide), "query-cache-test");
        let p2 = cached_providers_for(&core_v2, Some(&ide), "query-cache-test");
        assert!(!Arc::ptr_eq(&p1.core_eval, &p2.core_eval));
        assert!(!Arc::ptr_eq(&p1.native, &p2.native));
        #[cfg(feature = "wasm-hooks")]
        assert!(!Arc::ptr_eq(&p1.wasm, &p2.wasm));

        let docs = BTreeMap::from([("file:///a.txt".to_owned(), "hello".to_owned())]);
        let cancel = CancelToken::new();
        let out1 = p1
            .native
            .analyze(&docs, Some("file:///a.txt"), &cancel)
            .expect("v1 native analyze");
        let out2 = p2
            .native
            .analyze(&docs, Some("file:///a.txt"), &cancel)
            .expect("v2 native analyze");
        assert_eq!(out1.diagnostics[0].message, "v1-query-diag");
        assert_eq!(out2.diagnostics[0].message, "v2-query-diag-mutated");
        #[cfg(feature = "wasm-hooks")]
        {
            let w1 = p1
                .wasm
                .analyze(&docs, Some("file:///a.txt"), &cancel)
                .expect("v1 wasm analyze");
            let w2 = p2
                .wasm
                .analyze(&docs, Some("file:///a.txt"), &cancel)
                .expect("v2 wasm analyze");
            assert_eq!(w1.diagnostics[0].message, "v1-query-diag");
            assert_eq!(w2.diagnostics[0].message, "v2-query-diag-mutated");
        }
    }
}
