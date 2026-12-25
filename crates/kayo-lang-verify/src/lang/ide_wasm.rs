#![forbid(unsafe_code)]
//! Wasm 3.0 WebAssembly Component implementation of the IDE semantic provider contract
//! (`kayo:ide-provider@0.1.0`).

use std::collections::BTreeMap;
use std::sync::Arc;
#[cfg(feature = "wasm-hooks")]
use std::sync::atomic::AtomicBool;
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(feature = "wasm-hooks")]
use std::borrow::Cow;
#[cfg(feature = "wasm-hooks")]
use std::collections::{BTreeSet, VecDeque};
#[cfg(feature = "wasm-hooks")]
use std::fmt::Write as _;
#[cfg(feature = "wasm-hooks")]
use std::fs;
#[cfg(feature = "wasm-hooks")]
use std::path::{Path, PathBuf};
#[cfg(feature = "wasm-hooks")]
use std::sync::{Condvar, Mutex, OnceLock};
#[cfg(feature = "wasm-hooks")]
use std::time::Duration;

use kayo_lang_core::lang::core_ir::CoreProgram;
#[cfg(feature = "wasm-hooks")]
use kayo_lang_core::lang::core_ir::{
    BuiltinOp, CalleeTarget, CoreGrammar, CoreMachine, CoreTy, DeclNamespace, Expr, FieldDecl,
    IntWidth, LawBody, Param, Pat, TypeExpr, VariantDecl, VariantKind, WhereClause,
};
use kayo_lang_core::lang::ide::IdeHover;
use kayo_lang_core::lang::ide_contract::{
    CancelToken, IdeCapabilities, IdeProviderError, IdeSemanticOutput, IdeSemanticProvider,
};
use kayo_lang_core::lang::manifest::IdeManifestSpec;
#[cfg(feature = "wasm-hooks")]
use kayo_lang_core::lang::val::{CtorStructVal, CtorVal, StepVal, StructVal, Val};
use kayo_lang_eval::lang::ide_provider::{CoreEvalIdeProvider, IdeHookSpanOf, ide_hook_span_of_map};
#[cfg(feature = "wasm-hooks")]
use kayo_lang_eval::lang::ide_provider::{
    DocLineTable, fn_or_rule_uses_span_of, json_to_val_for_type, slice_pure_for_native,
    validate_array_or_null,
};
use serde_json::Value as JsonValue;

#[cfg(feature = "wasm-hooks")]
use kayo_hooks::ide_wit::IDE_PROVIDER_WIT;
#[cfg(feature = "wasm-hooks")]
use kayo_hooks::wasm_component::is_epoch_interrupted;
#[cfg(feature = "wasm-hooks")]
use kayo_hooks::{
    ComponentVal, DEFAULT_MAX_MEMORY_BYTES, GuestPoolConfig, HookError, WasmComponentDispatcher,
    WasmProfile,
};

#[cfg(feature = "wasm-hooks")]
use super::backend::native::types::{bare_ident, prefixed_ident};
#[cfg(feature = "wasm-hooks")]
use super::backend::native::{emit_json_runner_lib, native_types, pass_owned_args};
#[cfg(feature = "wasm-hooks")]
use super::compare::validate_native_lib;
#[cfg(feature = "wasm-hooks")]
use super::native_runner::{FLOAT, RUNTIME, rustc_version};

/// Default deterministic Wasmtime fuel ceiling per IDE provider invocation.
pub const DEFAULT_IDE_WASM_FUEL_PER_CALL: u64 = 1_000_000_000;

/// Default linear-memory ceiling (64 MiB) per IDE provider invocation.
pub const DEFAULT_IDE_WASM_MAX_MEMORY_BYTES: usize = 64 * 1024 * 1024;

#[cfg(not(feature = "wasm-hooks"))]
const WASM_HOOKS_DISABLED_MSG: &str =
    "WasmComponentIdeProvider requires building with `--features wasm-hooks`";

#[cfg(feature = "wasm-hooks")]
const IDE_PROVIDER_INTERFACE: &str = "kayo:ide-provider/provider@0.1.0";

/// WebAssembly Component (`kayo:ide-provider@0.1.0`) implementation of [`IdeSemanticProvider`]
/// executed inside Wasmtime under [`kayo_hooks::WasmProfile::IDE_COMPONENT`] with fuel metering,
/// linear-memory caps, and epoch-interruption cancellation wired to [`CancelToken`].
///
/// Specifications whose `[ide]` hooks require CST `span_of` automatically route to
/// [`CoreEvalIdeProvider`] without triggering Wasm compilation.
pub struct WasmComponentIdeProvider {
    fallback: CoreEvalIdeProvider,
    core: Arc<CoreProgram>,
    ide: IdeManifestSpec,
    #[cfg(feature = "wasm-hooks")]
    has_cst_source: bool,
    hook_span_of: IdeHookSpanOf,
    all_hooks_use_span_of: bool,
    strict_sandbox: bool,
    fuel_per_call: u64,
    max_memory_bytes: usize,
    wasm_executions: AtomicU64,
    #[cfg(feature = "wasm-hooks")]
    dispatcher: OnceLock<Result<Arc<WasmComponentDispatcher>, String>>,
    #[cfg(feature = "wasm-hooks")]
    grammar: Option<String>,
    #[cfg(feature = "wasm-hooks")]
    diag_hook: Option<ResolvedHook>,
    #[cfg(feature = "wasm-hooks")]
    symbols_hook: Option<ResolvedHook>,
    #[cfg(feature = "wasm-hooks")]
    refs_hook: Option<ResolvedHook>,
    #[cfg(feature = "wasm-hooks")]
    hover_hook: Option<ResolvedHook>,
}

impl std::fmt::Debug for WasmComponentIdeProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WasmComponentIdeProvider")
            .field("world1_digest", &self.core.semantic_digest)
            .field("hook_span_of", &self.hook_span_of)
            .field("uses_span_of", &self.all_hooks_use_span_of)
            .field("strict_sandbox", &self.strict_sandbox)
            .field("fuel_per_call", &self.fuel_per_call)
            .field("max_memory_bytes", &self.max_memory_bytes)
            .field("ran_in_wasm", &self.ran_in_wasm())
            .finish_non_exhaustive()
    }
}

impl WasmComponentIdeProvider {
    /// Creates a new [`WasmComponentIdeProvider`] for a sealed [`CoreProgram`] and optional
    /// `[ide]` manifest section.
    ///
    /// Component compilation is deferred until the first eligible invocation so specs whose
    /// `[ide]` hooks all rely on CST `span_of` incur zero Wasm build overhead.
    #[must_use]
    pub fn new(core: Arc<CoreProgram>, ide: Option<IdeManifestSpec>, spec_name: String) -> Self {
        let ide_spec = ide.clone().unwrap_or_default();
        let fallback = CoreEvalIdeProvider::new(Arc::clone(&core), ide, spec_name);
        let has_cst_source =
            !core.grammars.is_empty() || core.structs.iter().any(|s| s.name == "Cst");
        let hook_span_of = if has_cst_source {
            ide_hook_span_of_map(&core, &ide_spec)
        } else {
            IdeHookSpanOf::default()
        };
        let all_hooks_use_span_of = hook_span_of.all_configured_use_span_of(&ide_spec);

        #[cfg(feature = "wasm-hooks")]
        let grammar = ide_spec
            .grammar
            .as_deref()
            .and_then(|name| resolve_grammar(&core, name))
            .map(|g| g.name.clone());
        #[cfg(feature = "wasm-hooks")]
        let diag_hook = ide_spec.diag.as_deref().and_then(|n| resolve_hook(&core, n));
        #[cfg(feature = "wasm-hooks")]
        let symbols_hook = ide_spec
            .symbols
            .as_deref()
            .and_then(|n| resolve_hook(&core, n));
        #[cfg(feature = "wasm-hooks")]
        let refs_hook = ide_spec.refs.as_deref().and_then(|n| resolve_hook(&core, n));
        #[cfg(feature = "wasm-hooks")]
        let hover_hook = ide_spec
            .hover
            .as_deref()
            .and_then(|n| resolve_hook(&core, n));

        Self {
            fallback,
            core,
            ide: ide_spec,
            #[cfg(feature = "wasm-hooks")]
            has_cst_source,
            hook_span_of,
            all_hooks_use_span_of,
            strict_sandbox: false,
            fuel_per_call: DEFAULT_IDE_WASM_FUEL_PER_CALL,
            max_memory_bytes: DEFAULT_IDE_WASM_MAX_MEMORY_BYTES,
            wasm_executions: AtomicU64::new(0),
            #[cfg(feature = "wasm-hooks")]
            dispatcher: OnceLock::new(),
            #[cfg(feature = "wasm-hooks")]
            grammar,
            #[cfg(feature = "wasm-hooks")]
            diag_hook,
            #[cfg(feature = "wasm-hooks")]
            symbols_hook,
            #[cfg(feature = "wasm-hooks")]
            refs_hook,
            #[cfg(feature = "wasm-hooks")]
            hover_hook,
        }
    }

    /// Configures strict fail-closed Wasm sandboxing.
    ///
    /// When `strict` is `true`, calls invoking hooks or queries requiring host CST `span_of` or
    /// unsupported hook input shapes are refused with [`IdeProviderError::SpecError`] instead of
    /// running unsandboxed on host [`CoreEvalIdeProvider`]. Pure hooks and queries continue to
    /// execute inside Wasmtime.
    #[must_use]
    pub const fn with_strict_sandbox(mut self, strict: bool) -> Self {
        self.strict_sandbox = strict;
        self
    }

    /// Returns `true` when strict fail-closed Wasm sandboxing is enabled.
    #[must_use]
    pub const fn strict_sandbox(&self) -> bool {
        self.strict_sandbox
    }

    /// Overrides the per-call Wasmtime fuel ceiling and linear-memory byte cap.
    #[must_use]
    pub const fn with_limits(mut self, fuel: u64, max_memory_bytes: usize) -> Self {
        self.fuel_per_call = fuel;
        self.max_memory_bytes = max_memory_bytes;
        self
    }

    /// Returns `true` if at least one hook or query has executed inside the Wasmtime Component
    /// sandbox.
    #[must_use]
    pub fn ran_in_wasm(&self) -> bool {
        self.wasm_execution_count() > 0
    }

    /// Returns the total number of Wasmtime Component invocations completed by this provider.
    #[must_use]
    pub fn wasm_execution_count(&self) -> u64 {
        self.wasm_executions.load(Ordering::Acquire)
    }

    /// Returns per-hook CST `span_of` reachability flags for this provider's `[ide]` hooks.
    #[must_use]
    pub const fn hook_span_of(&self) -> IdeHookSpanOf {
        self.hook_span_of
    }

    /// Returns `true` when all configured `[ide]` hooks rely on CST `span_of` and bypass Wasm
    /// compilation completely in favor of [`CoreEvalIdeProvider`].
    #[must_use]
    pub const fn uses_span_of(&self) -> bool {
        self.all_hooks_use_span_of
    }

    /// Returns the underlying sealed [`CoreProgram`].
    #[must_use]
    pub const fn core_program(&self) -> &Arc<CoreProgram> {
        &self.core
    }

    /// Returns the `[ide]` manifest specification used by this provider.
    #[must_use]
    pub const fn ide_spec(&self) -> &IdeManifestSpec {
        &self.ide
    }

    /// Returns the configured per-call Wasmtime fuel limit.
    #[must_use]
    pub const fn fuel_per_call(&self) -> u64 {
        self.fuel_per_call
    }

    /// Returns the configured per-call linear-memory limit in bytes.
    #[must_use]
    pub const fn max_memory_bytes(&self) -> usize {
        self.max_memory_bytes
    }
}

/// Builds (or fetches from the persistent disk cache) a self-contained WebAssembly Component
/// binary exporting `kayo:ide-provider@0.1.0/provider` for `(core, ide)`.
///
/// # Errors
///
/// Returns [`IdeProviderError::Unsupported`] when built without `--features wasm-hooks`, or
/// [`IdeProviderError::SpecError`] when compilation or componentization fails.
pub fn build_ide_provider_component_bytes(
    core: &CoreProgram,
    ide: &IdeManifestSpec,
) -> Result<Vec<u8>, IdeProviderError> {
    #[cfg(feature = "wasm-hooks")]
    {
        build_or_load_component_bytes(core, ide).map_err(IdeProviderError::SpecError)
    }
    #[cfg(not(feature = "wasm-hooks"))]
    {
        let _ = (core, ide);
        Err(IdeProviderError::Unsupported(
            WASM_HOOKS_DISABLED_MSG.to_owned(),
        ))
    }
}

#[cfg(not(feature = "wasm-hooks"))]
impl IdeSemanticProvider for WasmComponentIdeProvider {
    fn capabilities(&self) -> IdeCapabilities {
        self.fallback.capabilities()
    }

    fn analyze(
        &self,
        _docs: &BTreeMap<String, String>,
        _focus_uri: Option<&str>,
        _cancel: &CancelToken,
    ) -> Result<IdeSemanticOutput, IdeProviderError> {
        Err(IdeProviderError::Unsupported(
            WASM_HOOKS_DISABLED_MSG.to_owned(),
        ))
    }

    fn hover(
        &self,
        _docs: &BTreeMap<String, String>,
        _uri: &str,
        _line: u32,
        _col: u32,
        _cancel: &CancelToken,
    ) -> Result<Option<IdeHover>, IdeProviderError> {
        Err(IdeProviderError::Unsupported(
            WASM_HOOKS_DISABLED_MSG.to_owned(),
        ))
    }

    fn eval_query(
        &self,
        _query_name: &str,
        _args: &[JsonValue],
        _cancel: &CancelToken,
    ) -> Result<JsonValue, IdeProviderError> {
        Err(IdeProviderError::Unsupported(
            WASM_HOOKS_DISABLED_MSG.to_owned(),
        ))
    }
}

#[cfg(feature = "wasm-hooks")]
impl WasmComponentIdeProvider {
    fn warm_dispatcher(&self) -> Result<&Arc<WasmComponentDispatcher>, String> {
        self.dispatcher
            .get_or_init(|| load_or_build_dispatcher(&self.core, &self.ide, self.max_memory_bytes))
            .as_ref()
            .map_err(Clone::clone)
    }

    fn active_grammar(&self) -> Option<&CoreGrammar> {
        let name = self.grammar.as_deref()?;
        self.core.grammars.iter().find(|g| g.name == name)
    }

    fn is_grammar_ast_type(&self, ty: &TypeExpr) -> bool {
        let Some(g) = self.active_grammar() else {
            return false;
        };
        matches!(ty, TypeExpr::Named(name, args) if args.is_empty() && name == &g.ast_ty)
    }

    fn is_grammar_cst_type(&self, ty: &TypeExpr) -> bool {
        let Some(g) = self.active_grammar() else {
            return false;
        };
        matches!(
            ty,
            TypeExpr::Named(name, args)
                if name == "Cst"
                    && matches!(
                        args.as_slice(),
                        [TypeExpr::Named(inner, inner_args)]
                            if inner_args.is_empty() && inner == &g.ast_ty
                    )
        )
    }

    fn classify_analyze_input(&self, hook: &ResolvedHook) -> AnalyzeInputMode {
        classify_analyze_input_for(
            hook,
            |ty| self.is_grammar_ast_type(ty),
            |ty| self.is_grammar_cst_type(ty),
        )
    }

    fn invoke_hook_json(
        &self,
        dispatcher: &WasmComponentDispatcher,
        hook: &ResolvedHook,
        args: &[JsonValue],
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<JsonValue, IdeProviderError> {
        let expr_src = encode_query_envelope(&self.core, hook, args)?;
        let raw = invoke_with_cancel_bridge(
            dispatcher,
            "eval-query",
            &[
                ComponentVal::String(expr_src),
                ComponentVal::List(Vec::new()),
            ],
            self.fuel_per_call,
            self.max_memory_bytes,
            cancel,
            expected_gen,
        )?;
        self.wasm_executions.fetch_add(1, Ordering::AcqRel);
        let payload = unwrap_wit_result(raw)?;
        let ComponentVal::String(json_str) = payload else {
            return Err(IdeProviderError::SpecError(
                "eval-query component returned non-string payload".to_owned(),
            ));
        };
        check_cancel(cancel, expected_gen)?;
        serde_json::from_str(&json_str)
            .map_err(|e| IdeProviderError::SpecError(format!("invalid JSON from wasm guest: {e}")))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches one analyze hook across target documents with cancel snapshot"
    )]
    fn run_analyze_hook(
        &self,
        dispatcher: &WasmComponentDispatcher,
        hook: &ResolvedHook,
        role: &str,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Vec<(Option<String>, JsonValue)>, IdeProviderError> {
        let mode = self.classify_analyze_input(hook);
        let calls: Vec<(Option<String>, Vec<JsonValue>)> = match mode {
            AnalyzeInputMode::FilesList => {
                vec![(focus_uri.map(str::to_owned), vec![docs_to_json(docs)])]
            }
            AnalyzeInputMode::DocText | AnalyzeInputMode::UriAndText => docs
                .iter()
                .filter(|(uri, _)| focus_uri.is_none_or(|focus| focus == uri.as_str()))
                .map(|(uri, text)| {
                    let mut args = Vec::with_capacity(2);
                    if mode == AnalyzeInputMode::UriAndText {
                        args.push(JsonValue::from(uri.as_str()));
                    }
                    args.push(JsonValue::from(text.as_str()));
                    (Some(uri.clone()), args)
                })
                .collect(),
            AnalyzeInputMode::GrammarAst
            | AnalyzeInputMode::GrammarCst
            | AnalyzeInputMode::Unsupported => Vec::new(),
        };
        calls
            .into_iter()
            .map(|(proj_focus, args)| {
                let value = self.invoke_hook_json(dispatcher, hook, &args, cancel, expected_gen)?;
                validate_array_or_null(&value, role)?;
                Ok((proj_focus, value))
            })
            .collect()
    }

    fn wasm_eligible_hook<'a>(
        &self,
        hook: Option<&'a ResolvedHook>,
        uses_span_of: bool,
    ) -> Option<&'a ResolvedHook> {
        hook.filter(|h| {
            !uses_span_of
                && self.classify_analyze_input(h).is_direct()
                && hook_is_wasm_entry(&self.core, h)
        })
    }

    fn check_configured_hook_resolved(
        role: &str,
        configured: Option<&str>,
        resolved: Option<&ResolvedHook>,
    ) -> Result<(), IdeProviderError> {
        if let Some(raw) = configured.map(str::trim).filter(|s| !s.is_empty())
            && resolved.is_none()
        {
            return Err(IdeProviderError::SpecError(format!(
                "configured [ide] `{role}` hook `{raw}` could not be resolved"
            )));
        }
        Ok(())
    }

    fn check_strict_analyze_hook(
        &self,
        role: &str,
        hook: Option<&ResolvedHook>,
        uses_span_of: bool,
        eligible: Option<&ResolvedHook>,
    ) -> Result<(), IdeProviderError> {
        if !self.strict_sandbox {
            return Ok(());
        }
        if let Some(h) = hook
            && eligible.is_none()
        {
            if matches!(h.kind, HookKind::MachineRule { .. }) {
                return Err(IdeProviderError::SpecError(format!(
                    "wasm strict sandbox refuses `{role}` machine-rule hook `{}`",
                    h.canonical_name
                )));
            }
            if uses_span_of {
                return Err(IdeProviderError::SpecError(format!(
                    "wasm strict sandbox refuses `{role}` hook `{}` that requires host CST `span_of`",
                    h.canonical_name
                )));
            }
            return Err(IdeProviderError::SpecError(format!(
                "wasm strict sandbox refuses unsupported `{role}` hook input shape for `{}`",
                h.canonical_name
            )));
        }
        Ok(())
    }

    /// Runs a selected subset of `[ide]` analyze hooks (`run_diag`, `run_symbols`, `run_refs`).
    ///
    /// In non-strict mode, pure direct hooks execute inside Wasmtime while only `span_of`-calling
    /// or non-direct hooks fall back to [`CoreEvalIdeProvider`]. In strict sandbox mode, any
    /// selected hook that requires host CST `span_of` or an unsupported input shape is refused
    /// with [`IdeProviderError::SpecError`].
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, strict sandbox refusal, compilation failure,
    /// guest trap, budget exhaustion, or malformed hook output.
    pub fn analyze_selected(
        &self,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        run_diag: bool,
        run_symbols: bool,
        run_refs: bool,
        cancel: &CancelToken,
    ) -> Result<IdeSemanticOutput, IdeProviderError> {
        if cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let expected_gen = cancel.snapshot_gen();

        if run_diag {
            Self::check_configured_hook_resolved(
                "diag",
                self.ide.diag.as_deref(),
                self.diag_hook.as_ref(),
            )?;
        }
        if run_symbols {
            Self::check_configured_hook_resolved(
                "symbols",
                self.ide.symbols.as_deref(),
                self.symbols_hook.as_ref(),
            )?;
        }
        if run_refs {
            Self::check_configured_hook_resolved(
                "refs",
                self.ide.refs.as_deref(),
                self.refs_hook.as_ref(),
            )?;
        }

        let diag_hook = run_diag.then_some(self.diag_hook.as_ref()).flatten();
        let sym_hook = run_symbols.then_some(self.symbols_hook.as_ref()).flatten();
        let ref_hook = run_refs.then_some(self.refs_hook.as_ref()).flatten();

        let diag_wasm = self.wasm_eligible_hook(diag_hook, self.hook_span_of.diag);
        let sym_wasm = self.wasm_eligible_hook(sym_hook, self.hook_span_of.symbols);
        let ref_wasm = self.wasm_eligible_hook(ref_hook, self.hook_span_of.refs);

        self.check_strict_analyze_hook("diag", diag_hook, self.hook_span_of.diag, diag_wasm)?;
        self.check_strict_analyze_hook("symbols", sym_hook, self.hook_span_of.symbols, sym_wasm)?;
        self.check_strict_analyze_hook("refs", ref_hook, self.hook_span_of.refs, ref_wasm)?;

        let fallback_diag = diag_hook.is_some() && diag_wasm.is_none();
        let fallback_sym = sym_hook.is_some() && sym_wasm.is_none();
        let fallback_ref = ref_hook.is_some() && ref_wasm.is_none();

        if diag_wasm.is_none() && sym_wasm.is_none() && ref_wasm.is_none() {
            if !fallback_diag && !fallback_sym && !fallback_ref {
                return Ok(IdeSemanticOutput::default());
            }
            return self.fallback.analyze_selected(
                docs,
                focus_uri,
                fallback_diag,
                fallback_sym,
                fallback_ref,
                cancel,
            );
        }

        let dispatcher = self
            .warm_dispatcher()
            .map_err(|e| IdeProviderError::SpecError(format!("wasm sandbox unavailable: {e}")))?;
        check_cancel(cancel, expected_gen)?;

        let table = DocLineTable::from_docs(docs);
        let run = |hook: Option<&ResolvedHook>, role: &str| match hook {
            Some(hook) => self.run_analyze_hook(
                dispatcher, hook, role, docs, focus_uri, cancel, expected_gen,
            ),
            None => Ok(Vec::new()),
        };
        let mut output = IdeSemanticOutput::default();
        for (focus, value) in run(diag_wasm, "diag")? {
            output
                .diagnostics
                .extend(table.project_diagnostics(&value, focus.as_deref()));
        }
        for (focus, value) in run(sym_wasm, "symbols")? {
            output
                .symbols
                .extend(table.project_symbols(&value, focus.as_deref()));
        }
        for (focus, value) in run(ref_wasm, "refs")? {
            output
                .refs
                .extend(table.project_refs(&value, focus.as_deref()));
        }

        if fallback_diag || fallback_sym || fallback_ref {
            let fb = self.fallback.analyze_selected(
                docs,
                focus_uri,
                fallback_diag,
                fallback_sym,
                fallback_ref,
                cancel,
            )?;
            output.diagnostics.extend(fb.diagnostics);
            output.symbols.extend(fb.symbols);
            output.refs.extend(fb.refs);
        }

        check_cancel(cancel, expected_gen)?;
        Ok(output)
    }
}

#[cfg(feature = "wasm-hooks")]
impl IdeSemanticProvider for WasmComponentIdeProvider {
    fn capabilities(&self) -> IdeCapabilities {
        self.fallback.capabilities()
    }

    fn analyze(
        &self,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        cancel: &CancelToken,
    ) -> Result<IdeSemanticOutput, IdeProviderError> {
        self.analyze_selected(docs, focus_uri, true, true, true, cancel)
    }

    fn hover(
        &self,
        docs: &BTreeMap<String, String>,
        uri: &str,
        line: u32,
        col: u32,
        cancel: &CancelToken,
    ) -> Result<Option<IdeHover>, IdeProviderError> {
        if cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let expected_gen = cancel.snapshot_gen();
        if self.hook_span_of.hover {
            if self.strict_sandbox {
                return Err(IdeProviderError::SpecError(
                    "wasm strict sandbox refuses `hover` hook that requires host CST `span_of`"
                        .to_owned(),
                ));
            }
            return self.fallback.hover(docs, uri, line, col, cancel);
        }
        Self::check_configured_hook_resolved(
            "hover",
            self.ide.hover.as_deref(),
            self.hover_hook.as_ref(),
        )?;
        let Some(hook) = &self.hover_hook else {
            return Ok(None);
        };
        let Some(text) = docs.get(uri) else {
            return Ok(None);
        };
        let Some(shape) = classify_hover_shape(hook) else {
            if self.strict_sandbox {
                return Err(IdeProviderError::SpecError(format!(
                    "wasm strict sandbox refuses unsupported hover hook shape for `{}`",
                    hook.canonical_name
                )));
            }
            return self.fallback.hover(docs, uri, line, col, cancel);
        };
        if !hook_is_wasm_entry(&self.core, hook) {
            if self.strict_sandbox {
                return Err(IdeProviderError::SpecError(format!(
                    "wasm strict sandbox refuses unsupported hover hook `{}`",
                    hook.canonical_name
                )));
            }
            return self.fallback.hover(docs, uri, line, col, cancel);
        }
        let table = DocLineTable::from_docs(docs);
        let Some(byte_offset) = table.byte_offset(uri, line, col) else {
            return Ok(None);
        };
        let dispatcher = self
            .warm_dispatcher()
            .map_err(|e| IdeProviderError::SpecError(format!("wasm sandbox unavailable: {e}")))?;
        check_cancel(cancel, expected_gen)?;
        let args = match shape {
            HoverShape::FilesOffset(_) => {
                vec![docs_to_json(docs), uri.into(), byte_offset.into()]
            }
            HoverShape::FilesLineCol(..) => {
                vec![docs_to_json(docs), uri.into(), line.into(), col.into()]
            }
            HoverShape::TextOffset(_) => vec![text.as_str().into(), byte_offset.into()],
            HoverShape::TextLineCol(..) => vec![text.as_str().into(), line.into(), col.into()],
            HoverShape::UriTextOffset(_) => {
                vec![uri.into(), text.as_str().into(), byte_offset.into()]
            }
            HoverShape::UriTextLineCol(..) => {
                vec![uri.into(), text.as_str().into(), line.into(), col.into()]
            }
        };
        let value = self.invoke_hook_json(dispatcher, hook, &args, cancel, expected_gen)?;
        Ok(table.project_hover(&value, Some(uri)))
    }

    fn eval_query(
        &self,
        query_name: &str,
        args: &[JsonValue],
        cancel: &CancelToken,
    ) -> Result<JsonValue, IdeProviderError> {
        if cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let expected_gen = cancel.snapshot_gen();

        let trimmed = query_name.trim();
        let (effective_name, owned_args);
        let effective_args = if args.is_empty()
            && let Some((callee, parsed_args)) = parse_inline_call_query(trimmed)
        {
            effective_name = callee;
            owned_args = parsed_args;
            owned_args.as_slice()
        } else {
            effective_name = trimmed;
            args
        };

        let Some(hook) = resolve_hook(&self.core, effective_name) else {
            if self.strict_sandbox {
                return Err(IdeProviderError::SpecError(format!(
                    "wasm strict sandbox refuses unknown query `{effective_name}`"
                )));
            }
            return self.fallback.eval_query(query_name, args, cancel);
        };
        if self.has_cst_source && fn_or_rule_uses_span_of(&self.core, &hook.canonical_name) {
            if self.strict_sandbox {
                return Err(IdeProviderError::SpecError(format!(
                    "wasm strict sandbox refuses query `{}` that requires host CST `span_of`",
                    hook.canonical_name
                )));
            }
            return self.fallback.eval_query(query_name, args, cancel);
        }
        if hook.params.len() != effective_args.len() {
            if self.strict_sandbox {
                return Err(IdeProviderError::SpecError(format!(
                    "query `{}` expects {} argument(s), got {}",
                    hook.canonical_name,
                    hook.params.len(),
                    effective_args.len()
                )));
            }
            return self.fallback.eval_query(query_name, args, cancel);
        }
        let has_grammar_str_arg = hook
            .params
            .iter()
            .zip(effective_args)
            .any(|(p, a)| a.is_string() && is_any_grammar_param(&self.core, &p.ty));
        if has_grammar_str_arg || !hook_is_wasm_entry(&self.core, &hook) {
            if self.strict_sandbox {
                return Err(IdeProviderError::SpecError(format!(
                    "wasm strict sandbox refuses unsupported query `{}`",
                    hook.canonical_name
                )));
            }
            return self.fallback.eval_query(query_name, args, cancel);
        }

        let dispatcher = self
            .warm_dispatcher()
            .map_err(|e| IdeProviderError::SpecError(format!("wasm sandbox unavailable: {e}")))?;
        check_cancel(cancel, expected_gen)?;

        self.invoke_hook_json(dispatcher, &hook, effective_args, cancel, expected_gen)
    }
}

#[cfg(feature = "wasm-hooks")]
fn docs_to_json(docs: &BTreeMap<String, String>) -> JsonValue {
    docs.iter()
        .map(|(uri, text)| JsonValue::from(vec![uri.as_str(), text.as_str()]))
        .collect()
}

#[cfg(feature = "wasm-hooks")]
fn encode_query_envelope(
    core: &CoreProgram,
    hook: &ResolvedHook,
    effective_args: &[JsonValue],
) -> Result<String, IdeProviderError> {
    let prefix = match &hook.kind {
        HookKind::Query => "query::",
        HookKind::Fn => "fn::",
        HookKind::MachineRule { .. } => {
            return Err(IdeProviderError::Unsupported(format!(
                "wasm sandbox cannot invoke machine rule hook `{}`",
                hook.canonical_name
            )));
        }
    };
    let mut envelope = Vec::with_capacity(1 + effective_args.len());
    envelope.push(JsonValue::String(format!("{prefix}{}", hook.canonical_name)));
    for (param, arg) in hook.params.iter().zip(effective_args) {
        let val = json_to_val_for_type(core, &param.ty, arg)?;
        let encoded = encode_tagged_val(&val).ok_or_else(|| {
            IdeProviderError::SpecError("argument exceeds maximum nesting depth".to_owned())
        })?;
        envelope.push(encoded);
    }
    serde_json::to_string(&JsonValue::Array(envelope))
        .map_err(|e| IdeProviderError::SpecError(format!("serialize query request: {e}")))
}

#[cfg(feature = "wasm-hooks")]
struct WatcherGuard {
    done: Arc<(Mutex<bool>, Condvar)>,
    handle: Option<std::thread::JoinHandle<()>>,
}

#[cfg(feature = "wasm-hooks")]
impl Drop for WatcherGuard {
    fn drop(&mut self) {
        if let Ok(mut finished) = self.done.0.lock() {
            *finished = true;
            self.done.1.notify_one();
        }
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

#[cfg(feature = "wasm-hooks")]
fn invoke_with_cancel_bridge(
    dispatcher: &WasmComponentDispatcher,
    func: &str,
    args: &[ComponentVal],
    fuel: u64,
    max_memory_bytes: usize,
    cancel: &CancelToken,
    expected_gen: u64,
) -> Result<ComponentVal, IdeProviderError> {
    check_cancel(cancel, expected_gen)?;

    let cancel_flag = Arc::new(AtomicBool::new(false));
    let cancel_flag_bg = Arc::clone(&cancel_flag);
    let done = Arc::new((Mutex::new(false), Condvar::new()));
    let done_bg = Arc::clone(&done);
    let cancel_bg = cancel.clone();
    let epoch_handle = dispatcher.epoch_handle();
    let watcher = std::thread::Builder::new()
        .name("kayo-wasm-epoch".to_owned())
        .spawn(move || {
            let (lock, cvar) = &*done_bg;
            let Ok(mut finished) = lock.lock() else {
                return;
            };
            while !*finished {
                if cancel_bg.is_cancelled() || cancel_bg.is_stale(expected_gen) {
                    cancel_flag_bg.store(true, Ordering::Release);
                    epoch_handle.increment_epoch();
                }
                let Ok((guard, _)) = cvar.wait_timeout(finished, Duration::from_millis(1)) else {
                    break;
                };
                finished = guard;
            }
        })
        .map_err(|e| {
            IdeProviderError::SpecError(format!("failed to spawn wasm epoch watcher thread: {e}"))
        })?;
    let watcher_guard = WatcherGuard {
        done,
        handle: Some(watcher),
    };

    let call_res = dispatcher.call_interface_func_cancellable(
        IDE_PROVIDER_INTERFACE,
        func,
        args,
        fuel,
        max_memory_bytes,
        Some(cancel_flag),
    );
    drop(watcher_guard);

    match call_res {
        Ok(val) => {
            check_cancel(cancel, expected_gen)?;
            Ok(val)
        }
        Err(err) => {
            if is_epoch_interrupted(&err)
                || cancel.is_cancelled()
                || cancel.is_stale(expected_gen)
            {
                Err(IdeProviderError::Cancelled)
            } else {
                Err(map_hook_error(err))
            }
        }
    }
}

#[cfg(feature = "wasm-hooks")]
fn map_hook_error(err: HookError) -> IdeProviderError {
    match err {
        HookError::GuestResourceExhausted(msg) => IdeProviderError::BudgetExceeded(msg),
        HookError::GuestTrap(msg) => IdeProviderError::SpecError(format!("wasm guest trap: {msg}")),
        other => IdeProviderError::SpecError(other.to_string()),
    }
}

#[cfg(feature = "wasm-hooks")]
fn unwrap_wit_result(val: ComponentVal) -> Result<ComponentVal, IdeProviderError> {
    match val {
        ComponentVal::Result(Ok(inner)) => Ok(*inner),
        ComponentVal::Result(Err(err_box)) => {
            let msg = match *err_box {
                ComponentVal::String(s) => s,
                other => format!("{other:?}"),
            };
            if let Some(reason) = msg.strip_prefix("incomplete:") {
                Err(IdeProviderError::BudgetExceeded(reason.to_owned()))
            } else if let Some(code) = msg.strip_prefix("refused:") {
                Err(IdeProviderError::SpecError(code.to_owned()))
            } else {
                Err(IdeProviderError::SpecError(msg))
            }
        }
        other => Err(IdeProviderError::SpecError(format!(
            "unexpected non-result component return: {other:?}"
        ))),
    }
}

#[cfg(feature = "wasm-hooks")]
fn check_cancel(cancel: &CancelToken, expected_gen: u64) -> Result<(), IdeProviderError> {
    if cancel.is_cancelled() || cancel.is_stale(expected_gen) {
        return Err(IdeProviderError::Cancelled);
    }
    Ok(())
}

// ============================================================================
// Two-step raw-rustc Wasm 3.0 Component Builder & Disk/In-Memory Caches
// ============================================================================

#[cfg(feature = "wasm-hooks")]
#[derive(Clone, Debug)]
struct WasmToolchainCache {
    rustc_path: PathBuf,
    rustc_version: String,
    kayo_native_rt_rlib: PathBuf,
    wit_bindgen_rlib: PathBuf,
    target_deps_dir: PathBuf,
    host_deps_dir: PathBuf,
}

#[cfg(feature = "wasm-hooks")]
static TOOLCHAIN_CACHE: Mutex<Option<WasmToolchainCache>> = Mutex::new(None);

#[cfg(feature = "wasm-hooks")]
type DispatcherCacheKey = ([u8; 32], usize);

#[cfg(feature = "wasm-hooks")]
const MAX_DISPATCHER_CACHE_ENTRIES: usize = 16;

#[cfg(feature = "wasm-hooks")]
type DispatcherCacheEntries = VecDeque<(DispatcherCacheKey, Arc<WasmComponentDispatcher>)>;

#[cfg(feature = "wasm-hooks")]
static DISPATCHER_CACHE: OnceLock<Mutex<DispatcherCacheEntries>> = OnceLock::new();

#[cfg(feature = "wasm-hooks")]
fn dispatcher_cache() -> &'static Mutex<DispatcherCacheEntries> {
    DISPATCHER_CACHE.get_or_init(|| Mutex::new(VecDeque::new()))
}

#[cfg(feature = "wasm-hooks")]
fn dispatcher_cache_get(key: &DispatcherCacheKey) -> Option<Arc<WasmComponentDispatcher>> {
    let mut guard = dispatcher_cache().lock().ok()?;
    let pos = guard.iter().position(|(k, _)| k == key)?;
    let entry = guard.remove(pos)?;
    let disp = Arc::clone(&entry.1);
    guard.push_back(entry);
    drop(guard);
    Some(disp)
}

#[cfg(feature = "wasm-hooks")]
fn dispatcher_cache_insert(
    key: DispatcherCacheKey,
    disp: Arc<WasmComponentDispatcher>,
) -> Arc<WasmComponentDispatcher> {
    let Ok(mut guard) = dispatcher_cache().lock() else {
        return disp;
    };
    if let Some(pos) = guard.iter().position(|(k, _)| *k == key)
        && let Some(entry) = guard.remove(pos)
    {
        let existing = Arc::clone(&entry.1);
        guard.push_back(entry);
        return existing;
    }
    while guard.len() >= MAX_DISPATCHER_CACHE_ENTRIES {
        guard.pop_front();
    }
    guard.push_back((key, Arc::clone(&disp)));
    disp
}

#[cfg(feature = "wasm-hooks")]
fn ide_wasm_cache_root() -> PathBuf {
    let absolute = |path: PathBuf| path.is_absolute().then_some(path);
    kayo_process::env_config::xdg_cache_home()
        .map(PathBuf::from)
        .and_then(absolute)
        .map(|cache| cache.join("kayo").join("ide-wasm"))
        .or_else(|| {
            std::env::home_dir()
                .and_then(absolute)
                .map(|home| home.join(".cache").join("kayo").join("ide-wasm"))
        })
        .unwrap_or_else(|| std::env::temp_dir().join("kayo-ide-wasm"))
}

#[cfg(feature = "wasm-hooks")]
fn toolchain_cache_key(rustc_ver: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    for part in [
        "kayo-ide-wasm-toolchain/2",
        rustc_ver,
        "wit-bindgen=0.57.1",
        RUNTIME,
        FLOAT,
    ] {
        kayo_cas_core::update_len_prefixed(&mut hasher, part.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

#[cfg(feature = "wasm-hooks")]
fn component_cache_key(lib_rs: &str, shim_rs: &str, rustc_ver: &str) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    kayo_cas_core::update_len_prefixed(&mut hasher, b"kayo-ide-wasm-component/3");
    kayo_cas_core::update_len_prefixed(&mut hasher, lib_rs.as_bytes());
    kayo_cas_core::update_len_prefixed(&mut hasher, shim_rs.as_bytes());
    kayo_cas_core::update_len_prefixed(&mut hasher, RUNTIME.as_bytes());
    kayo_cas_core::update_len_prefixed(&mut hasher, FLOAT.as_bytes());
    kayo_cas_core::update_len_prefixed(&mut hasher, IDE_PROVIDER_WIT.as_bytes());
    kayo_cas_core::update_len_prefixed(
        &mut hasher,
        WasmProfile::IDE_COMPONENT.describe().as_bytes(),
    );
    kayo_cas_core::update_len_prefixed(&mut hasher, rustc_ver.as_bytes());
    *hasher.finalize().as_bytes()
}

#[cfg(feature = "wasm-hooks")]
fn find_prefixed_rlib(dir: &Path, crate_name: &str) -> Option<PathBuf> {
    let exact = dir.join(format!("lib{crate_name}.rlib"));
    if exact.is_file() {
        return Some(exact);
    }
    let prefix = format!("lib{crate_name}-");
    let mut matches: Vec<PathBuf> = fs::read_dir(dir)
        .ok()?
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| {
            path.is_file()
                && path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|name| {
                        name.starts_with(&prefix)
                            && std::path::Path::new(name)
                                .extension()
                                .is_some_and(|ext| ext.eq_ignore_ascii_case("rlib"))
                    })
        })
        .collect();
    matches.sort();
    matches.into_iter().next()
}

#[cfg(feature = "wasm-hooks")]
fn stage_artifacts_recursive(src_dir: &Path, dst_dir: &Path, extensions: &[&str]) -> Result<(), String> {
    if !src_dir.is_dir() {
        return Ok(());
    }
    let entries = fs::read_dir(src_dir).map_err(|e| format!("read {}: {e}", src_dir.display()))?;
    for entry in entries.flatten() {
        let path = entry.path();
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_dir() {
            if entry
                .file_name()
                .to_str()
                .is_some_and(|n| n == "incremental" || n == "examples")
            {
                continue;
            }
            stage_artifacts_recursive(&path, dst_dir, extensions)?;
        } else if ft.is_file()
            && path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|ext| extensions.iter().any(|want| ext.eq_ignore_ascii_case(want)))
            && let Some(file_name) = path.file_name()
        {
            let dest = dst_dir.join(file_name);
            let tmp_dest = dst_dir.join(format!(
                ".{}.tmp.{}",
                file_name.to_string_lossy(),
                std::process::id()
            ));
            if let Err(e) = fs::copy(&path, &tmp_dest) {
                let _ = fs::remove_file(&tmp_dest);
                return Err(format!(
                    "stage {} -> {}: {e}",
                    path.display(),
                    dest.display()
                ));
            }
            if let Err(e) = fs::rename(&tmp_dest, &dest) {
                let _ = fs::remove_file(&tmp_dest);
                return Err(format!(
                    "publish {} -> {}: {e}",
                    tmp_dest.display(),
                    dest.display()
                ));
            }
        }
    }
    Ok(())
}

#[cfg(feature = "wasm-hooks")]
fn build_wasm_toolchain_stub(
    tc_dir: &Path,
    target_dir: &Path,
    target_deps_dir: &Path,
    host_deps_dir: &Path,
) -> Result<(), String> {
    let rt_src_dir = tc_dir.join("rt/src");
    let stub_src_dir = tc_dir.join("stub/src");
    fs::create_dir_all(&rt_src_dir).map_err(|e| format!("create rt/src: {e}"))?;
    fs::create_dir_all(&stub_src_dir).map_err(|e| format!("create stub/src: {e}"))?;

    fs::write(
        tc_dir.join("rt/Cargo.toml"),
        "[package]\nname = \"kayo-native-rt\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .map_err(|e| format!("write rt Cargo.toml: {e}"))?;
    fs::write(rt_src_dir.join("lib.rs"), RUNTIME)
        .map_err(|e| format!("write rt lib.rs: {e}"))?;
    fs::write(rt_src_dir.join("float.rs"), FLOAT)
        .map_err(|e| format!("write rt float.rs: {e}"))?;

    let stub_cargo = "[package]\n\
        name = \"kayo-ide-wasm-deps-stub\"\n\
        version = \"0.1.0\"\n\
        edition = \"2024\"\n\n\
        [lib]\n\
        crate-type = [\"rlib\"]\n\n\
        [workspace]\n\n\
        [dependencies]\n\
        kayo-native-rt = { path = \"../rt\" }\n\
        wit-bindgen = \"0.57.1\"\n\n\
        [profile.release]\n\
        opt-level = 2\n\
        panic = \"abort\"\n";
    let stub_manifest = tc_dir.join("stub/Cargo.toml");
    fs::write(&stub_manifest, stub_cargo).map_err(|e| format!("write stub Cargo.toml: {e}"))?;
    fs::write(
        stub_src_dir.join("lib.rs"),
        "pub use kayo_native_rt;\npub use wit_bindgen;\n",
    )
    .map_err(|e| format!("write stub lib.rs: {e}"))?;

    let output = kayo_process::run(
        &kayo_process::ProcessSpec::new("cargo")
            .current_dir(tc_dir.join("stub"))
            .env("RUSTC_WRAPPER", "")
            .env("RUSTFLAGS", "")
            .env("CARGO_ENCODED_RUSTFLAGS", "")
            .env("CARGO_TARGET_DIR", target_dir.to_string_lossy().as_ref())
            .args([
                "build",
                "--offline",
                "--target",
                "wasm32-unknown-unknown",
                "--release",
                "--manifest-path",
            ])
            .arg(&stub_manifest)
            .timeout(Duration::from_secs(300)),
    )
    .map_err(|e| format!("failed to run cargo for wasm32 stub toolchain: {e}"))?;

    if !output.success() {
        return Err(format!(
            "cargo wasm32 stub toolchain build failed:\n{}",
            output.stderr_lossy()
        ));
    }

    fs::create_dir_all(target_deps_dir).map_err(|e| format!("create deps-target dir: {e}"))?;
    fs::create_dir_all(host_deps_dir).map_err(|e| format!("create deps-host dir: {e}"))?;
    stage_artifacts_recursive(
        &target_dir.join("wasm32-unknown-unknown/release"),
        target_deps_dir,
        &["rlib", "rmeta"],
    )?;
    stage_artifacts_recursive(
        &target_dir.join("release"),
        host_deps_dir,
        &["so", "dylib", "dll", "rlib"],
    )?;
    Ok(())
}

#[cfg(feature = "wasm-hooks")]
fn ensure_wasm_toolchain_cache() -> Result<WasmToolchainCache, String> {
    if let Ok(guard) = TOOLCHAIN_CACHE.lock()
        && let Some(cached) = guard.as_ref()
    {
        return Ok(cached.clone());
    }

    let rustc = kayo_process::tools::resolved_rustc().ok_or("rustc not found")?;
    let tc_root = ide_wasm_cache_root().join("toolchain");
    fs::create_dir_all(&tc_root).map_err(|e| format!("create toolchain cache dir: {e}"))?;
    let tc_key = toolchain_cache_key(&rustc.version_verbose);
    let tc_dir = tc_root.join(&tc_key);
    let lock_path = tc_root.join(format!("{tc_key}.lock"));
    let lock_file = fs::File::options()
        .create(true)
        .append(true)
        .open(&lock_path)
        .map_err(|e| format!("open toolchain lock: {e}"))?;
    lock_file
        .lock()
        .map_err(|e| format!("lock toolchain cache: {e}"))?;

    let target_dir = tc_dir.join("target");
    let target_deps_dir = tc_dir.join("deps-target");
    let host_deps_dir = tc_dir.join("deps-host");
    let ready_marker = tc_dir.join("READY");

    let needs_build = !ready_marker.is_file()
        || find_prefixed_rlib(&target_deps_dir, "kayo_native_rt").is_none()
        || find_prefixed_rlib(&target_deps_dir, "wit_bindgen").is_none()
        || !host_deps_dir.is_dir();

    if needs_build {
        let _ = fs::remove_file(&ready_marker);
        if target_deps_dir.exists() {
            fs::remove_dir_all(&target_deps_dir)
                .map_err(|e| format!("clean {}: {e}", target_deps_dir.display()))?;
        }
        if host_deps_dir.exists() {
            fs::remove_dir_all(&host_deps_dir)
                .map_err(|e| format!("clean {}: {e}", host_deps_dir.display()))?;
        }
        build_wasm_toolchain_stub(&tc_dir, &target_dir, &target_deps_dir, &host_deps_dir)?;
        if find_prefixed_rlib(&target_deps_dir, "kayo_native_rt").is_none() {
            return Err(format!(
                "missing libkayo_native_rt rlib in {}",
                target_deps_dir.display()
            ));
        }
        if find_prefixed_rlib(&target_deps_dir, "wit_bindgen").is_none() {
            return Err(format!(
                "missing libwit_bindgen rlib in {}",
                target_deps_dir.display()
            ));
        }
        let ready_tmp = tc_dir.join(format!(".READY.tmp.{}", std::process::id()));
        if let Err(e) = fs::write(&ready_tmp, b"ok\n") {
            let _ = fs::remove_file(&ready_tmp);
            return Err(format!("write READY temp marker: {e}"));
        }
        if let Err(e) = fs::rename(&ready_tmp, &ready_marker) {
            let _ = fs::remove_file(&ready_tmp);
            return Err(format!("publish READY marker: {e}"));
        }
    }

    let kayo_native_rt_rlib = find_prefixed_rlib(&target_deps_dir, "kayo_native_rt")
        .ok_or_else(|| format!("missing libkayo_native_rt rlib in {}", target_deps_dir.display()))?;
    let wit_bindgen_rlib = find_prefixed_rlib(&target_deps_dir, "wit_bindgen")
        .ok_or_else(|| format!("missing libwit_bindgen rlib in {}", target_deps_dir.display()))?;

    let cache = WasmToolchainCache {
        rustc_path: rustc.path.clone(),
        rustc_version: rustc.version_verbose.clone(),
        kayo_native_rt_rlib,
        wit_bindgen_rlib,
        target_deps_dir,
        host_deps_dir,
    };
    if let Ok(mut guard) = TOOLCHAIN_CACHE.lock() {
        *guard = Some(cache.clone());
    }
    drop(lock_file);
    Ok(cache)
}

#[cfg(feature = "wasm-hooks")]
fn prepare_wasm_sources(
    core: &CoreProgram,
    ide: &IdeManifestSpec,
) -> Result<(String, String), String> {
    let sliced = slice_pure_for_native(core)?;
    let program = sliced.executable().map_err(|e| e.to_string())?;
    let program = lower_grammarless_span_of(program)?;
    let program = program.as_ref();
    super::backend::check_tier_a_explicit_grammars(program, "native", "NativeBackend")
        .map_err(|e| e.to_string())?;
    let lib_rs = emit_json_runner_lib(program);
    validate_native_lib(program, &lib_rs).map_err(|e| format!("{e:?}"))?;
    let shim_rs = emit_ide_component_shim(program, ide);
    Ok((lib_rs, shim_rs))
}

#[cfg(feature = "wasm-hooks")]
fn compile_wasm_component_in_dir(
    tc: &WasmToolchainCache,
    tmp_dir: &Path,
    lib_rs: &str,
    shim_rs: &str,
) -> Result<Vec<u8>, String> {
    let lib_path = tmp_dir.join("libspec.rs");
    let spec_rlib = tmp_dir.join("libspec.rlib");
    let shim_path = tmp_dir.join("shim.rs");
    let core_wasm_path = tmp_dir.join("ide_provider_core.wasm");

    fs::write(&lib_path, lib_rs).map_err(|e| format!("write libspec.rs: {e}"))?;
    fs::write(&shim_path, shim_rs).map_err(|e| format!("write shim.rs: {e}"))?;

    // Step 2a: compile `#![no_std] #![forbid(unsafe_code)]` spec library with `-F unsafe-code`.
    let spec_out = kayo_process::run(
        &kayo_process::ProcessSpec::new(&tc.rustc_path)
            .env("RUSTC_WRAPPER", "")
            .args([
                "--target",
                "wasm32-unknown-unknown",
                "--edition=2024",
                "--crate-name=spec",
                "--crate-type=rlib",
                "-F",
                "unsafe-code",
                "-C",
                "opt-level=2",
                "-C",
                "panic=abort",
                "--extern",
            ])
            .arg(format!(
                "kayo_native_rt={}",
                tc.kayo_native_rt_rlib.display()
            ))
            .args(["-L", &format!("dependency={}", tc.target_deps_dir.display())])
            .arg("-o")
            .arg(&spec_rlib)
            .arg(&lib_path)
            .timeout(Duration::from_secs(300)),
    )
    .map_err(|e| format!("failed to invoke rustc for libspec.rlib: {e}"))?;

    if !spec_out.success() {
        return Err(format!(
            "rustc libspec.rlib (wasm32) failed:\n{}",
            spec_out.stderr_lossy()
        ));
    }

    // Step 2b: compile `std` WIT component adapter shim (without `-F unsafe-code` so wit-bindgen
    // canonical ABI glue compiles cleanly).
    let shim_out = kayo_process::run(
        &kayo_process::ProcessSpec::new(&tc.rustc_path)
            .env("RUSTC_WRAPPER", "")
            .env("CARGO_MANIFEST_DIR", tmp_dir)
            .args([
                "--target",
                "wasm32-unknown-unknown",
                "--edition=2024",
                "--crate-name=kayo_ide_provider_shim",
                "--crate-type=cdylib",
                "-C",
                "opt-level=2",
                "-C",
                "panic=abort",
                "--extern",
            ])
            .arg(format!("spec={}", spec_rlib.display()))
            .arg("--extern")
            .arg(format!("wit_bindgen={}", tc.wit_bindgen_rlib.display()))
            .arg("--extern")
            .arg(format!(
                "kayo_native_rt={}",
                tc.kayo_native_rt_rlib.display()
            ))
            .args(["-L", &format!("dependency={}", tc.target_deps_dir.display())])
            .args(["-L", &format!("dependency={}", tc.host_deps_dir.display())])
            .arg("-o")
            .arg(&core_wasm_path)
            .arg(&shim_path)
            .timeout(Duration::from_secs(300)),
    )
    .map_err(|e| format!("failed to invoke rustc for shim.rs: {e}"))?;

    if !shim_out.success() {
        return Err(format!(
            "rustc shim.rs (wasm32 cdylib) failed:\n{}",
            shim_out.stderr_lossy()
        ));
    }

    // Step 2c: wrap core Wasm module into a self-contained WebAssembly Component.
    let core_bytes = fs::read(&core_wasm_path).map_err(|e| format!("read core wasm: {e}"))?;
    kayo_hooks::componentize_core_module(&core_bytes)
        .map_err(|e| format!("componentize core module: {e}"))
}

#[cfg(feature = "wasm-hooks")]
fn build_or_load_component_bytes(
    core: &CoreProgram,
    ide: &IdeManifestSpec,
) -> Result<Vec<u8>, String> {
    let version = rustc_version().ok_or("rustc unavailable")?;
    let (lib_rs, shim_rs) = prepare_wasm_sources(core, ide)?;
    let cache_key = component_cache_key(&lib_rs, &shim_rs, version);
    build_or_load_component_bytes_with_sources(cache_key, &lib_rs, &shim_rs)
}

#[cfg(feature = "wasm-hooks")]
fn build_or_load_component_bytes_with_sources(
    cache_key: [u8; 32],
    lib_rs: &str,
    shim_rs: &str,
) -> Result<Vec<u8>, String> {
    let hex_key = blake3::Hash::from_bytes(cache_key).to_hex().to_string();

    let comp_dir = ide_wasm_cache_root().join("components");
    let cached_wasm = comp_dir.join(format!("{hex_key}.wasm"));
    if cached_wasm.is_file()
        && let Ok(bytes) = fs::read(&cached_wasm)
    {
        return Ok(bytes);
    }

    let tc = ensure_wasm_toolchain_cache()?;
    fs::create_dir_all(&comp_dir).map_err(|e| format!("create component cache dir: {e}"))?;
    let lock_path = comp_dir.join(format!("{hex_key}.lock"));
    let lock_file = fs::File::options()
        .create(true)
        .append(true)
        .open(&lock_path)
        .map_err(|e| format!("open component lock: {e}"))?;
    lock_file
        .lock()
        .map_err(|e| format!("lock component cache: {e}"))?;

    if cached_wasm.is_file()
        && let Ok(bytes) = fs::read(&cached_wasm)
    {
        return Ok(bytes);
    }

    let tmp = tempfile::tempdir_in(&comp_dir).map_err(|e| format!("create temp build dir: {e}"))?;
    let component_bytes = compile_wasm_component_in_dir(&tc, tmp.path(), lib_rs, shim_rs)?;

    // Step 2d: atomically publish `.wasm` component bytes to disk cache.
    let staged = tmp.path().join("component.wasm");
    fs::write(&staged, &component_bytes).map_err(|e| format!("write staged component: {e}"))?;
    if let Err(err) = fs::rename(&staged, &cached_wasm)
        && !cached_wasm.is_file()
    {
        return Err(format!("publish cached wasm component: {err}"));
    }

    drop(lock_file);
    let _ = tc.rustc_version;
    Ok(component_bytes)
}

#[cfg(feature = "wasm-hooks")]
fn load_or_build_dispatcher(
    core: &CoreProgram,
    ide: &IdeManifestSpec,
    requested_max_memory: usize,
) -> Result<Arc<WasmComponentDispatcher>, String> {
    let version = rustc_version().ok_or("rustc unavailable")?;
    let (lib_rs, shim_rs) = prepare_wasm_sources(core, ide)?;
    let cache_key = component_cache_key(&lib_rs, &shim_rs, version);
    let pool_cap = requested_max_memory.max(DEFAULT_MAX_MEMORY_BYTES);
    let key = (cache_key, pool_cap);

    if let Some(disp) = dispatcher_cache_get(&key) {
        return Ok(disp);
    }

    let bytes = build_or_load_component_bytes_with_sources(cache_key, &lib_rs, &shim_rs)?;
    let pool = GuestPoolConfig {
        max_instances: 4,
        max_memory_bytes: pool_cap,
        fallback_to_ondemand: true,
        fuel_per_call: DEFAULT_IDE_WASM_FUEL_PER_CALL,
    };
    let disp = Arc::new(
        WasmComponentDispatcher::from_wasm_bytes_with_profile(
            &bytes,
            WasmProfile::IDE_COMPONENT,
            pool,
        )
        .map_err(|e| format!("load wasm IDE component dispatcher: {e}"))?,
    );

    Ok(dispatcher_cache_insert(key, disp))
}

// ============================================================================
// WIT Shim Codegen (`shim.rs`)
// ============================================================================

#[cfg(feature = "wasm-hooks")]
#[expect(
    clippy::too_many_lines,
    reason = "emits complete self-contained std WIT component adapter crate"
)]
fn emit_ide_component_shim(core: &CoreProgram, ide: &IdeManifestSpec) -> String {
    let types = native_types(core);
    let mut out = String::with_capacity(16 * 1024);

    out.push_str("// Generated by `kayo-lang-verify` ide_wasm builder.\n");
    out.push_str("#![allow(dead_code, unused_imports, unused_variables, unused_mut, non_snake_case, clippy::all)]\n\n");
    out.push_str("use std::collections::{BTreeMap, BTreeSet};\n");
    out.push_str("use std::sync::Arc;\n");
    out.push_str("use spec::KayoJson;\n\n");

    let _ = writeln!(
        out,
        "wit_bindgen::generate!({{\n    inline: {IDE_PROVIDER_WIT:?},\n    world: \"ide-provider\",\n}});\n"
    );
    out.push_str(
        "use exports::kayo::ide_provider::provider::{\n\
         \x20   ByteSpan, Diag, DocInput, Guest, Hover, RelatedInfo, SemanticOutput, SymRef, Symbol,\n\
         };\n\n",
    );

    out.push_str(SHIM_JSON_AND_PROJECTOR_PRELUDE);

    // Emit Decode impls for all entry-compatible functions and queries.
    let fn_entries: Vec<_> = core
        .fns
        .iter()
        .filter(|f| fn_is_wasm_entry(core, f))
        .collect();
    let query_entries: Vec<_> = core
        .queries
        .iter()
        .filter(|q| query_is_wasm_entry(core, q))
        .collect();
    let mut data = DataTypes::default();
    for param in fn_entries
        .iter()
        .flat_map(|f| &f.params)
        .chain(query_entries.iter().flat_map(|q| &q.params))
    {
        data.add(core, &param.ty);
    }
    data.emit(core, &mut out);

    // Emit query/fn dispatch function for `eval-query`.
    out.push_str(
        "\nfn dispatch_eval(name: &str, args: &[Arg], hooks: &spec::__KayoHooks) -> Option<Result<String, &'static str>> {\n\
         \x20   match (name, args) {\n",
    );
    for q in &query_entries {
        let params: Vec<_> = (0..q.params.len()).map(|i| format!("a{i}")).collect();
        let mut call_args: Vec<_> = params
            .iter()
            .map(|a| format!("Decode::decode({a})?"))
            .collect();
        call_args.push("hooks".to_owned());
        let key = format!("query::{}", q.name);
        let _ = writeln!(
            out,
            "        ({key:?}, [{}]) => Some(spec::{}({}).map(|v| {{ let mut s = String::new(); v.kayo_json(&mut s); s }})),",
            params.join(", "),
            prefixed_ident("__kayo_query_", &q.name),
            call_args.join(", "),
        );
    }
    for f in &fn_entries {
        let params: Vec<_> = (0..f.params.len()).map(|i| format!("a{i}")).collect();
        let mut call_args: Vec<_> = params
            .iter()
            .map(|a| format!("Decode::decode({a})?"))
            .collect();
        pass_owned_args(&types, &f.name, &mut call_args);
        call_args.push("hooks".to_owned());
        if f.decreases.is_some() {
            call_args.push("None".to_owned());
        }
        let key = format!("fn::{}", f.name);
        let _ = writeln!(
            out,
            "        ({key:?}, [{}]) => Some(spec::{}({}).map(|v| {{ let mut s = String::new(); v.kayo_json(&mut s); s }})),",
            params.join(", "),
            prefixed_ident("__kayo_fn_", &f.name),
            call_args.join(", "),
        );
    }
    out.push_str("        _ => None,\n    }\n}\n\n");

    let diag_hook = ide.diag.as_deref().and_then(|n| resolve_hook(core, n));
    let sym_hook = ide.symbols.as_deref().and_then(|n| resolve_hook(core, n));
    let ref_hook = ide.refs.as_deref().and_then(|n| resolve_hook(core, n));
    let hover_hook = ide.hover.as_deref().and_then(|n| resolve_hook(core, n));

    out.push_str("struct KayoIdeProviderComponent;\n\n");
    out.push_str("impl Guest for KayoIdeProviderComponent {\n");

    // `analyze`
    out.push_str(
        "    fn analyze(docs: Vec<DocInput>, hook_mask: u8) -> Result<SemanticOutput, String> {\n",
    );
    out.push_str("        let hooks = spec::__KayoHooks::__evaluation();\n");
    out.push_str("        let mut diagnostics: Vec<Diag> = Vec::new();\n");
    out.push_str("        let mut symbols: Vec<Symbol> = Vec::new();\n");
    out.push_str("        let mut refs: Vec<SymRef> = Vec::new();\n");
    if let Some(h) = &diag_hook {
        out.push_str("        if (hook_mask & 1) != 0 {\n");
        emit_analyze_hook_call(&mut out, core, &types, h, "diagnostics", "project_diags");
        out.push_str("        }\n");
    }
    if let Some(h) = &sym_hook {
        out.push_str("        if (hook_mask & 2) != 0 {\n");
        emit_analyze_hook_call(&mut out, core, &types, h, "symbols", "project_symbols");
        out.push_str("        }\n");
    }
    if let Some(h) = &ref_hook {
        out.push_str("        if (hook_mask & 4) != 0 {\n");
        emit_analyze_hook_call(&mut out, core, &types, h, "refs", "project_refs");
        out.push_str("        }\n");
    }
    out.push_str(
        "        Ok(SemanticOutput {\n\
         \x20           diagnostics,\n\
         \x20           symbols,\n\
         \x20           refs,\n\
         \x20           interface_digests: Vec::new(),\n\
         \x20       })\n\
         \x20   }\n\n",
    );

    // `hover_at`
    out.push_str(
        "    fn hover_at(docs: Vec<DocInput>, uri: String, byte_offset: u32) -> Result<Option<Hover>, String> {\n",
    );
    if let Some(h) = &hover_hook
        && let Some(shape) = classify_hover_shape(h)
    {
        out.push_str("        let hooks = spec::__KayoHooks::__evaluation();\n");
        out.push_str("        let Some(doc) = docs.iter().find(|d| d.uri == uri) else {\n");
        out.push_str("            return Ok(None);\n");
        out.push_str("        };\n");
        out.push_str("        let text = doc.text.clone();\n");
        out.push_str("        let (line, col) = line_col_at(&text, byte_offset as usize);\n");
        let mut arg_exprs: Vec<String> = match shape {
            HoverShape::FilesOffset(ty) => vec![
                "docs.iter().map(|d| (d.uri.clone(), d.text.clone())).collect::<Vec<(String, String)>>()".to_owned(),
                "uri.clone()".to_owned(),
                emit_int_expr("u64::from(byte_offset)", &ty),
            ],
            HoverShape::FilesLineCol(t1, t2) => vec![
                "docs.iter().map(|d| (d.uri.clone(), d.text.clone())).collect::<Vec<(String, String)>>()".to_owned(),
                "uri.clone()".to_owned(),
                emit_int_expr("line", &t1),
                emit_int_expr("col", &t2),
            ],
            HoverShape::TextOffset(ty) => vec![
                "text.clone()".to_owned(),
                emit_int_expr("u64::from(byte_offset)", &ty),
            ],
            HoverShape::TextLineCol(t1, t2) => vec![
                "text.clone()".to_owned(),
                emit_int_expr("line", &t1),
                emit_int_expr("col", &t2),
            ],
            HoverShape::UriTextOffset(ty) => vec![
                "uri.clone()".to_owned(),
                "text.clone()".to_owned(),
                emit_int_expr("u64::from(byte_offset)", &ty),
            ],
            HoverShape::UriTextLineCol(t1, t2) => vec![
                "uri.clone()".to_owned(),
                "text.clone()".to_owned(),
                emit_int_expr("line", &t1),
                emit_int_expr("col", &t2),
            ],
        };
        let call = format_spec_hook_call(core, &types, h, &mut arg_exprs);
        let _ = writeln!(
            out,
            "        let val = ({call}).map_err(|code| hooks.__format_err(code))?;"
        );
        out.push_str("        let mut raw = String::new();\n");
        out.push_str("        val.kayo_json(&mut raw);\n");
        out.push_str("        let jv = parse_jval(&raw).ok_or_else(|| String::from(\"invalid JSON from hover hook\"))?;\n");
        out.push_str("        Ok(project_hover(&jv, &docs, Some(uri.as_str())))\n");
    } else {
        out.push_str("        let _ = (docs, uri, byte_offset);\n");
        out.push_str("        Ok(None)\n");
    }
    out.push_str("    }\n\n");

    // `eval_query`
    out.push_str(
        "    fn eval_query(expr_src: String, _docs: Vec<DocInput>) -> Result<String, String> {\n\
         \x20       let hooks = spec::__KayoHooks::__evaluation();\n\
         \x20       let parsed = parse_arg(&expr_src).ok_or_else(|| String::from(\"invalid eval-query request\"))?;\n\
         \x20       let Arg::Array(items) = parsed else {\n\
         \x20           return Err(String::from(\"eval-query request must be a JSON array\"));\n\
         \x20       };\n\
         \x20       let [Arg::Text(name), rest @ ..] = items.as_slice() else {\n\
         \x20           return Err(String::from(\"eval-query request missing callee name\"));\n\
         \x20       };\n\
         \x20       let res = dispatch_eval(name, rest, &hooks).ok_or_else(|| format!(\"unsupported query `{name}`\"))?;\n\
         \x20       res.map_err(|code| hooks.__format_err(code))\n\
         \x20   }\n",
    );
    out.push_str("}\n\nexport!(KayoIdeProviderComponent);\n");
    out
}

#[cfg(feature = "wasm-hooks")]
fn format_spec_hook_call(
    core: &CoreProgram,
    types: &super::backend::native::types::TypeCtx,
    hook: &ResolvedHook,
    arg_exprs: &mut Vec<String>,
) -> String {
    match &hook.kind {
        HookKind::Query => {
            arg_exprs.push("&hooks".to_owned());
            format!(
                "spec::{}({})",
                prefixed_ident("__kayo_query_", &hook.canonical_name),
                arg_exprs.join(", ")
            )
        }
        HookKind::Fn => {
            pass_owned_args(types, &hook.canonical_name, arg_exprs);
            arg_exprs.push("&hooks".to_owned());
            if core
                .fns
                .iter()
                .find(|f| f.name == hook.canonical_name)
                .is_some_and(|f| f.decreases.is_some())
            {
                arg_exprs.push("None".to_owned());
            }
            format!(
                "spec::{}({})",
                prefixed_ident("__kayo_fn_", &hook.canonical_name),
                arg_exprs.join(", ")
            )
        }
        HookKind::MachineRule { .. } => {
            format!(
                "Err(spec::KayoErr::Refused({:?}))",
                format!("unsupported machine rule hook `{}`", hook.canonical_name)
            )
        }
    }
}

#[cfg(feature = "wasm-hooks")]
fn emit_analyze_hook_call(
    out: &mut String,
    core: &CoreProgram,
    types: &super::backend::native::types::TypeCtx,
    hook: &ResolvedHook,
    target_vec: &str,
    projector: &str,
) {
    let mode = classify_analyze_input_for(hook, |_| false, |_| false);
    let err_msg = format!("invalid JSON from analyze hook `{}`", hook.canonical_name);
    match mode {
        AnalyzeInputMode::FilesList => {
            out.push_str("        {\n");
            out.push_str(
                "            let files: Vec<(String, String)> = docs.iter().map(|d| (d.uri.clone(), d.text.clone())).collect();\n",
            );
            let mut args = vec!["files".to_owned()];
            let call = format_spec_hook_call(core, types, hook, &mut args);
            let _ = writeln!(
                out,
                "            let val = ({call}).map_err(|code| hooks.__format_err(code))?;"
            );
            out.push_str("            let mut raw = String::new();\n");
            out.push_str("            val.kayo_json(&mut raw);\n");
            let _ = writeln!(
                out,
                "            let jv = parse_jval(&raw).ok_or_else(|| String::from({err_msg:?}))?;"
            );
            let _ = writeln!(
                out,
                "            {target_vec}.extend({projector}(&jv, &docs, None)?);"
            );
            out.push_str("        }\n");
        }
        AnalyzeInputMode::DocText => {
            out.push_str("        for doc in &docs {\n");
            let mut args = vec!["doc.text.clone()".to_owned()];
            let call = format_spec_hook_call(core, types, hook, &mut args);
            let _ = writeln!(
                out,
                "            let val = ({call}).map_err(|code| hooks.__format_err(code))?;"
            );
            out.push_str("            let mut raw = String::new();\n");
            out.push_str("            val.kayo_json(&mut raw);\n");
            let _ = writeln!(
                out,
                "            let jv = parse_jval(&raw).ok_or_else(|| String::from({err_msg:?}))?;"
            );
            let _ = writeln!(
                out,
                "            {target_vec}.extend({projector}(&jv, &docs, Some(doc.uri.as_str()))?);"
            );
            out.push_str("        }\n");
        }
        AnalyzeInputMode::UriAndText => {
            out.push_str("        for doc in &docs {\n");
            let mut args = vec!["doc.uri.clone()".to_owned(), "doc.text.clone()".to_owned()];
            let call = format_spec_hook_call(core, types, hook, &mut args);
            let _ = writeln!(
                out,
                "            let val = ({call}).map_err(|code| hooks.__format_err(code))?;"
            );
            out.push_str("            let mut raw = String::new();\n");
            out.push_str("            val.kayo_json(&mut raw);\n");
            let _ = writeln!(
                out,
                "            let jv = parse_jval(&raw).ok_or_else(|| String::from({err_msg:?}))?;"
            );
            let _ = writeln!(
                out,
                "            {target_vec}.extend({projector}(&jv, &docs, Some(doc.uri.as_str()))?);"
            );
            out.push_str("        }\n");
        }
        AnalyzeInputMode::GrammarAst
        | AnalyzeInputMode::GrammarCst
        | AnalyzeInputMode::Unsupported => {}
    }
}

#[cfg(feature = "wasm-hooks")]
fn emit_int_expr(u64_expr: &str, ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::U8 => format!("({u64_expr} as u8)"),
        TypeExpr::U16 => format!("({u64_expr} as u16)"),
        TypeExpr::U32 => format!("({u64_expr} as u32)"),
        TypeExpr::I64 => format!("({u64_expr} as i64)"),
        TypeExpr::Int => format!("spec::KayoInt::from({u64_expr})"),
        TypeExpr::U256 => format!("spec::KayoU256::from_u64({u64_expr})"),
        _ => u64_expr.to_owned(),
    }
}

#[cfg(feature = "wasm-hooks")]
const SHIM_JSON_AND_PROJECTOR_PRELUDE: &str = r#"
fn line_col_at(src: &str, byte_offset: usize) -> (u64, u64) {
    let clamped = byte_offset.min(src.len());
    let mut line: u64 = 1;
    let mut col: u64 = 1;
    for (idx, ch) in src.char_indices() {
        if idx >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

// --- Lightweight RFC 8259 JSON parser for KayoJson structural projection ---

#[derive(Debug, Clone)]
enum JVal {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Float(f64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(Vec<(String, JVal)>),
}

impl JVal {
    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_u32(&self) -> Option<u32> {
        match self {
            Self::Uint(u) => u32::try_from(*u).ok(),
            Self::Int(i) => u32::try_from(*i).ok(),
            _ => None,
        }
    }

    fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Uint(u) => Some(*u),
            Self::Int(i) => u64::try_from(*i).ok(),
            _ => None,
        }
    }

    fn as_offset(&self) -> Option<u32> {
        self.as_u64().map(|n| u32::try_from(n).unwrap_or(u32::MAX))
    }

    fn as_obj(&self) -> Option<&[(String, JVal)]> {
        match self {
            Self::Obj(fs) => Some(fs.as_slice()),
            _ => None,
        }
    }

    fn as_arr(&self) -> Option<&[JVal]> {
        match self {
            Self::Arr(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }
}

fn obj_get<'a>(obj: &'a [(String, JVal)], key: &str) -> Option<&'a JVal> {
    obj.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

const JSON_WS: [char; 4] = [' ', '\t', '\r', '\n'];

fn j_hex(input: &mut &str) -> Option<u16> {
    let (digits, rest) = input.split_at_checked(4)?;
    if !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    *input = rest;
    u16::from_str_radix(digits, 16).ok()
}

fn j_str(input: &mut &str) -> Option<String> {
    let mut s = String::new();
    loop {
        let end = input.find(['"', '\\'])?;
        let (prefix, rest) = input.split_at(end);
        s.push_str(prefix);
        *input = &rest[1..];
        if rest.starts_with('"') {
            return Some(s);
        }
        let esc = input.chars().next()?;
        *input = &input[esc.len_utf8()..];
        s.push(match esc {
            '"' | '\\' | '/' => esc,
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            'b' => '\x08',
            'f' => '\x0c',
            'u' => {
                let first = j_hex(input)?;
                if (0xd800..=0xdbff).contains(&first) {
                    *input = input.strip_prefix("\\u")?;
                    char::decode_utf16([first, j_hex(input)?]).next()?.ok()?
                } else {
                    char::from_u32(first.into())?
                }
            }
            _ => return None,
        });
    }
}

fn j_take(input: &mut &str, tok: &str) -> bool {
    if let Some(rest) = input.trim_start_matches(JSON_WS).strip_prefix(tok) {
        *input = rest;
        true
    } else {
        false
    }
}

fn j_parse_val(input: &mut &str, depth: usize) -> Option<JVal> {
    if depth > 512 {
        return None;
    }
    *input = input.trim_start_matches(JSON_WS);
    if j_take(input, "null") {
        Some(JVal::Null)
    } else if j_take(input, "true") {
        Some(JVal::Bool(true))
    } else if j_take(input, "false") {
        Some(JVal::Bool(false))
    } else if j_take(input, "\"") {
        Some(JVal::Str(j_str(input)?))
    } else if j_take(input, "[") {
        let mut items = Vec::new();
        if !j_take(input, "]") {
            loop {
                items.push(j_parse_val(input, depth + 1)?);
                if j_take(input, "]") {
                    break;
                }
                if !j_take(input, ",") {
                    return None;
                }
            }
        }
        Some(JVal::Arr(items))
    } else if j_take(input, "{") {
        let mut fields = Vec::new();
        if !j_take(input, "}") {
            loop {
                if !j_take(input, "\"") {
                    return None;
                }
                let k = j_str(input)?;
                if !j_take(input, ":") {
                    return None;
                }
                let v = j_parse_val(input, depth + 1)?;
                fields.push((k, v));
                if j_take(input, "}") {
                    break;
                }
                if !j_take(input, ",") {
                    return None;
                }
            }
        }
        Some(JVal::Obj(fields))
    } else {
        let end = input
            .find(|c: char| !matches!(c, '0'..='9' | '-' | '+' | '.' | 'e' | 'E'))
            .unwrap_or(input.len());
        if end == 0 {
            return None;
        }
        let num = &input[..end];
        *input = &input[end..];
        if let Ok(u) = num.parse::<u64>() {
            Some(JVal::Uint(u))
        } else if let Ok(i) = num.parse::<i64>() {
            Some(JVal::Int(i))
        } else if let Ok(f) = num.parse::<f64>() {
            Some(JVal::Float(f))
        } else {
            None
        }
    }
}

fn parse_jval(src: &str) -> Option<JVal> {
    let mut rest = src;
    let val = j_parse_val(&mut rest, 0)?;
    rest.trim_start_matches(JSON_WS).is_empty().then_some(val)
}

fn unwrap_opt(v: &JVal) -> Option<&JVal> {
    match v {
        JVal::Null => None,
        JVal::Str(s) if s == "None" => None,
        JVal::Obj(fs) if fs.len() == 1 && fs[0].0 == "Some" => Some(&fs[0].1),
        other => Some(other),
    }
}

fn extract_opt_str(v: Option<&JVal>) -> Option<String> {
    unwrap_opt(v?)?.as_str().map(str::to_owned)
}

fn byte_offset_at(src: &str, line: u32, col: u32) -> u32 {
    let target_line = line.saturating_sub(1);
    let mut cur_line: u32 = 0;
    let mut line_start: usize = 0;
    if target_line > 0 {
        let mut found = false;
        for (idx, b) in src.bytes().enumerate() {
            if b == b'\n' {
                cur_line += 1;
                if cur_line == target_line {
                    line_start = idx + 1;
                    found = true;
                    break;
                }
            }
        }
        if !found {
            return u32::try_from(src.len()).unwrap_or(u32::MAX);
        }
    }
    let line_end = src[line_start..]
        .find('\n')
        .map_or(src.len(), |rel| line_start + rel);
    let steps = col.saturating_sub(1) as usize;
    let byte_off = src[line_start..line_end]
        .char_indices()
        .nth(steps)
        .map_or(line_end, |(rel, _)| line_start + rel);
    u32::try_from(byte_off).unwrap_or(u32::MAX)
}

fn doc_text_for<'a>(
    docs: &'a [DocInput],
    uri: Option<&str>,
    default_uri: Option<&str>,
) -> Option<&'a str> {
    if let Some(u) = uri
        && !u.is_empty()
    {
        return docs.iter().find(|d| d.uri == u).map(|d| d.text.as_str());
    }
    if let Some(u) = default_uri
        && let Some(d) = docs.iter().find(|d| d.uri == u)
    {
        return Some(d.text.as_str());
    }
    if docs.len() == 1 {
        return Some(docs[0].text.as_str());
    }
    None
}

// `byte-span` cannot carry a line/col range without document text; such spans are unresolved here.
fn extract_span_val(v: &JVal, doc_text: Option<&str>) -> Option<ByteSpan> {
    let v = unwrap_opt(v)?;
    match v {
        JVal::Obj(fs) => {
            if let (Some(sl), Some(sc), Some(el), Some(ec)) = (
                obj_get(fs, "start_line").and_then(JVal::as_u32),
                obj_get(fs, "start_col").and_then(JVal::as_u32),
                obj_get(fs, "end_line").and_then(JVal::as_u32),
                obj_get(fs, "end_col").and_then(JVal::as_u32),
            ) {
                let text = doc_text?;
                let start = byte_offset_at(text, sl.max(1), sc.max(1));
                let end = byte_offset_at(text, el.max(1), ec.max(1));
                return Some(ByteSpan {
                    start,
                    end: end.max(start),
                });
            }
            if let Some(start) = obj_get(fs, "start")
                .or_else(|| obj_get(fs, "start_byte"))
                .and_then(JVal::as_offset)
            {
                let end = obj_get(fs, "end")
                    .or_else(|| obj_get(fs, "end_byte"))
                    .and_then(JVal::as_offset)
                    .unwrap_or(start);
                if start == 0
                    && end == 0
                    && let Some(line) = obj_get(fs, "line").and_then(JVal::as_u32)
                {
                    let col = obj_get(fs, "col").and_then(JVal::as_u32).unwrap_or(1);
                    if (line > 1 || col > 1)
                        && let Some(text) = doc_text
                    {
                        let off = byte_offset_at(text, line.max(1), col.max(1));
                        return Some(ByteSpan { start: off, end: off });
                    }
                }
                return Some(ByteSpan {
                    start,
                    end: end.max(start),
                });
            }
            None
        }
        JVal::Arr(xs) if xs.len() >= 2 => {
            let start = xs[0].as_offset()?;
            let end = xs[1].as_offset()?;
            Some(ByteSpan { start, end: end.max(start) })
        }
        _ => None,
    }
}

fn extract_span_field(
    obj: &[(String, JVal)],
    field: &str,
    doc_text: Option<&str>,
) -> Option<ByteSpan> {
    if let Some(sv) = obj_get(obj, field)
        && let Some(sp) = extract_span_val(sv, doc_text)
    {
        return Some(sp);
    }
    if field == "span" {
        if let Some(start) = obj_get(obj, "start").and_then(JVal::as_offset) {
            let end = obj_get(obj, "end").and_then(JVal::as_offset).unwrap_or(start);
            if start == 0
                && end == 0
                && let Some(line) = obj_get(obj, "line").and_then(JVal::as_u32)
            {
                let col = obj_get(obj, "col").and_then(JVal::as_u32).unwrap_or(1);
                if (line > 1 || col > 1)
                    && let Some(text) = doc_text
                {
                    let off = byte_offset_at(text, line.max(1), col.max(1));
                    return Some(ByteSpan { start: off, end: off });
                }
            }
            return Some(ByteSpan { start, end: end.max(start) });
        }
    }
    None
}

fn extract_severity(v: Option<&JVal>) -> String {
    let Some(v) = v.and_then(unwrap_opt) else {
        return String::from("error");
    };
    if let Some(s) = v.as_str() {
        return s.to_owned();
    }
    if let Some(obj) = v.as_obj()
        && let Some(var) = obj_get(obj, "variant").and_then(JVal::as_str)
    {
        return var.to_owned();
    }
    match v.as_u64() {
        Some(2) => String::from("warning"),
        Some(3 | 4) => String::from("information"),
        _ => String::from("error"),
    }
}

fn validate_array_or_null<'a>(v: &'a JVal, hook_role: &str) -> Result<Option<&'a [JVal]>, String> {
    match unwrap_opt(v) {
        None => Ok(None),
        Some(JVal::Arr(items)) => Ok(Some(items.as_slice())),
        Some(_) => Err(format!(
            "IDE `{hook_role}` hook returned malformed non-array value"
        )),
    }
}

fn project_diags(v: &JVal, docs: &[DocInput], default_uri: Option<&str>) -> Result<Vec<Diag>, String> {
    let Some(items) = validate_array_or_null(v, "diag")? else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let Some(obj) = unwrap_opt(item).and_then(JVal::as_obj) else {
            continue;
        };
        let Some(message) = obj_get(obj, "message").and_then(JVal::as_str) else {
            continue;
        };
        let uri = extract_opt_str(obj_get(obj, "uri"));
        let doc_text = doc_text_for(docs, uri.as_deref(), default_uri);
        let span = extract_span_field(obj, "span", doc_text).unwrap_or(ByteSpan { start: 0, end: 0 });
        let severity = extract_severity(obj_get(obj, "severity"));
        let code = extract_opt_str(obj_get(obj, "code"));
        let hint = extract_opt_str(obj_get(obj, "hint"));
        let related = obj_get(obj, "related")
            .and_then(unwrap_opt)
            .and_then(JVal::as_arr)
            .map(|rel_items| {
                rel_items
                    .iter()
                    .filter_map(|r| {
                        let robj = unwrap_opt(r)?.as_obj()?;
                        let rmsg = obj_get(robj, "message")?.as_str()?.to_owned();
                        let ruri = extract_opt_str(obj_get(robj, "uri"));
                        let rtext = doc_text_for(
                            docs,
                            ruri.as_deref().or(uri.as_deref()),
                            default_uri,
                        );
                        let rspan = extract_span_field(robj, "span", rtext)
                            .unwrap_or(ByteSpan { start: 0, end: 0 });
                        Some(RelatedInfo {
                            uri: ruri,
                            span: rspan,
                            message: rmsg,
                        })
                    })
                    .collect()
            })
            .unwrap_or_default();
        out.push(Diag {
            uri,
            span,
            severity,
            code,
            message: message.to_owned(),
            hint,
            related,
        });
    }
    Ok(out)
}

fn project_symbols(v: &JVal, docs: &[DocInput], default_uri: Option<&str>) -> Result<Vec<Symbol>, String> {
    let Some(items) = validate_array_or_null(v, "symbols")? else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let Some(obj) = unwrap_opt(item).and_then(JVal::as_obj) else {
            continue;
        };
        let Some(name) = obj_get(obj, "name").and_then(JVal::as_str) else {
            continue;
        };
        let uri = extract_opt_str(obj_get(obj, "uri"));
        let doc_text = doc_text_for(docs, uri.as_deref(), default_uri);
        let kind = obj_get(obj, "kind")
            .and_then(JVal::as_str)
            .unwrap_or("symbol")
            .to_owned();
        let span = extract_span_field(obj, "span", doc_text).unwrap_or(ByteSpan { start: 0, end: 0 });
        let selection_span = extract_span_field(obj, "selection_span", doc_text);
        let detail = extract_opt_str(obj_get(obj, "detail"));
        let container = extract_opt_str(obj_get(obj, "container"));
        out.push(Symbol {
            uri,
            name: name.to_owned(),
            kind,
            span,
            selection_span,
            detail,
            container,
        });
    }
    Ok(out)
}

fn project_refs(v: &JVal, docs: &[DocInput], default_uri: Option<&str>) -> Result<Vec<SymRef>, String> {
    let Some(items) = validate_array_or_null(v, "refs")? else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let Some(obj) = unwrap_opt(item).and_then(JVal::as_obj) else {
            continue;
        };
        let use_uri = extract_opt_str(obj_get(obj, "use_uri"));
        let def_uri = extract_opt_str(obj_get(obj, "def_uri"));
        let use_text = doc_text_for(docs, use_uri.as_deref(), default_uri);
        let def_text = doc_text_for(
            docs,
            def_uri.as_deref().or(use_uri.as_deref()),
            default_uri,
        );
        let Some(use_span) = extract_span_field(obj, "use_span", use_text) else {
            continue;
        };
        let Some(def_span) = extract_span_field(obj, "def_span", def_text) else {
            continue;
        };
        out.push(SymRef {
            use_uri,
            use_span,
            def_uri,
            def_span,
            name: extract_opt_str(obj_get(obj, "name")),
            kind: extract_opt_str(obj_get(obj, "kind")),
        });
    }
    Ok(out)
}

fn project_hover(v: &JVal, docs: &[DocInput], default_uri: Option<&str>) -> Option<Hover> {
    let obj = unwrap_opt(v)?.as_obj()?;
    let markdown = obj_get(obj, "markdown")?.as_str()?.to_owned();
    let uri = extract_opt_str(obj_get(obj, "uri"));
    let doc_text = doc_text_for(docs, uri.as_deref(), default_uri);
    let span = extract_span_field(obj, "span", doc_text);
    Some(Hover {
        uri,
        span,
        markdown,
    })
}

// --- Tagged-JSON argument decoder for `eval-query` ---

enum Arg {
    Text(String),
    Bool(bool),
    Array(Vec<Arg>),
}

fn parse_arg_node(input: &mut &str, depth: usize) -> Option<Arg> {
    if depth > 4096 {
        return None;
    }
    if j_take(input, "\"") {
        Some(Arg::Text(j_str(input)?))
    } else if j_take(input, "true") {
        Some(Arg::Bool(true))
    } else if j_take(input, "false") {
        Some(Arg::Bool(false))
    } else if j_take(input, "[") {
        let mut items = Vec::new();
        if !j_take(input, "]") {
            loop {
                items.push(parse_arg_node(input, depth + 1)?);
                if j_take(input, "]") {
                    break;
                }
                if !j_take(input, ",") {
                    return None;
                }
            }
        }
        Some(Arg::Array(items))
    } else {
        None
    }
}

fn parse_arg(src: &str) -> Option<Arg> {
    let mut rest = src;
    let val = parse_arg_node(&mut rest, 0)?;
    rest.trim_start_matches(JSON_WS).is_empty().then_some(val)
}

trait Decode: Sized {
    fn decode(value: &Arg) -> Option<Self>;
}

fn tagged<'a>(value: &'a Arg, expected: &str) -> Option<&'a [Arg]> {
    let Arg::Array(items) = value else {
        return None;
    };
    let [Arg::Text(tag), rest @ ..] = items.as_slice() else {
        return None;
    };
    (tag == expected).then_some(rest)
}

fn tagged_text<'a>(value: &'a Arg, expected: &str) -> Option<&'a str> {
    let [Arg::Text(text)] = tagged(value, expected)? else {
        return None;
    };
    Some(text)
}

fn named<'a>(value: &'a Arg, tag: &str, name: &str) -> Option<&'a [Arg]> {
    let [Arg::Text(actual), rest @ ..] = tagged(value, tag)? else {
        return None;
    };
    (actual == name).then_some(rest)
}

fn field<T: Decode>(fields: &[Arg], index: usize, name: &str) -> Option<T> {
    let Arg::Array(pair) = fields.get(index)? else {
        return None;
    };
    let [Arg::Text(actual), value] = pair.as_slice() else {
        return None;
    };
    if actual != name {
        return None;
    }
    T::decode(value)
}

impl Decode for () {
    fn decode(value: &Arg) -> Option<Self> {
        tagged(value, "unit")?.is_empty().then_some(())
    }
}

impl Decode for String {
    fn decode(value: &Arg) -> Option<Self> {
        tagged_text(value, "str").map(str::to_owned)
    }
}

impl Decode for bool {
    fn decode(value: &Arg) -> Option<Self> {
        let [Arg::Bool(b)] = tagged(value, "bool")? else {
            return None;
        };
        Some(*b)
    }
}

macro_rules! decimal {
    ($($ty:ty: $tag:literal),*) => {$(
        impl Decode for $ty {
            fn decode(value: &Arg) -> Option<Self> {
                tagged_text(value, $tag)?.parse().ok()
            }
        }
    )*};
}

decimal!(u8: "u8", u16: "u16", u32: "u32", u64: "u64", i64: "i64", spec::KayoInt: "int");

impl Decode for spec::KayoU256 {
    fn decode(value: &Arg) -> Option<Self> {
        Self::from_dec_str(tagged_text(value, "u256")?)
    }
}

impl Decode for spec::KayoF32 {
    fn decode(value: &Arg) -> Option<Self> {
        let bits = u32::from_str_radix(tagged_text(value, "f32")?, 16).ok()?;
        Some(Self::from_bits(bits)).filter(|v| v.to_bits() == bits)
    }
}

impl Decode for spec::KayoF64 {
    fn decode(value: &Arg) -> Option<Self> {
        let bits = u64::from_str_radix(tagged_text(value, "f64")?, 16).ok()?;
        Some(Self::from_bits(bits)).filter(|v| v.to_bits() == bits)
    }
}

impl Decode for spec::KayoBytes {
    fn decode(value: &Arg) -> Option<Self> {
        let digits = tagged_text(value, "bytes")?.as_bytes();
        let (pairs, rest) = digits.as_chunks::<2>();
        if !rest.is_empty() {
            return None;
        }
        let nibble = |b: u8| char::from(b).to_digit(16);
        pairs
            .iter()
            .map(|&[hi, lo]| u8::try_from(nibble(hi)? * 16 + nibble(lo)?).ok())
            .collect::<Option<Vec<u8>>>()
            .map(Self)
    }
}

impl<T: Decode> Decode for Box<T> {
    fn decode(value: &Arg) -> Option<Self> {
        T::decode(value).map(Self::new)
    }
}

impl<T: Decode> Decode for Arc<T> {
    fn decode(value: &Arg) -> Option<Self> {
        T::decode(value).map(Self::new)
    }
}

impl<T: Decode> Decode for Option<T> {
    fn decode(value: &Arg) -> Option<Self> {
        if let Some(rest) = tagged(value, "none") {
            return rest.is_empty().then_some(None);
        }
        let [inner] = tagged(value, "some")? else {
            return None;
        };
        T::decode(inner).map(Some)
    }
}

impl<T: Decode, E: Decode> Decode for Result<T, E> {
    fn decode(value: &Arg) -> Option<Self> {
        if let Some([inner]) = tagged(value, "ok") {
            return T::decode(inner).map(Ok);
        }
        let [inner] = tagged(value, "err")? else {
            return None;
        };
        E::decode(inner).map(Err)
    }
}

impl<T: Decode> Decode for Vec<T> {
    fn decode(value: &Arg) -> Option<Self> {
        tagged(value, "list")?.iter().map(T::decode).collect()
    }
}

impl<T: Decode + Ord> Decode for BTreeSet<T> {
    fn decode(value: &Arg) -> Option<Self> {
        tagged(value, "set")?.iter().map(T::decode).collect()
    }
}

impl<K: Decode + Ord, V: Decode> Decode for BTreeMap<K, V> {
    fn decode(value: &Arg) -> Option<Self> {
        tagged(value, "map")?
            .iter()
            .map(|entry| {
                let Arg::Array(pair) = entry else {
                    return None;
                };
                let [k, v] = pair.as_slice() else {
                    return None;
                };
                Some((K::decode(k)?, V::decode(v)?))
            })
            .collect()
    }
}

impl<A: Decode, B: Decode> Decode for (A, B) {
    fn decode(value: &Arg) -> Option<Self> {
        let [a, b] = tagged(value, "tuple")? else {
            return None;
        };
        Some((A::decode(a)?, B::decode(b)?))
    }
}
"#;

// ============================================================================
// Spec Hook Resolution, Parameter Classification & Tagged-Val Encoding
// ============================================================================

#[cfg(feature = "wasm-hooks")]
#[derive(Debug, Clone, PartialEq, Eq)]
enum HookKind {
    Query,
    Fn,
    MachineRule { machine: String, rule: String },
}

#[cfg(feature = "wasm-hooks")]
#[derive(Debug, Clone, PartialEq, Eq)]
struct ResolvedHook {
    kind: HookKind,
    canonical_name: String,
    params: Vec<Param>,
}

#[cfg(feature = "wasm-hooks")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AnalyzeInputMode {
    FilesList,
    GrammarAst,
    GrammarCst,
    DocText,
    UriAndText,
    Unsupported,
}

#[cfg(feature = "wasm-hooks")]
impl AnalyzeInputMode {
    const fn is_direct(self) -> bool {
        matches!(self, Self::FilesList | Self::DocText | Self::UriAndText)
    }
}

#[cfg(feature = "wasm-hooks")]
enum HoverShape {
    FilesOffset(TypeExpr),
    FilesLineCol(TypeExpr, TypeExpr),
    TextOffset(TypeExpr),
    TextLineCol(TypeExpr, TypeExpr),
    UriTextOffset(TypeExpr),
    UriTextLineCol(TypeExpr, TypeExpr),
}

#[cfg(feature = "wasm-hooks")]
fn classify_analyze_input_for(
    hook: &ResolvedHook,
    is_grammar_ast: impl Fn(&TypeExpr) -> bool,
    is_cst_wrapper: impl Fn(&TypeExpr) -> bool,
) -> AnalyzeInputMode {
    match hook.params.as_slice() {
        [p] if is_files_list_type(&p.ty) => AnalyzeInputMode::FilesList,
        [p] if is_grammar_ast(&p.ty) => AnalyzeInputMode::GrammarAst,
        [p] if is_cst_wrapper(&p.ty) => AnalyzeInputMode::GrammarCst,
        [p] if matches!(p.ty, TypeExpr::Str) => AnalyzeInputMode::DocText,
        [p0, p1] if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str)) => {
            AnalyzeInputMode::UriAndText
        }
        _ => AnalyzeInputMode::Unsupported,
    }
}

#[cfg(feature = "wasm-hooks")]
fn classify_hover_shape(hook: &ResolvedHook) -> Option<HoverShape> {
    match hook.params.as_slice() {
        [p0, p1, p2]
            if is_files_list_type(&p0.ty)
                && matches!(p1.ty, TypeExpr::Str)
                && is_int_type(&p2.ty) =>
        {
            Some(HoverShape::FilesOffset(p2.ty.clone()))
        }
        [p0, p1, p2, p3]
            if is_files_list_type(&p0.ty)
                && matches!(p1.ty, TypeExpr::Str)
                && is_int_type(&p2.ty)
                && is_int_type(&p3.ty) =>
        {
            Some(HoverShape::FilesLineCol(p2.ty.clone(), p3.ty.clone()))
        }
        [p0, p1] if matches!(p0.ty, TypeExpr::Str) && is_int_type(&p1.ty) => {
            Some(HoverShape::TextOffset(p1.ty.clone()))
        }
        [p0, p1, p2]
            if matches!(p0.ty, TypeExpr::Str) && is_int_type(&p1.ty) && is_int_type(&p2.ty) =>
        {
            Some(HoverShape::TextLineCol(p1.ty.clone(), p2.ty.clone()))
        }
        [p0, p1, p2]
            if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str))
                && is_int_type(&p2.ty) =>
        {
            Some(HoverShape::UriTextOffset(p2.ty.clone()))
        }
        [p0, p1, p2, p3]
            if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str))
                && is_int_type(&p2.ty)
                && is_int_type(&p3.ty) =>
        {
            Some(HoverShape::UriTextLineCol(p2.ty.clone(), p3.ty.clone()))
        }
        _ => None,
    }
}

#[cfg(feature = "wasm-hooks")]
fn resolve_hook(core: &CoreProgram, raw_name: &str) -> Option<ResolvedHook> {
    let name = raw_name.trim();
    if name.is_empty() {
        return None;
    }
    if let Some(q) = resolve_decl_in_list(
        core,
        DeclNamespace::Query,
        name,
        &core.queries,
        |q| q.name.as_str(),
    ) {
        return Some(ResolvedHook {
            kind: HookKind::Query,
            canonical_name: q.name.clone(),
            params: q.params.clone(),
        });
    }
    if let Some(f) = resolve_decl_in_list(
        core,
        DeclNamespace::Value,
        name,
        &core.fns,
        |f| f.name.as_str(),
    ) {
        return Some(ResolvedHook {
            kind: HookKind::Fn,
            canonical_name: f.name.clone(),
            params: f.params.clone(),
        });
    }
    if let Some((machine_raw, rule_name)) = name.rsplit_once("::")
        && let Some(machine) = resolve_decl_in_list(
            core,
            DeclNamespace::Machine,
            machine_raw.trim(),
            &core.machines,
            |m| m.name.as_str(),
        )
        && let Some(rule) = machine
            .rules
            .iter()
            .find(|r| r.name == rule_name.trim() && r.else_of.is_none() && !r.is_autonomous())
    {
        let params = rule
            .input
            .iter()
            .chain(&rule.extra_inputs)
            .enumerate()
            .map(|(i, (pname, ty))| Param {
                name: pname.clone(),
                id: u32::try_from(i).unwrap_or(u32::MAX),
                ty: ty.clone(),
            })
            .collect();
        return Some(ResolvedHook {
            kind: HookKind::MachineRule {
                machine: machine.name.clone(),
                rule: rule.name.clone(),
            },
            canonical_name: format!("{}::{}", machine.name, rule.name),
            params,
        });
    }
    None
}

#[cfg(feature = "wasm-hooks")]
fn resolve_grammar<'a>(core: &'a CoreProgram, name: &str) -> Option<&'a CoreGrammar> {
    resolve_decl_in_list(
        core,
        DeclNamespace::Grammar,
        name.trim(),
        &core.grammars,
        |g| g.name.as_str(),
    )
}

#[cfg(feature = "wasm-hooks")]
fn resolve_decl_in_list<'a, T>(
    core: &CoreProgram,
    ns: DeclNamespace,
    raw: &str,
    items: &'a [T],
    item_name: impl Fn(&T) -> &str,
) -> Option<&'a T> {
    if let Some(found) = items.iter().find(|it| item_name(it) == raw) {
        return Some(found);
    }
    if let Some((mod_prefix, local)) = raw.rsplit_once("::") {
        let mangled = format!("{}__{local}", mod_prefix.replace("::", "__"));
        if let Some(found) = items.iter().find(|it| item_name(it) == mangled) {
            return Some(found);
        }
        let suffix = format!("::{mod_prefix}");
        if let Some(found) = items.iter().find(|it| {
            let cname = item_name(it);
            core.decl_modules.source_name(cname) == local
                && core
                    .decl_modules
                    .get(ns, cname)
                    .is_some_and(|owner| owner == mod_prefix || owner.ends_with(&suffix))
        }) {
            return Some(found);
        }
        return None;
    }
    let root_mod = core.modules.last().map(|m| m.id.as_str());
    let mut matches = items
        .iter()
        .filter(|it| core.decl_modules.source_name(item_name(it)) == raw);
    let first = matches.next()?;
    let second = matches.next();
    if second.is_none() {
        return Some(first);
    }
    if let Some(root) = root_mod {
        for cand in std::iter::once(first).chain(second).chain(matches) {
            if core
                .decl_modules
                .get(ns, item_name(cand))
                .is_some_and(|owner| owner == root)
            {
                return Some(cand);
            }
        }
    }
    Some(first)
}

#[cfg(feature = "wasm-hooks")]
fn is_any_grammar_param(core: &CoreProgram, ty: &TypeExpr) -> bool {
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

#[cfg(feature = "wasm-hooks")]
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

#[cfg(feature = "wasm-hooks")]
const fn is_int_type(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::Int
            | TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::I64
            | TypeExpr::U256
    )
}

#[cfg(feature = "wasm-hooks")]
fn parse_inline_call_query(raw: &str) -> Option<(&str, Vec<JsonValue>)> {
    let open = raw.find('(')?;
    let rest = raw.strip_suffix(')')?;
    let callee = raw[..open].trim();
    if callee.is_empty() {
        return None;
    }
    let arg_src = rest[open + 1..].trim();
    if arg_src.is_empty() {
        return Some((callee, Vec::new()));
    }
    let wrapped = format!("[{arg_src}]");
    let parsed: Vec<JsonValue> = serde_json::from_str(&wrapped).ok()?;
    Some((callee, parsed))
}

#[cfg(feature = "wasm-hooks")]
fn expr_has_span_of(expr: &Expr) -> bool {
    if matches!(
        expr,
        Expr::Call {
            target: CalleeTarget::Builtin(BuiltinOp::SpanOf),
            ..
        }
    ) {
        return true;
    }
    let mut found = false;
    super::core_ir::for_each_child(expr, &mut |child| {
        if !found && expr_has_span_of(child) {
            found = true;
        }
    });
    found
}

#[cfg(feature = "wasm-hooks")]
fn rewrite_grammarless_span_of(expr: &mut Expr) {
    super::core_ir::for_each_child_mut(expr, &mut rewrite_grammarless_span_of);
    if let Expr::Call {
        target: CalleeTarget::Builtin(BuiltinOp::SpanOf),
        args,
        ..
    } = expr
    {
        let span_ty = CoreTy::Struct("Span".to_owned(), Vec::new());
        let zero_span = Expr::StructLit {
            name: "Span".to_owned(),
            base: None,
            fields: vec![
                ("start".to_owned(), Expr::Int(0, CoreTy::Int(IntWidth::U64))),
                ("end".to_owned(), Expr::Int(0, CoreTy::Int(IntWidth::U64))),
                ("line".to_owned(), Expr::Int(0, CoreTy::Int(IntWidth::U64))),
                ("col".to_owned(), Expr::Int(0, CoreTy::Int(IntWidth::U64))),
            ],
            result_ty: span_ty.clone(),
        };
        let replacement = args
            .drain(..)
            .next()
            .map_or(zero_span.clone(), |arg| Expr::Let {
                pat: Pat::Wild,
                ty: None,
                value: Box::new(arg),
                body: Box::new(zero_span),
                result_ty: span_ty,
            });
        *expr = replacement;
    }
}

#[cfg(feature = "wasm-hooks")]
fn lower_grammarless_span_of(core: &CoreProgram) -> Result<Cow<'_, CoreProgram>, String> {
    if !core.grammars.is_empty() || core.structs.iter().any(|s| s.name == "Cst") {
        return Ok(Cow::Borrowed(core));
    }
    let mut has_span_of = false;
    core.for_each_expr(|e| {
        if !has_span_of && expr_has_span_of(e) {
            has_span_of = true;
        }
    });
    if !has_span_of {
        return Ok(Cow::Borrowed(core));
    }
    let resealed = core
        .try_reseal(|draft| {
            for c in &mut draft.consts {
                rewrite_grammarless_span_of(&mut c.value);
            }
            for f in &mut draft.fns {
                rewrite_grammarless_span_of(&mut f.body);
                if let Some(req) = &mut f.requires {
                    rewrite_grammarless_span_of(req);
                }
                if let Some(dec) = &mut f.decreases {
                    rewrite_grammarless_span_of(dec);
                }
            }
            for q in &mut draft.queries {
                rewrite_grammarless_span_of(&mut q.body);
            }
            for l in &mut draft.laws {
                match &mut l.body {
                    LawBody::Expr(e)
                    | LawBody::ForallVal { body: e, .. }
                    | LawBody::Steps { body: e, .. }
                    | LawBody::Runs { body: e, .. } => rewrite_grammarless_span_of(e),
                }
            }
            for m in &mut draft.machines {
                for r in &mut m.rules {
                    for d in &mut r.diffs {
                        if let Some(after) = &mut d.after {
                            rewrite_grammarless_span_of(after);
                        }
                    }
                    for wc in &mut r.where_clauses {
                        match wc {
                            WhereClause::Requires(e)
                            | WhereClause::Let(_, e)
                            | WhereClause::Emit(e) => rewrite_grammarless_span_of(e),
                        }
                    }
                    if let Some(st) = &mut r.state_trans {
                        rewrite_grammarless_span_of(&mut st.to);
                    }
                    if let Some(ret) = &mut r.ret_expr {
                        rewrite_grammarless_span_of(ret);
                    }
                }
            }
            for t in &mut draft.tests {
                rewrite_grammarless_span_of(&mut t.body);
            }
        })
        .map_err(|e| e.to_string())?;
    Ok(Cow::Owned(resealed))
}

#[cfg(feature = "wasm-hooks")]
fn fn_is_wasm_entry(core: &CoreProgram, f: &super::core_ir::FnDecl) -> bool {
    let mut types = DataTypes::default();
    f.generic_params.is_empty() && f.params.iter().all(|p| types.add(core, &p.ty))
}

#[cfg(feature = "wasm-hooks")]
fn query_is_wasm_entry(core: &CoreProgram, q: &super::core_ir::QueryDecl) -> bool {
    let mut types = DataTypes::default();
    q.params.iter().all(|p| types.add(core, &p.ty))
}

#[cfg(feature = "wasm-hooks")]
fn hook_is_wasm_entry(core: &CoreProgram, hook: &ResolvedHook) -> bool {
    match &hook.kind {
        HookKind::Query => core
            .queries
            .iter()
            .find(|q| q.name == hook.canonical_name)
            .is_some_and(|q| query_is_wasm_entry(core, q)),
        HookKind::Fn => core
            .fns
            .iter()
            .find(|f| f.name == hook.canonical_name)
            .is_some_and(|f| fn_is_wasm_entry(core, f)),
        HookKind::MachineRule { .. } => false,
    }
}

#[cfg(feature = "wasm-hooks")]
enum Data<'a> {
    Struct {
        params: Vec<String>,
        fields: &'a [FieldDecl],
    },
    Variants {
        owner: &'a str,
        params: Vec<String>,
        variants: &'a [VariantDecl],
    },
    Tapes(&'a CoreMachine),
    Step(&'a CoreMachine),
}

#[cfg(feature = "wasm-hooks")]
fn builtin_span_fields() -> &'static [FieldDecl] {
    static FIELDS: OnceLock<[FieldDecl; 4]> = OnceLock::new();
    FIELDS.get_or_init(|| {
        [
            FieldDecl {
                name: "start".to_owned(),
                ty: TypeExpr::U64,
            },
            FieldDecl {
                name: "end".to_owned(),
                ty: TypeExpr::U64,
            },
            FieldDecl {
                name: "line".to_owned(),
                ty: TypeExpr::U64,
            },
            FieldDecl {
                name: "col".to_owned(),
                ty: TypeExpr::U64,
            },
        ]
    })
}

#[cfg(feature = "wasm-hooks")]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum DataKey {
    User(String),
    MachineTapes(String),
    MachineState(String),
    MachineStep(String),
    BuiltinSpan,
}

#[cfg(feature = "wasm-hooks")]
fn resolve_data_key(core: &CoreProgram, name: &str) -> Option<DataKey> {
    if core.structs.iter().any(|s| s.name == name) || core.enums.iter().any(|e| e.name == name) {
        return Some(DataKey::User(name.to_owned()));
    }
    let machine = |suffix: &str| {
        let owner = name.strip_suffix(suffix)?;
        core.machines
            .iter()
            .find(|m| m.name == owner && m.generic_params.is_empty())
    };
    if let Some(m) = machine("State").filter(|m| !m.states.is_empty()) {
        return Some(DataKey::MachineState(m.name.clone()));
    }
    if let Some(m) = machine("Tapes") {
        return Some(DataKey::MachineTapes(m.name.clone()));
    }
    if let Some(m) = machine("__Step") {
        return Some(DataKey::MachineStep(m.name.clone()));
    }
    (name == "Span").then_some(DataKey::BuiltinSpan)
}

#[cfg(feature = "wasm-hooks")]
fn lookup_data_by_key<'a>(core: &'a CoreProgram, key: &DataKey) -> Option<Data<'a>> {
    match key {
        DataKey::User(name) => {
            if let Some(s) = core.structs.iter().find(|s| s.name == *name) {
                return Some(Data::Struct {
                    params: s.generic_param_names(),
                    fields: &s.fields,
                });
            }
            core.enums
                .iter()
                .find(|e| e.name == *name)
                .map(|e| Data::Variants {
                    owner: &e.name,
                    params: e.generic_param_names(),
                    variants: &e.variants,
                })
        }
        DataKey::MachineState(mname) => core
            .machines
            .iter()
            .find(|m| m.name == *mname && m.generic_params.is_empty() && !m.states.is_empty())
            .map(|m| Data::Variants {
                owner: &m.name,
                params: Vec::new(),
                variants: &m.states,
            }),
        DataKey::MachineTapes(mname) => core
            .machines
            .iter()
            .find(|m| m.name == *mname && m.generic_params.is_empty())
            .map(Data::Tapes),
        DataKey::MachineStep(mname) => core
            .machines
            .iter()
            .find(|m| m.name == *mname && m.generic_params.is_empty())
            .map(Data::Step),
        DataKey::BuiltinSpan => Some(Data::Struct {
            params: Vec::new(),
            fields: builtin_span_fields(),
        }),
    }
}

#[cfg(feature = "wasm-hooks")]
#[derive(Default)]
struct DataTypes(BTreeSet<DataKey>);

#[cfg(feature = "wasm-hooks")]
impl DataTypes {
    fn add(&mut self, core: &CoreProgram, ty: &TypeExpr) -> bool {
        let mut keys = self.0.clone();
        let supported = collect_data_types(core, ty, &[], &mut keys);
        if supported {
            self.0 = keys;
        }
        supported
    }

    fn emit(&self, core: &CoreProgram, out: &mut String) {
        for key in &self.0 {
            let Some(data) = lookup_data_by_key(core, key) else {
                continue;
            };
            emit_data_decoder(out, key, &data);
        }
    }
}

#[cfg(feature = "wasm-hooks")]
fn collect_data_key(core: &CoreProgram, key: DataKey, keys: &mut BTreeSet<DataKey>) -> bool {
    let Some(data) = lookup_data_by_key(core, &key) else {
        return false;
    };
    if !keys.insert(key) {
        return true;
    }
    match data {
        Data::Struct { params, fields, .. } => fields
            .iter()
            .all(|f| collect_data_types(core, &f.ty, &params, keys)),
        Data::Variants {
            params, variants, ..
        } => variants.iter().all(|v| match &v.kind {
            VariantKind::Unit => true,
            VariantKind::Tuple(ts) => ts
                .iter()
                .all(|t| collect_data_types(core, t, &params, keys)),
            VariantKind::Struct(fs) => fs
                .iter()
                .all(|f| collect_data_types(core, &f.ty, &params, keys)),
        }),
        Data::Tapes(m) => m
            .tapes
            .iter()
            .all(|t| collect_data_types(core, &t.ty, &[], keys)),
        Data::Step(m) => {
            collect_data_key(core, DataKey::MachineTapes(m.name.clone()), keys)
                && (m.states.is_empty()
                    || collect_data_key(core, DataKey::MachineState(m.name.clone()), keys))
                && m.emits
                    .iter()
                    .all(|t| collect_data_types(core, t, &[], keys))
        }
    }
}

#[cfg(feature = "wasm-hooks")]
fn collect_data_types(
    core: &CoreProgram,
    ty: &TypeExpr,
    params: &[String],
    keys: &mut BTreeSet<DataKey>,
) -> bool {
    use TypeExpr as T;
    match ty {
        T::Unit
        | T::Bool
        | T::U8
        | T::U16
        | T::U32
        | T::U64
        | T::I64
        | T::U256
        | T::F32
        | T::F64
        | T::Int
        | T::Str
        | T::Bytes => true,
        T::Option(t) | T::List(t) | T::Set(t) | T::MachineStates(t, _) => {
            collect_data_types(core, t, params, keys)
        }
        T::Result(a, b) | T::Map(a, b) | T::Tuple(a, b, _) => {
            collect_data_types(core, a, params, keys) && collect_data_types(core, b, params, keys)
        }
        T::Trace(_) | T::Pool(_) | T::ConstNat(_) => false,
        T::Named(name, args) => {
            if args.is_empty() && params.contains(name) {
                return true;
            }
            if !args
                .iter()
                .all(|a| collect_data_types(core, a, params, keys))
            {
                return false;
            }
            let Some(key) = resolve_data_key(core, name) else {
                return false;
            };
            collect_data_key(core, key, keys)
        }
    }
}

#[cfg(feature = "wasm-hooks")]
fn field_inits<'a>(names: impl Iterator<Item = &'a str>) -> (String, usize) {
    let names: BTreeSet<&str> = names.collect();
    let inits = names
        .iter()
        .enumerate()
        .map(|(i, name)| format!("{}: field(fields, {i}, {name:?})?", bare_ident(name)))
        .collect::<Vec<_>>()
        .join(", ");
    (format!("{{ {inits} }}"), names.len())
}

#[cfg(feature = "wasm-hooks")]
fn emit_data_decoder(out: &mut String, key: &DataKey, data: &Data<'_>) {
    let params = match data {
        Data::Struct { params, .. } | Data::Variants { params, .. } => params.as_slice(),
        Data::Tapes(_) | Data::Step(_) => &[],
    };
    let rust_name = match key {
        DataKey::User(name) => crate::lang::backend::native::types::mangle_user_type(name),
        DataKey::MachineTapes(m) => format!("{m}Tapes"),
        DataKey::MachineState(m) => format!("{m}State"),
        DataKey::MachineStep(m) => format!("{m}Step"),
        DataKey::BuiltinSpan => "Span".to_owned(),
    };
    let (bounds, generics) = if params.is_empty() {
        (String::new(), String::new())
    } else {
        let bounds: Vec<_> = params
            .iter()
            .map(|p| format!("{p}: Decode + spec::KayoCanon"))
            .collect();
        (
            format!("<{}>", bounds.join(", ")),
            format!("<{}>", params.join(", ")),
        )
    };
    let _ = writeln!(
        out,
        "impl{bounds} Decode for spec::{rust_name}{generics} {{\n    fn decode(value: &Arg) -> Option<Self> {{"
    );
    match data {
        Data::Struct { fields, .. } => {
            let wire_name = match key {
                DataKey::User(name) => name.as_str(),
                DataKey::BuiltinSpan => "Span",
                _ => unreachable!("struct decoder key"),
            };
            let (inits, count) = field_inits(fields.iter().map(|f| f.name.as_str()));
            let _ = writeln!(
                out,
                "        let fields = named(value, \"struct\", {wire_name:?})?;\n        if fields.len() != {count} {{ return None; }}\n        Some(Self {inits})"
            );
        }
        Data::Tapes(m) => {
            let (inits, count) = field_inits(m.tapes.iter().map(|t| t.name.as_str()));
            let _ = writeln!(
                out,
                "        let fields = named(value, \"struct\", \"Tapes\")?;\n        if fields.len() != {count} {{ return None; }}\n        Some(Self {inits})"
            );
        }
        Data::Step(m) => {
            let _ = writeln!(
                out,
                "        let [tapes, state, event] = named(value, \"step\", {:?})? else {{ return None }};\n        Some(Self {{ tapes: Decode::decode(tapes)?, state: Decode::decode(state)?, event: Decode::decode(event)? }})",
                m.name
            );
        }
        Data::Variants {
            owner, variants, ..
        } => {
            let _ = writeln!(
                out,
                "        if let Some([Arg::Text(variant), fields @ ..]) = named(value, \"ctor_struct\", {owner:?}) {{\n            return match (variant.as_str(), fields.len()) {{"
            );
            for v in *variants {
                if let VariantKind::Struct(fs) = &v.kind {
                    let (inits, count) = field_inits(fs.iter().map(|f| f.name.as_str()));
                    let _ = writeln!(
                        out,
                        "                ({:?}, {count}) => Some(Self::{} {inits}),",
                        v.name, v.name
                    );
                }
            }
            let _ = writeln!(
                out,
                "                _ => None,\n            }};\n        }}\n        let [Arg::Text(variant), args @ ..] = named(value, \"ctor\", {owner:?})? else {{ return None }};\n        match (variant.as_str(), args) {{"
            );
            for v in *variants {
                let count = match &v.kind {
                    VariantKind::Unit => {
                        let _ = writeln!(
                            out,
                            "            ({:?}, []) => Some(Self::{}),",
                            v.name, v.name
                        );
                        continue;
                    }
                    VariantKind::Tuple(ts) => ts.len(),
                    VariantKind::Struct(_) => continue,
                };
                let list = |f: fn(usize) -> String| (0..count).map(f).collect::<Vec<_>>().join(", ");
                let _ = writeln!(
                    out,
                    "            ({:?}, [{}]) => Some(Self::{}({})),",
                    v.name,
                    list(|i| format!("a{i}")),
                    v.name,
                    list(|i| format!("Decode::decode(a{i})?"))
                );
            }
            out.push_str("            _ => None,\n        }\n");
        }
    }
    out.push_str("    }\n}\n");
}

#[cfg(feature = "wasm-hooks")]
fn encode_tagged_val(value: &Val) -> Option<JsonValue> {
    (!value.depth_exceeds(1024)).then(|| encode_tagged_node(value))
}

#[cfg(feature = "wasm-hooks")]
fn encode_tagged_node(value: &Val) -> JsonValue {
    let text = |s: String| JsonValue::String(s);
    let node = |tag: &str, items: Vec<JsonValue>| {
        let mut arr = Vec::with_capacity(1 + items.len());
        arr.push(JsonValue::String(tag.to_owned()));
        arr.extend(items);
        JsonValue::Array(arr)
    };
    let fields = |values: &BTreeMap<String, Val>| -> Vec<JsonValue> {
        values
            .iter()
            .map(|(k, v)| JsonValue::Array(vec![text(k.clone()), encode_tagged_node(v)]))
            .collect()
    };
    match value {
        Val::Unit => node("unit", Vec::new()),
        Val::Bool(b) => node("bool", vec![JsonValue::Bool(*b)]),
        Val::Z(n) => node("int", vec![text(n.to_string())]),
        Val::Int(width, n) => {
            let tag = match width {
                IntWidth::U8 => "u8",
                IntWidth::U16 => "u16",
                IntWidth::U32 => "u32",
                IntWidth::U64 => "u64",
                IntWidth::I64 => "i64",
                IntWidth::U256 => "u256",
                IntWidth::Int => "int",
            };
            node(tag, vec![text(n.to_string())])
        }
        Val::U256(n) => node("u256", vec![text(n.to_dec_string())]),
        Val::F32(x) => node("f32", vec![text(format!("{:08x}", x.to_bits()))]),
        Val::F64(x) => node("f64", vec![text(format!("{:016x}", x.to_bits()))]),
        Val::Bytes(bs) => {
            let mut hex = String::with_capacity(bs.len() * 2);
            for b in bs.iter() {
                let _ = write!(hex, "{b:02x}");
            }
            node("bytes", vec![text(hex)])
        }
        Val::Str(s) => node("str", vec![text(String::clone(s))]),
        Val::Some(v) => node("some", vec![encode_tagged_node(v)]),
        Val::None => node("none", Vec::new()),
        Val::Ok(v) => node("ok", vec![encode_tagged_node(v)]),
        Val::Err(v) => node("err", vec![encode_tagged_node(v)]),
        Val::Tuple(a, b) => node("tuple", vec![encode_tagged_node(a), encode_tagged_node(b)]),
        Val::List(xs) => node("list", xs.iter().map(encode_tagged_node).collect()),
        Val::Set(xs) => node("set", xs.iter().map(encode_tagged_node).collect()),
        Val::Map(entries) => node(
            "map",
            entries
                .iter()
                .map(|(k, v)| JsonValue::Array(vec![encode_tagged_node(k), encode_tagged_node(v)]))
                .collect(),
        ),
        Val::Struct(sv) => {
            let StructVal { name, fields: values } = &**sv;
            let mut items = vec![text(name.clone())];
            items.extend(fields(values));
            node("struct", items)
        }
        Val::Ctor(cv) => {
            let CtorVal { enum_name: owner, variant, args } = &**cv;
            let mut items = vec![text(owner.clone()), text(variant.clone())];
            items.extend(args.iter().map(encode_tagged_node));
            node("ctor", items)
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: owner, variant, fields: values } = &**csv;
            let mut items = vec![text(owner.clone()), text(variant.clone())];
            items.extend(fields(values));
            node("ctor_struct", items)
        }
        Val::Step(step) => {
            let StepVal { machine, tapes, state, event } = &**step;
            let mut tape_items = vec![text("Tapes".to_owned())];
            tape_items.extend(fields(tapes));
            node(
                "step",
                vec![
                    text(machine.clone()),
                    node("struct", tape_items),
                    encode_tagged_node(state),
                    encode_tagged_node(event),
                ],
            )
        }
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(all(test, feature = "wasm-hooks"))]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;
    use crate::lang::ide_native::NativeIdeProvider;
    use crate::lang::project;
    use kayo_lang_core::lang::ide::IdeRange;
    use serde_json::json;

    fn load_ide_fixture(
        name: &str,
    ) -> (
        project::LoadedProject,
        CoreEvalIdeProvider,
        NativeIdeProvider,
        WasmComponentIdeProvider,
    ) {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../kayo-lang-eval/tests/fixtures/ide")
            .join(name);
        let proj = project::load_project(&dir).expect("load IDE fixture");
        let core = Arc::new(proj.core.clone());
        let core_eval = CoreEvalIdeProvider::new(
            Arc::clone(&core),
            proj.manifest.ide.clone(),
            proj.manifest.name.clone(),
        );
        let native = NativeIdeProvider::new(
            Arc::clone(&core),
            proj.manifest.ide.clone(),
            proj.manifest.name.clone(),
        );
        let wasm = WasmComponentIdeProvider::new(
            core,
            proj.manifest.ide.clone(),
            proj.manifest.name.clone(),
        );
        (proj, core_eval, native, wasm)
    }

    #[test]
    fn wasm_ide_provider_runs_toy_isa_in_wasm_with_exact_parity() {
        let (_proj, core_eval, native, wasm) = load_ide_fixture("toy_isa");
        assert_eq!(wasm.capabilities(), core_eval.capabilities());
        assert!(!wasm.uses_span_of(), "grammarless toy_isa must run in wasm");
        assert!(!wasm.ran_in_wasm(), "component compiles lazily");

        let docs = BTreeMap::from([
            ("file:///ok.isa".to_owned(), "ISA:0102".to_owned()),
            ("file:///bad.isa".to_owned(), "NOP".to_owned()),
            ("file:///empty.isa".to_owned(), String::new()),
        ]);
        let cancel = CancelToken::new();

        for focus in [
            Some("file:///ok.isa"),
            Some("file:///bad.isa"),
            Some("file:///empty.isa"),
            None,
        ] {
            let expected_core = core_eval
                .analyze(&docs, focus, &cancel)
                .expect("core_eval analyze toy_isa");
            let expected_native = native
                .analyze(&docs, focus, &cancel)
                .expect("native analyze toy_isa");
            let actual_wasm = wasm
                .analyze(&docs, focus, &cancel)
                .expect("wasm analyze toy_isa");
            assert_eq!(
                actual_wasm, expected_core,
                "wasm vs core_eval parity mismatch for focus={focus:?}"
            );
            assert_eq!(
                actual_wasm, expected_native,
                "wasm vs native parity mismatch for focus={focus:?}"
            );
        }
        assert!(
            wasm.ran_in_wasm(),
            "toy_isa must execute inside the real Wasmtime Component sandbox"
        );

        assert_eq!(
            wasm.hover(&docs, "file:///ok.isa", 1, 1, &cancel)
                .expect("wasm hover"),
            core_eval
                .hover(&docs, "file:///ok.isa", 1, 1, &cancel)
                .expect("core_eval hover")
        );

        let q_args = [json!([
            ["file:///bad.isa", "NOP"],
            ["file:///ok.isa", "ISA:FF"]
        ])];
        assert_eq!(
            wasm.eval_query("isa_diag", &q_args, &cancel)
                .expect("wasm eval_query isa_diag"),
            core_eval
                .eval_query("isa_diag", &q_args, &cancel)
                .expect("core_eval eval_query isa_diag")
        );
        assert_eq!(
            wasm.eval_query("isa_diag", &q_args, &cancel)
                .expect("wasm eval_query isa_diag (native check)"),
            native
                .eval_query("isa_diag", &q_args, &cancel)
                .expect("native eval_query isa_diag")
        );
    }

    #[test]
    fn wasm_ide_provider_routes_span_of_specs_to_core_eval_fallback() {
        let cancel = CancelToken::new();
        let (_ir_proj, ir_eval, _ir_native, ir_wasm) = load_ide_fixture("toy_ir");
        assert!(ir_wasm.uses_span_of(), "toy_ir uses CST span_of");
        let ir_uri = "file:///entry.tir";
        let ir_src = "block entry {\n  %a = const 1;\n  %b = add %a, %missing;\n  ret %b;\n}\n";
        let ir_docs = BTreeMap::from([(ir_uri.to_owned(), ir_src.to_owned())]);
        assert_eq!(
            ir_wasm
                .analyze(&ir_docs, Some(ir_uri), &cancel)
                .expect("wasm fallback toy_ir analyze"),
            ir_eval
                .analyze(&ir_docs, Some(ir_uri), &cancel)
                .expect("core_eval toy_ir analyze")
        );
        assert!(
            !ir_wasm.ran_in_wasm(),
            "toy_ir must bypass Wasm compilation when CST span_of is used"
        );
    }

    #[test]
    fn wasm_ide_provider_fault_injection_fuel_exhaustion_returns_budget_exceeded() {
        let src = r"
pub fn burn_fuel(n: U64) -> U64 {
    let base: List<U64> = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    List::fold(base, 0, |acc, _| {
        List::fold(base, acc, |a, _| {
            List::fold(base, a, |b, _| b + n)
        })
    })
}
";
        let core = Arc::new(elaborate_spec(src).expect("elaborate fuel spec"));
        let provider = WasmComponentIdeProvider::new(core, None, "fuel_test".to_owned())
            .with_limits(2_000, DEFAULT_IDE_WASM_MAX_MEMORY_BYTES);
        let cancel = CancelToken::new();
        let err = provider
            .eval_query("burn_fuel", &[json!(1)], &cancel)
            .expect_err("tight fuel budget must return BudgetExceeded");
        assert!(
            matches!(err, IdeProviderError::BudgetExceeded(_)),
            "expected BudgetExceeded on fuel exhaustion, got: {err:?}"
        );
    }

    #[test]
    fn wasm_ide_provider_fault_injection_memory_cap_returns_budget_exceeded() {
        let src = r"
pub fn grow_string(seed: Str) -> U64 {
    let steps: List<U64> = [
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
        11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    ];
    let big = List::fold(steps, seed, |acc, _| acc ++ acc);
    Str::len(big)
}
";
        let core = Arc::new(elaborate_spec(src).expect("elaborate memory spec"));
        // Seed is 16 bytes -> 20 doublings = 16 MiB, well above the 2 MiB memory cap.
        let provider = WasmComponentIdeProvider::new(core, None, "mem_test".to_owned())
            .with_limits(DEFAULT_IDE_WASM_FUEL_PER_CALL, 2 * 1024 * 1024);
        let cancel = CancelToken::new();
        let err = provider
            .eval_query("grow_string", &[json!("0123456789abcdef")], &cancel)
            .expect_err("allocating beyond max_memory_bytes must return BudgetExceeded");
        assert!(
            matches!(err, IdeProviderError::BudgetExceeded(_)),
            "expected BudgetExceeded on memory cap, got: {err:?}"
        );
    }

    #[test]
    fn wasm_ide_provider_fault_injection_epoch_cancellation_returns_cancelled() {
        // `long_loop` must outlast the cancel delay in string work, within the default call fuel.
        let src = r"
pub fn fast_ping(x: U64) -> U64 {
    x + 1
}

pub fn long_loop(seed: Str) -> U64 {
    let chunk: List<U64> = [
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
        11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
        31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
        41, 42, 43, 44, 45, 46, 47, 48, 49, 50,
    ];
    let doublings: List<U64> = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let big = List::fold(doublings, seed, |acc, _| acc ++ acc);
    List::fold(chunk, 0, |a, _| {
        List::fold(chunk, a, |n, _| n + Str::len(Str::unescape_lit(big)))
    })
}
";
        let core = Arc::new(elaborate_spec(src).expect("elaborate epoch cancel spec"));
        let provider = WasmComponentIdeProvider::new(core, None, "cancel_test".to_owned())
            .with_limits(u64::MAX / 2, DEFAULT_IDE_WASM_MAX_MEMORY_BYTES);

        // Warm up the Wasm component before arming the cancel timer so cancellation interrupts
        // live guest execution rather than compile time.
        let warm_cancel = CancelToken::new();
        assert_eq!(
            provider
                .eval_query("fast_ping", &[json!(41)], &warm_cancel)
                .expect("warmup ping"),
            json!(42)
        );
        assert!(provider.ran_in_wasm());

        let cancel = CancelToken::new();
        let cancel_bg = cancel.clone();
        let canceller = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(25));
            cancel_bg.cancel();
        });

        let started = std::time::Instant::now();
        let err = provider
            .eval_query("long_loop", &[json!("0123456789abcdef")], &cancel)
            .expect_err("cancelling CancelToken during long guest loop must abort");
        canceller.join().expect("canceller thread");

        assert_eq!(
            err,
            IdeProviderError::Cancelled,
            "expected Cancelled from epoch interruption, got: {err:?}"
        );
        assert!(
            started.elapsed() < Duration::from_secs(5),
            "epoch interruption took too long: {:?}",
            started.elapsed()
        );
    }

    const PURE_IDE_SPEC: &str = r#"
pub struct ByteSpan {
    start: U64,
    end: U64,
}

pub struct PureDiag {
    span: ByteSpan,
    message: Str,
    severity: Str,
    uri: Option<Str>,
}

pub struct PureSym {
    name: Str,
    kind: Str,
    span: ByteSpan,
    uri: Option<Str>,
}

pub struct PureRef {
    use_span: ByteSpan,
    def_span: ByteSpan,
    name: Option<Str>,
    uri: Option<Str>,
}

pub struct PureHover {
    markdown: Str,
    span: ByteSpan,
}

pub fn pure_diag(files: List<(Str, Str)>) -> List<PureDiag> {
    List::fold(files, [], |acc, entry| {
        let (uri, content) = entry;
        if Str::len(content) == 0 {
            List::push(acc, new PureDiag {
                span: new ByteSpan { start: 0, end: 0 },
                message: "empty file",
                severity: "warning",
                uri: Option::Some(uri),
            })
        } else {
            acc
        }
    })
}

pub fn pure_symbols(uri: Str, content: Str) -> List<PureSym> {
    [new PureSym {
        name: uri,
        kind: "doc",
        span: new ByteSpan { start: 0, end: Str::len(content) },
        uri: Option::Some(uri),
    }]
}

pub fn pure_refs(content: Str) -> List<PureRef> {
    if Str::len(content) >= 4 {
        [new PureRef {
            use_span: new ByteSpan { start: 2, end: 4 },
            def_span: new ByteSpan { start: 0, end: 2 },
            name: Option::Some("tok"),
            uri: Option::None,
        }]
    } else {
        []
    }
}

pub fn pure_hover(files: List<(Str, Str)>, uri: Str, offset: U64) -> Option<PureHover> {
    let _ = files;
    Option::Some(new PureHover {
        markdown: uri ++ "@" ++ U64::to_str(offset),
        span: new ByteSpan { start: offset, end: offset + 1 },
    })
}
"#;

    #[test]
    fn wasm_ide_provider_runs_pure_diag_symbols_refs_hover_and_caches_component_bytes() {
        let core = Arc::new(elaborate_spec(PURE_IDE_SPEC).expect("elaborate pure IDE spec"));
        let ide = IdeManifestSpec {
            extensions: vec!["pure".to_owned()],
            diag: Some("pure_diag".to_owned()),
            symbols: Some("pure_symbols".to_owned()),
            refs: Some("pure_refs".to_owned()),
            hover: Some("pure_hover".to_owned()),
            ..IdeManifestSpec::default()
        };

        let bytes1 = build_ide_provider_component_bytes(&core, &ide).expect("build component");
        assert_eq!(
            kayo_hooks::WasmBinaryKind::detect(&bytes1),
            Some(kayo_hooks::WasmBinaryKind::Component)
        );
        let bytes2 = build_ide_provider_component_bytes(&core, &ide).expect("cached component");
        assert_eq!(bytes1, bytes2, "disk cache must return identical component bytes");

        let core_eval =
            CoreEvalIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "pure".to_owned());
        let native =
            NativeIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "pure".to_owned());
        let wasm = WasmComponentIdeProvider::new(core, Some(ide), "pure".to_owned());

        let docs = BTreeMap::from([
            ("file:///a.pure".to_owned(), "abcd\nef".to_owned()),
            ("file:///empty.pure".to_owned(), String::new()),
        ]);

        let cancelled = CancelToken::new();
        cancelled.cancel();
        assert_eq!(
            wasm.analyze(&docs, None, &cancelled),
            Err(IdeProviderError::Cancelled)
        );
        assert_eq!(
            wasm.hover(&docs, "file:///a.pure", 1, 1, &cancelled),
            Err(IdeProviderError::Cancelled)
        );
        assert_eq!(
            wasm.eval_query("pure_refs", &[json!("abcd")], &cancelled),
            Err(IdeProviderError::Cancelled)
        );

        let cancel = CancelToken::new();
        for focus in [Some("file:///a.pure"), None] {
            let expected_core = core_eval
                .analyze(&docs, focus, &cancel)
                .expect("core_eval pure analyze");
            let expected_native = native
                .analyze(&docs, focus, &cancel)
                .expect("native pure analyze");
            let actual_wasm = wasm
                .analyze(&docs, focus, &cancel)
                .expect("wasm pure analyze");
            assert_eq!(actual_wasm, expected_core);
            assert_eq!(actual_wasm, expected_native);
        }
        assert_eq!(
            wasm.hover(&docs, "file:///a.pure", 2, 2, &cancel)
                .expect("wasm pure hover"),
            core_eval
                .hover(&docs, "file:///a.pure", 2, 2, &cancel)
                .expect("core_eval pure hover")
        );
        assert!(wasm.ran_in_wasm());

        // Out-of-bounds hover coordinates must return Ok(None) instead of clamping to offset 0.
        assert_eq!(
            wasm.hover(&docs, "file:///a.pure", 99, 1, &cancel)
                .expect("OOB line hover"),
            None
        );
        assert_eq!(
            wasm.hover(&docs, "file:///a.pure", 0, 0, &cancel)
                .expect("zero line/col hover"),
            None
        );
    }

    #[test]
    fn wasm_component_cache_invalidates_when_world2_query_body_changes() {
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
        message: "v1-message",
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
        message: "v2-message-updated",
    }]
}
"#;
        let core_v1 = Arc::new(elaborate_spec(spec_v1).expect("elaborate v1"));
        let core_v2 = Arc::new(elaborate_spec(spec_v2).expect("elaborate v2"));
        assert_eq!(
            core_v1.semantic_digest, core_v2.semantic_digest,
            "World-2 query edit leaves World-1 semantic_digest unchanged"
        );
        let ide = IdeManifestSpec {
            diag: Some("q_diag".to_owned()),
            ..IdeManifestSpec::default()
        };

        let ver = rustc_version().expect("rustc");
        let (lib1, shim1) = prepare_wasm_sources(&core_v1, &ide).expect("sources v1");
        let (lib2, shim2) = prepare_wasm_sources(&core_v2, &ide).expect("sources v2");
        assert_ne!(
            component_cache_key(&lib1, &shim1, ver),
            component_cache_key(&lib2, &shim2, ver),
            "component_cache_key MUST change when a World-2 query body is edited"
        );

        let docs = BTreeMap::from([("file:///doc.txt".to_owned(), "hello".to_owned())]);
        let cancel = CancelToken::new();
        let p1 = WasmComponentIdeProvider::new(core_v1, Some(ide.clone()), "q_v1".to_owned());
        let p2 = WasmComponentIdeProvider::new(core_v2, Some(ide), "q_v2".to_owned());
        let out1 = p1
            .analyze(&docs, Some("file:///doc.txt"), &cancel)
            .expect("v1 analyze");
        let out2 = p2
            .analyze(&docs, Some("file:///doc.txt"), &cancel)
            .expect("v2 analyze");
        assert!(p1.ran_in_wasm() && p2.ran_in_wasm());
        assert_eq!(out1.diagnostics[0].message, "v1-message");
        assert_eq!(out2.diagnostics[0].message, "v2-message-updated");
    }

    #[test]
    fn wasm_strict_sandbox_refuses_span_of_and_compile_errors_never_fall_back() {
        let cancel = CancelToken::new();
        let (_ir_proj, _ir_eval, _ir_native, ir_wasm) = load_ide_fixture("toy_ir");
        let strict_ir = ir_wasm.with_strict_sandbox(true);
        assert!(strict_ir.strict_sandbox());
        let ir_uri = "file:///entry.tir";
        let ir_docs = BTreeMap::from([(ir_uri.to_owned(), "block entry { ret 1; }\n".to_owned())]);
        let err = strict_ir
            .analyze(&ir_docs, Some(ir_uri), &cancel)
            .expect_err("strict sandbox must refuse uses_span_of");
        assert!(matches!(err, IdeProviderError::SpecError(_)), "{err:?}");
        let hover_err = strict_ir
            .hover(&ir_docs, ir_uri, 1, 1, &cancel)
            .expect_err("strict sandbox hover must refuse uses_span_of");
        assert!(matches!(hover_err, IdeProviderError::SpecError(_)), "{hover_err:?}");
        let query_err = strict_ir
            .eval_query("check", &[json!("block entry {}")], &cancel)
            .expect_err("strict sandbox eval_query must refuse uses_span_of");
        assert!(matches!(query_err, IdeProviderError::SpecError(_)), "{query_err:?}");

        // Even when strict_sandbox == false, a warm_dispatcher() compile failure must NEVER
        // silently fall back to host CoreEval.
        let grammar_src = r#"
pub enum Tok {
    Val(Str),
}

tokens GLex {
    A: Str = "a",
}

pub grammar G: GLex <-> Tok {
    Tok {
        A(v) <-> Tok::Val(v);
    }
}

pub fn direct_diag(src: Str) -> List<Str> {
    let _ = src;
    []
}
"#;
        let broken_core = elaborate_spec(grammar_src)
            .expect("elaborate")
            .try_reseal(|draft| {
                for g in &mut draft.grammars {
                    g.token_dfas.clear();
                }
            })
            .expect("reseal");
        let ide = IdeManifestSpec {
            diag: Some("direct_diag".to_owned()),
            ..IdeManifestSpec::default()
        };
        let non_strict =
            WasmComponentIdeProvider::new(Arc::new(broken_core), Some(ide), "broken".to_owned());
        assert!(!non_strict.strict_sandbox());
        assert!(!non_strict.uses_span_of());
        let docs = BTreeMap::from([("file:///a.txt".to_owned(), "a".to_owned())]);
        let compile_err = non_strict
            .analyze(&docs, Some("file:///a.txt"), &cancel)
            .expect_err("warm_dispatcher failure must return SpecError even in non-strict mode");
        assert!(
            matches!(compile_err, IdeProviderError::SpecError(ref msg) if msg.contains("wasm sandbox unavailable")),
            "unexpected error: {compile_err:?}"
        );
    }

    #[test]
    fn wasm_line_col_span_fallback_and_builtin_span_match_core_eval() {
        let src = r#"
pub struct LcRange {
    start_line: U64,
    start_col: U64,
    end_line: U64,
    end_col: U64,
}

pub struct LcDiag {
    span: LcRange,
    message: Str,
}

pub struct ZeroByteSpan {
    start: U64,
    end: U64,
    line: U64,
    col: U64,
}

pub struct ZeroByteSpanDiag {
    span: ZeroByteSpan,
    message: Str,
}

pub fn lc_diag(text: Str) -> List<LcDiag> {
    let _ = text;
    [new LcDiag {
        span: new LcRange {
            start_line: 2,
            start_col: 2,
            end_line: 2,
            end_col: 4,
        },
        message: "line-col-range",
    }]
}

pub fn zb_diag(text: Str) -> List<ZeroByteSpanDiag> {
    let _ = text;
    [new ZeroByteSpanDiag {
        span: new ZeroByteSpan { start: 0, end: 0, line: 2, col: 3 },
        message: "zero-byte-line-col",
    }]
}

pub fn span_len(sp: Span) -> U64 {
    sp.end - sp.start
}
"#;
        let core = Arc::new(elaborate_spec(src).expect("elaborate line-col spec"));
        let docs = BTreeMap::from([("file:///sample.txt".to_owned(), "ab\nλxyz\nef".to_owned())]);
        let cancel = CancelToken::new();

        for hook in ["lc_diag", "zb_diag"] {
            let ide = IdeManifestSpec {
                diag: Some(hook.to_owned()),
                ..IdeManifestSpec::default()
            };
            let core_eval =
                CoreEvalIdeProvider::new(Arc::clone(&core), Some(ide.clone()), hook.to_owned());
            let wasm = WasmComponentIdeProvider::new(Arc::clone(&core), Some(ide), hook.to_owned())
                .with_strict_sandbox(true);
            let expected = core_eval
                .analyze(&docs, Some("file:///sample.txt"), &cancel)
                .expect("core_eval analyze");
            let actual = wasm
                .analyze(&docs, Some("file:///sample.txt"), &cancel)
                .expect("wasm analyze");
            assert!(wasm.ran_in_wasm());
            assert_eq!(actual, expected, "span fallback parity mismatch for {hook}");
        }

        let wasm_span = WasmComponentIdeProvider::new(core, None, "span_q".to_owned())
            .with_strict_sandbox(true);
        let span_arg = json!({"start": 5, "end": 19, "line": 1, "col": 6});
        assert_eq!(
            wasm_span
                .eval_query("span_len", &[span_arg], &cancel)
                .expect("wasm span_len"),
            json!(14)
        );
    }

    #[test]
    fn wasm_ide_provider_rejects_malformed_non_array_hook_outputs() {
        let src = r#"
pub struct BadSpan {
    start: U64,
    end: U64,
}

pub struct BadDiag {
    span: BadSpan,
    message: Str,
}

pub enum DiagRes {
    Ok(List<BadDiag>),
    Err(Str),
}

pub fn result_diag(text: Str) -> DiagRes {
    let _ = text;
    DiagRes::Ok([new BadDiag {
        span: new BadSpan { start: 0, end: 0 },
        message: "wrapped",
    }])
}

pub fn int_symbols(text: Str) -> U64 {
    Str::len(text)
}

pub fn struct_refs(text: Str) -> BadSpan {
    new BadSpan { start: 0, end: Str::len(text) }
}
"#;
        let core = Arc::new(elaborate_spec(src).expect("elaborate malformed wasm hook spec"));
        let docs = BTreeMap::from([("file:///a.txt".to_owned(), "hello".to_owned())]);
        let cancel = CancelToken::new();

        for (role, ide) in [
            (
                "diag",
                IdeManifestSpec {
                    diag: Some("result_diag".to_owned()),
                    ..IdeManifestSpec::default()
                },
            ),
            (
                "symbols",
                IdeManifestSpec {
                    symbols: Some("int_symbols".to_owned()),
                    ..IdeManifestSpec::default()
                },
            ),
            (
                "refs",
                IdeManifestSpec {
                    refs: Some("struct_refs".to_owned()),
                    ..IdeManifestSpec::default()
                },
            ),
        ] {
            let wasm = WasmComponentIdeProvider::new(
                Arc::clone(&core),
                Some(ide),
                format!("wasm_bad_{role}"),
            )
            .with_strict_sandbox(true);
            let err = wasm
                .analyze(&docs, Some("file:///a.txt"), &cancel)
                .expect_err("malformed non-array wasm hook output must fail with SpecError");
            assert!(wasm.ran_in_wasm());
            assert!(
                matches!(err, IdeProviderError::SpecError(ref msg) if msg.contains(role)),
                "expected SpecError mentioning `{role}`, got {err:?}"
            );
        }
    }

    #[test]
    fn wasm_analyze_hook_mask_avoids_running_per_doc_hook_on_unfocused_sibling() {
        let src = r#"
pub struct MSpan {
    start: U64,
    end: U64,
}

pub struct MDiag {
    span: MSpan,
    message: Str,
}

pub struct MSym {
    name: Str,
    kind: Str,
    span: MSpan,
    uri: Option<Str>,
}

pub fn per_doc_diag(text: Str) -> List<MDiag>
requires text != "refuse-me"
{
    [new MDiag {
        span: new MSpan { start: 0, end: Str::len(text) },
        message: "ok:" ++ text,
    }]
}

pub fn all_files_symbols(files: List<(Str, Str)>) -> List<MSym> {
    let count = U64::to_str(List::len(files));
    List::fold(files, [], |acc, entry| {
        let (uri, content) = entry;
        List::push(acc, new MSym {
            name: uri ++ ":" ++ count,
            kind: "doc",
            span: new MSpan { start: 0, end: Str::len(content) },
            uri: Option::Some(uri),
        })
    })
}
"#;
        let core = Arc::new(elaborate_spec(src).expect("elaborate hook-mask spec"));
        let ide = IdeManifestSpec {
            diag: Some("per_doc_diag".to_owned()),
            symbols: Some("all_files_symbols".to_owned()),
            ..IdeManifestSpec::default()
        };
        let core_eval =
            CoreEvalIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "mask".to_owned());
        let native =
            NativeIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "mask".to_owned());
        let wasm = WasmComponentIdeProvider::new(core, Some(ide), "mask".to_owned())
            .with_strict_sandbox(true);

        let docs = BTreeMap::from([
            ("file:///a.txt".to_owned(), "good".to_owned()),
            ("file:///b.txt".to_owned(), "refuse-me".to_owned()),
        ]);
        let cancel = CancelToken::new();

        let expected_core = core_eval
            .analyze(&docs, Some("file:///a.txt"), &cancel)
            .expect("core_eval analyze doc A");
        let expected_native = native
            .analyze(&docs, Some("file:///a.txt"), &cancel)
            .expect("native analyze doc A");
        let actual_wasm = wasm
            .analyze(&docs, Some("file:///a.txt"), &cancel)
            .expect("wasm analyze doc A must not run per-doc diag on unrelated doc B");

        assert!(wasm.ran_in_wasm());
        assert_eq!(actual_wasm, expected_core);
        assert_eq!(actual_wasm, expected_native);
        assert_eq!(actual_wasm.diagnostics.len(), 1);
        assert_eq!(actual_wasm.diagnostics[0].message, "ok:good");
        assert_eq!(actual_wasm.symbols.len(), 1);
        assert_eq!(actual_wasm.symbols[0].name, "file:///a.txt:2");

        let err_b = wasm
            .analyze(&docs, Some("file:///b.txt"), &cancel)
            .expect_err("focusing doc B itself must still trigger per_doc_diag refusal");
        assert!(matches!(err_b, IdeProviderError::SpecError(_)), "{err_b:?}");
    }

    const SPAN_SHAPES_SPEC: &str = r#"
pub struct Sp {
    start: Option<U64>,
    end: Option<U64>,
    line: Option<U64>,
    col: Option<U64>,
    start_line: Option<U64>,
    start_col: Option<U64>,
    end_line: Option<U64>,
    end_col: Option<U64>,
}

pub struct SRel {
    uri: Option<Str>,
    span: Sp,
    message: Str,
}

pub struct SItem {
    name: Str,
    message: Str,
    kind: Str,
    span: Option<Sp>,
    related: List<SRel>,
    start: Option<U64>,
    end: Option<U64>,
    line: Option<U64>,
    col: Option<U64>,
    start_line: Option<U64>,
    start_col: Option<U64>,
    end_line: Option<U64>,
    end_col: Option<U64>,
}

pub struct SRef {
    name: Str,
    use_span: Sp,
    def_uri: Option<Str>,
    def_span: Sp,
}

pub struct SHover {
    markdown: Str,
    uri: Option<Str>,
    span: Sp,
}

pub fn lc(sl: U64, sc: U64, el: U64, ec: U64) -> Sp {
    new Sp {
        start: Option::None,
        end: Option::None,
        line: Option::None,
        col: Option::None,
        start_line: Option::Some(sl),
        start_col: Option::Some(sc),
        end_line: Option::Some(el),
        end_col: Option::Some(ec),
    }
}

pub fn by(s: U64, e: U64) -> Sp {
    new Sp {
        start: Option::Some(s),
        end: Option::Some(e),
        line: Option::None,
        col: Option::None,
        start_line: Option::None,
        start_col: Option::None,
        end_line: Option::None,
        end_col: Option::None,
    }
}

pub fn at(s: Option<U64>, line: U64, col: U64) -> Sp {
    new Sp {
        start: s,
        end: s,
        line: Option::Some(line),
        col: Option::Some(col),
        start_line: Option::None,
        start_col: Option::None,
        end_line: Option::None,
        end_col: Option::None,
    }
}

pub fn item(name: Str, span: Option<Sp>, related: List<SRel>, flat: Sp) -> SItem {
    new SItem {
        name: name,
        message: name,
        kind: "k",
        span: span,
        related: related,
        start: flat.start,
        end: flat.end,
        line: flat.line,
        col: flat.col,
        start_line: flat.start_line,
        start_col: flat.start_col,
        end_line: flat.end_line,
        end_col: flat.end_col,
    }
}

pub fn no_span() -> Sp {
    new Sp {
        start: Option::None,
        end: Option::None,
        line: Option::None,
        col: Option::None,
        start_line: Option::None,
        start_col: Option::None,
        end_line: Option::None,
        end_col: Option::None,
    }
}

pub fn spanned(name: Str, span: Sp) -> SItem {
    item(name, Option::Some(span), [], no_span())
}

pub fn flat(name: Str, span: Sp) -> SItem {
    item(name, Option::None, [], span)
}

pub fn shapes_diag(text: Str) -> List<SItem> {
    let _ = text;
    [
        item("related", Option::Some(by(0, 1)), [
            new SRel { uri: Option::Some("file:///b.x"), span: lc(2, 3, 2, 6), message: "sibling" },
            new SRel { uri: Option::Some("file:///closed.x"), span: lc(7, 3, 8, 9), message: "closed" },
            new SRel { uri: Option::None, span: by(1, 2), message: "inherit" },
        ], no_span()),
        spanned("past-eof", lc(99, 2, 100, 5)),
        spanned("past-eol", lc(1, 2, 1, 500)),
        spanned("huge-end", by(2, 5000000000)),
        spanned("huge-start", by(5000000000, 5000000001)),
    ]
}

pub fn shapes_symbols(uri: Str, text: Str) -> List<SItem> {
    let _ = uri;
    let _ = text;
    [
        flat("flat-bytes", by(1, 3)),
        flat("flat-bytes-line-col", at(Option::Some(0), 2, 2)),
        flat("flat-huge-end", by(1, 5000000000)),
        flat("flat-range", lc(2, 1, 2, 2)),
        flat("flat-line-only", at(Option::None, 2, 2)),
        spanned("nested-line-only", at(Option::None, 2, 2)),
    ]
}

pub fn shapes_refs(text: Str) -> List<SRef> {
    let _ = text;
    [
        new SRef { name: "sibling", use_span: by(0, 1), def_uri: Option::Some("file:///b.x"), def_span: lc(2, 3, 2, 6) },
        new SRef { name: "closed-range", use_span: by(0, 1), def_uri: Option::Some("file:///closed.x"), def_span: lc(7, 3, 8, 9) },
        new SRef { name: "closed-point", use_span: by(0, 1), def_uri: Option::Some("file:///closed.x"), def_span: at(Option::Some(0), 4, 7) },
        new SRef { name: "line-only", use_span: by(0, 1), def_uri: Option::None, def_span: at(Option::None, 2, 2) },
    ]
}

pub fn shapes_hover(text: Str, line: U64, col: U64) -> Option<SHover> {
    let _ = text;
    if line == 1 {
        Option::Some(new SHover {
            markdown: "col=" ++ U64::to_str(col),
            uri: Option::None,
            span: lc(1, 1, 1, 500),
        })
    } else {
        Option::Some(new SHover {
            markdown: "closed",
            uri: Option::Some("file:///closed.x"),
            span: lc(7, 3, 8, 9),
        })
    }
}
"#;

    const SHAPES_A: &str = "file:///a.x";
    const SHAPES_B: &str = "file:///b.x";

    const fn ide_range(start_line: u32, start_col: u32, end_line: u32, end_col: u32) -> IdeRange {
        IdeRange {
            start_line,
            start_col,
            end_line,
            end_col,
        }
    }

    fn shapes_docs() -> BTreeMap<String, String> {
        BTreeMap::from([
            (SHAPES_A.to_owned(), "abc\nxyz\n".to_owned()),
            (SHAPES_B.to_owned(), "a much longer line\nλsecond\n".to_owned()),
        ])
    }

    fn shapes_providers() -> (CoreEvalIdeProvider, NativeIdeProvider, WasmComponentIdeProvider) {
        let core = Arc::new(elaborate_spec(SPAN_SHAPES_SPEC).expect("elaborate span shapes spec"));
        let ide = IdeManifestSpec {
            diag: Some("shapes_diag".to_owned()),
            symbols: Some("shapes_symbols".to_owned()),
            refs: Some("shapes_refs".to_owned()),
            hover: Some("shapes_hover".to_owned()),
            ..IdeManifestSpec::default()
        };
        (
            CoreEvalIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "shapes".to_owned()),
            NativeIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "shapes".to_owned()),
            WasmComponentIdeProvider::new(core, Some(ide), "shapes".to_owned())
                .with_strict_sandbox(true),
        )
    }

    fn shapes_outputs(focus: Option<&str>) -> [IdeSemanticOutput; 3] {
        let (core_eval, native, wasm) = shapes_providers();
        let docs = shapes_docs();
        let cancel = CancelToken::new();
        let out = [
            core_eval.analyze(&docs, focus, &cancel).expect("core_eval"),
            native.analyze(&docs, focus, &cancel).expect("native"),
            wasm.analyze(&docs, focus, &cancel).expect("wasm"),
        ];
        assert!(wasm.ran_in_wasm());
        out
    }

    fn diag_ranges(out: &IdeSemanticOutput, message: &str) -> Vec<IdeRange> {
        out.diagnostics
            .iter()
            .filter(|d| d.message == message)
            .map(|d| d.range)
            .collect()
    }

    fn related_ranges(out: &IdeSemanticOutput, message: &str) -> Vec<IdeRange> {
        out.diagnostics
            .iter()
            .flat_map(|d| &d.related)
            .filter(|r| r.message == message)
            .map(|r| r.range)
            .collect()
    }

    fn def_ranges(out: &IdeSemanticOutput, name: &str) -> Vec<IdeRange> {
        out.refs
            .iter()
            .filter(|r| r.name.as_deref() == Some(name))
            .map(|r| r.def_range)
            .collect()
    }

    #[test]
    fn wasm_cross_doc_line_col_ref_resolves_against_target_doc() {
        for (focus, uses) in [(Some(SHAPES_A), 1), (None, 2)] {
            for out in shapes_outputs(focus) {
                assert_eq!(def_ranges(&out, "sibling"), vec![ide_range(2, 3, 2, 6); uses]);
            }
        }
    }

    #[test]
    fn wasm_related_info_line_col_resolves_against_related_uri() {
        for out in shapes_outputs(Some(SHAPES_A)) {
            assert_eq!(related_ranges(&out, "sibling"), [ide_range(2, 3, 2, 6)]);
            assert_eq!(related_ranges(&out, "closed"), [ide_range(7, 3, 8, 9)]);
            assert_eq!(related_ranges(&out, "inherit"), [ide_range(1, 2, 1, 3)]);
        }
    }

    #[test]
    fn wasm_preserves_explicit_line_col_for_unopened_uri() {
        for out in shapes_outputs(Some(SHAPES_A)) {
            assert_eq!(def_ranges(&out, "closed-range"), [ide_range(7, 3, 8, 9)]);
            assert_eq!(def_ranges(&out, "closed-point"), [ide_range(4, 7, 4, 7)]);
        }
    }

    #[test]
    fn wasm_does_not_clamp_explicit_line_col_past_eof_or_eol() {
        for out in shapes_outputs(Some(SHAPES_A)) {
            assert_eq!(diag_ranges(&out, "past-eof"), [ide_range(99, 2, 100, 5)]);
            assert_eq!(diag_ranges(&out, "past-eol"), [ide_range(1, 2, 1, 500)]);
        }
    }

    #[test]
    fn wasm_span_offsets_above_u32_max_clamp_to_document_end() {
        for out in shapes_outputs(Some(SHAPES_A)) {
            assert_eq!(diag_ranges(&out, "huge-end"), [ide_range(1, 3, 3, 1)]);
            assert_eq!(diag_ranges(&out, "huge-start"), [ide_range(3, 1, 3, 1)]);
        }
    }

    #[test]
    fn wasm_flat_span_fields_match_core_eval() {
        for out in shapes_outputs(Some(SHAPES_A)) {
            let got: Vec<_> = out.symbols.iter().map(|s| (s.name.as_str(), s.range)).collect();
            assert_eq!(
                got,
                [
                    ("flat-bytes", ide_range(1, 2, 1, 4)),
                    ("flat-bytes-line-col", ide_range(2, 2, 2, 2)),
                    ("flat-huge-end", ide_range(1, 2, 3, 1)),
                    ("flat-range", ide_range(1, 1, 1, 1)),
                    ("flat-line-only", ide_range(1, 1, 1, 1)),
                    ("nested-line-only", ide_range(1, 1, 1, 1)),
                ]
            );
            assert!(def_ranges(&out, "line-only").is_empty());
        }
    }

    #[test]
    fn wasm_analyze_matches_core_eval_and_native_for_all_span_shapes() {
        for focus in [Some(SHAPES_A), Some(SHAPES_B), None] {
            let [core_eval, native, wasm] = shapes_outputs(focus);
            assert_eq!(wasm, core_eval, "focus={focus:?}");
            assert_eq!(wasm, native, "focus={focus:?}");
        }
    }

    #[test]
    fn wasm_hover_preserves_line_col_range_and_resolves_hover_uri() {
        let (core_eval, native, wasm) = shapes_providers();
        let docs = shapes_docs();
        let cancel = CancelToken::new();
        for (line, col, markdown, range) in [
            (1, 2, "col=2", ide_range(1, 1, 1, 500)),
            (1, 40, "col=40", ide_range(1, 1, 1, 500)),
            (2, 1, "closed", ide_range(7, 3, 8, 9)),
        ] {
            let expected = Some(IdeHover {
                markdown: markdown.to_owned(),
                range,
            });
            for provider in [&core_eval as &dyn IdeSemanticProvider, &native, &wasm] {
                assert_eq!(
                    provider.hover(&docs, SHAPES_A, line, col, &cancel),
                    Ok(expected.clone())
                );
            }
        }
        assert!(wasm.ran_in_wasm());
    }

    fn encode_doc_inputs(docs: &BTreeMap<String, String>) -> ComponentVal {
        ComponentVal::List(
            docs.iter()
                .map(|(uri, text)| {
                    ComponentVal::Record(vec![
                        ("uri".to_owned(), ComponentVal::String(uri.clone())),
                        ("text".to_owned(), ComponentVal::String(text.clone())),
                    ])
                })
                .collect(),
        )
    }

    fn wit_field<'a>(val: &'a ComponentVal, name: &str) -> &'a ComponentVal {
        let ComponentVal::Record(fields) = val else {
            panic!("expected record, got {val:?}");
        };
        &fields.iter().find(|(k, _)| k == name).expect("record field").1
    }

    fn wit_list(val: &ComponentVal) -> &[ComponentVal] {
        let ComponentVal::List(items) = val else {
            panic!("expected list, got {val:?}");
        };
        items
    }

    fn wit_span(val: &ComponentVal) -> (u32, u32) {
        let (ComponentVal::U32(start), ComponentVal::U32(end)) =
            (wit_field(val, "start"), wit_field(val, "end"))
        else {
            panic!("expected byte-span, got {val:?}");
        };
        (*start, *end)
    }

    #[test]
    fn wasm_component_analyze_export_uses_explicit_uri_and_saturates() {
        let (_, _, wasm) = shapes_providers();
        let dispatcher = wasm.warm_dispatcher().expect("dispatcher");
        let cancel = CancelToken::new();
        let docs = BTreeMap::from([(SHAPES_A.to_owned(), "abc\nxyz\n".to_owned())]);
        let raw = invoke_with_cancel_bridge(
            dispatcher,
            "analyze",
            &[encode_doc_inputs(&docs), ComponentVal::U8(7)],
            DEFAULT_IDE_WASM_FUEL_PER_CALL,
            DEFAULT_IDE_WASM_MAX_MEMORY_BYTES,
            &cancel,
            cancel.snapshot_gen(),
        )
        .expect("analyze export");
        let out = unwrap_wit_result(raw).expect("analyze ok");

        let diags = wit_list(wit_field(&out, "diagnostics"));
        let related = wit_list(wit_field(&diags[0], "related"));
        let related_spans: Vec<_> = related.iter().map(|r| wit_span(wit_field(r, "span"))).collect();
        assert_eq!(related_spans, [(0, 0), (0, 0), (1, 2)]);
        let huge: Vec<_> = diags[3..].iter().map(|d| wit_span(wit_field(d, "span"))).collect();
        assert_eq!(huge, [(2, u32::MAX), (u32::MAX, u32::MAX)]);

        let symbols: Vec<_> = wit_list(wit_field(&out, "symbols"))
            .iter()
            .map(|s| wit_span(wit_field(s, "span")))
            .collect();
        assert_eq!(symbols, [(1, 3), (5, 5), (1, u32::MAX), (0, 0), (0, 0), (0, 0)]);

        let refs: Vec<_> = wit_list(wit_field(&out, "refs"))
            .iter()
            .map(|r| wit_field(r, "name").clone())
            .collect();
        assert_eq!(
            refs,
            [ComponentVal::Option(Some(Box::new(ComponentVal::String(
                "closed-point".to_owned()
            ))))]
        );
    }

    #[test]
    fn wasm_ide_provider_mixed_backend_per_hook_routing_and_strict_sandbox_on_toy_lang_tools() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../kayo-lang-eval/tests/fixtures/ide/toy_lang_tools");
        let handlers = kayo_lang_eval::lang::tool_registry::discover_project_tools(&dir, None)
            .expect("discover toy_lang_tools");
        let handler = kayo_lang_eval::lang::tool_registry::select_handler_for_effect(
            &handlers, "IdeCore", None,
        )
        .expect("select ToyLangToolsIde");
        let rule_fn = |name: &str| {
            handler
                .info
                .rules
                .iter()
                .find(|r| r.name == name)
                .and_then(|r| r.synthetic_fn.clone())
                .unwrap_or_else(|| panic!("missing synthetic fn for `{name}`"))
        };
        let ide = IdeManifestSpec {
            grammar: Some("ToyLang".to_owned()),
            extensions: vec!["toy".to_owned()],
            diag: Some(rule_fn("diag")),
            symbols: Some(rule_fn("symbols")),
            refs: Some(rule_fn("refs")),
            hover: Some(rule_fn("hover")),
        };
        let core = Arc::clone(&handler.core);
        let core_eval = CoreEvalIdeProvider::new(
            Arc::clone(&core),
            Some(ide.clone()),
            "toy-lang-tools".to_owned(),
        );
        let native = NativeIdeProvider::new(
            Arc::clone(&core),
            Some(ide.clone()),
            "toy-lang-tools".to_owned(),
        );
        let wasm = WasmComponentIdeProvider::new(
            Arc::clone(&core),
            Some(ide.clone()),
            "toy-lang-tools".to_owned(),
        );
        let strict_wasm =
            WasmComponentIdeProvider::new(core, Some(ide), "toy-lang-tools-strict".to_owned())
                .with_strict_sandbox(true);

        let expected_span_of = IdeHookSpanOf {
            diag: true,
            symbols: false,
            refs: false,
            hover: false,
        };
        assert_eq!(wasm.hook_span_of(), expected_span_of);
        assert!(!wasm.uses_span_of());
        assert_eq!(strict_wasm.hook_span_of(), expected_span_of);

        let uri = "file:///sample.toy";
        let src = "let x = 1;\nlet x = 2;\neval x + y;\n";
        let docs = BTreeMap::from([(uri.to_owned(), src.to_owned())]);
        let cancel = CancelToken::new();

        // Non-strict Wasm executes symbols + refs inside Wasmtime while routing ONLY diag to CoreEval.
        let expected_core = core_eval
            .analyze(&docs, Some(uri), &cancel)
            .expect("core_eval analyze");
        let expected_native = native
            .analyze(&docs, Some(uri), &cancel)
            .expect("native analyze");
        let actual_wasm = wasm
            .analyze(&docs, Some(uri), &cancel)
            .expect("wasm mixed analyze");
        assert_eq!(actual_wasm, expected_core);
        assert_eq!(actual_wasm, expected_native);
        assert_eq!(
            wasm.wasm_execution_count(),
            2,
            "symbols + refs must run in Wasmtime while only diag falls back to CoreEval"
        );

        let expected_hover = core_eval
            .hover(&docs, uri, 1, 5, &cancel)
            .expect("core_eval hover");
        assert_eq!(
            wasm.hover(&docs, uri, 1, 5, &cancel).expect("wasm hover"),
            expected_hover
        );
        assert_eq!(wasm.wasm_execution_count(), 3);

        // Strict Wasm sandbox refuses `diag` (which uses `span_of`), while succeeding on
        // `symbols`, `refs`, and `hover` inside Wasmtime!
        let strict_full_err = strict_wasm
            .analyze(&docs, Some(uri), &cancel)
            .expect_err("strict wasm analyze must refuse span_of diag");
        assert!(
            matches!(strict_full_err, IdeProviderError::SpecError(ref msg) if msg.contains("span_of")),
            "expected span_of refusal, got: {strict_full_err:?}"
        );
        let strict_diag_err = strict_wasm
            .analyze_selected(&docs, Some(uri), true, false, false, &cancel)
            .expect_err("strict wasm analyze_selected(diag) must refuse span_of");
        assert!(
            matches!(strict_diag_err, IdeProviderError::SpecError(ref msg) if msg.contains("span_of")),
            "expected span_of refusal, got: {strict_diag_err:?}"
        );

        let files_arg = json!([[uri, src]]);
        let strict_diag_q_err = strict_wasm
            .eval_query(&rule_fn("diag"), std::slice::from_ref(&files_arg), &cancel)
            .expect_err("strict wasm eval_query(diag) must refuse span_of");
        assert!(
            matches!(strict_diag_q_err, IdeProviderError::SpecError(ref msg) if msg.contains("span_of")),
            "expected span_of refusal, got: {strict_diag_q_err:?}"
        );

        let strict_pure = strict_wasm
            .analyze_selected(&docs, Some(uri), false, true, true, &cancel)
            .expect("strict wasm analyze_selected(symbols, refs) must succeed in Wasmtime");
        assert!(strict_pure.diagnostics.is_empty());
        assert_eq!(strict_pure.symbols, expected_core.symbols);
        assert_eq!(strict_pure.refs, expected_core.refs);

        let strict_hover = strict_wasm
            .hover(&docs, uri, 1, 5, &cancel)
            .expect("strict wasm hover must succeed in Wasmtime");
        assert_eq!(strict_hover, expected_hover);

        assert_eq!(
            strict_wasm
                .eval_query(&rule_fn("symbols"), std::slice::from_ref(&files_arg), &cancel)
                .expect("strict wasm eval_query symbols"),
            core_eval
                .eval_query(&rule_fn("symbols"), std::slice::from_ref(&files_arg), &cancel)
                .expect("core_eval eval_query symbols")
        );
        assert_eq!(
            strict_wasm
                .eval_query(&rule_fn("refs"), std::slice::from_ref(&files_arg), &cancel)
                .expect("strict wasm eval_query refs"),
            core_eval
                .eval_query(&rule_fn("refs"), std::slice::from_ref(&files_arg), &cancel)
                .expect("core_eval eval_query refs")
        );
        assert_eq!(
            strict_wasm
                .eval_query(
                    &rule_fn("hover"),
                    &[files_arg.clone(), json!(uri), json!(4)],
                    &cancel
                )
                .expect("strict wasm eval_query hover"),
            core_eval
                .eval_query(
                    &rule_fn("hover"),
                    &[files_arg, json!(uri), json!(4)],
                    &cancel
                )
                .expect("core_eval eval_query hover")
        );
        assert_eq!(
            strict_wasm.wasm_execution_count(),
            6,
            "strict wasm must have executed symbols, refs, hover (both hook + eval_query) in Wasmtime"
        );
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn wasm_provider_handles_machine_rule_hooks_and_unresolved_hooks() {
        let src = r#"
pub struct MiniDiag {
    uri: Str,
    start: U64,
    end: U64,
    severity: Str,
    message: Str,
}

pub machine Lint {
    tapes { seen: U64 }
    rule diag(files: List<(Str, Str)>) -> List<MiniDiag> {
        seen: n => n + 1
    } where {
        let _ = files;
        [new MiniDiag {
            uri: "file:///a.kayo",
            start: 0,
            end: 1,
            severity: "warning",
            message: "lint-hit",
        }]
    }
}
"#;
        let core = Arc::new(crate::lang::elaborate_spec(src).expect("elaborate Lint"));
        let ide = IdeManifestSpec {
            diag: Some("Lint::diag".to_owned()),
            ..IdeManifestSpec::default()
        };
        let docs = BTreeMap::from([("file:///a.kayo".to_owned(), "x".to_owned())]);
        let cancel = CancelToken::new();

        let non_strict = WasmComponentIdeProvider::new(
            Arc::clone(&core),
            Some(ide.clone()),
            "lint".to_owned(),
        );
        let fallback_out = non_strict
            .analyze(&docs, None, &cancel)
            .expect("non-strict wasm falls back to CoreEval for machine rule");
        assert_eq!(fallback_out.diagnostics.len(), 1);
        assert!(!non_strict.ran_in_wasm());

        let strict = WasmComponentIdeProvider::new(Arc::clone(&core), Some(ide), "lint".to_owned())
            .with_strict_sandbox(true);
        let strict_err = strict
            .analyze(&docs, None, &cancel)
            .expect_err("strict wasm must refuse machine-rule hook");
        assert!(
            matches!(strict_err, IdeProviderError::SpecError(ref msg) if msg.contains("machine-rule")),
            "expected strict SpecError for machine-rule hook, got {strict_err:?}"
        );

        let bad_ide = IdeManifestSpec {
            diag: Some("Missing::nope".to_owned()),
            ..IdeManifestSpec::default()
        };
        let bad = WasmComponentIdeProvider::new(Arc::clone(&core), Some(bad_ide), "bad".to_owned())
            .with_strict_sandbox(true);
        let bad_err = bad
            .analyze(&docs, None, &cancel)
            .expect_err("unresolved configured hook must error");
        assert!(
            matches!(bad_err, IdeProviderError::SpecError(ref msg) if msg.contains("Missing::nope")),
            "expected SpecError mentioning Missing::nope, got {bad_err:?}"
        );
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn wasm_component_compilation_succeeds_without_cargo_manifest_dir_in_env() {
        const SENTINEL: &str = "KAYO_TEST_WASM_NO_CARGO_MANIFEST_DIR";
        if std::env::var_os(SENTINEL).is_some() {
            assert!(
                std::env::var_os("CARGO_MANIFEST_DIR").is_none(),
                "CARGO_MANIFEST_DIR must be absent in child test process"
            );
            let core = crate::lang::elaborate_spec("pub fn add_one(x: U64) -> U64 { x + 1 }\n")
                .expect("elaborate add_one");
            let ide = IdeManifestSpec::default();
            let (lib_rs, shim_rs) = prepare_wasm_sources(&core, &ide).expect("prepare wasm");
            let tc = ensure_wasm_toolchain_cache().expect("toolchain cache");
            let tmp = tempfile::tempdir().expect("tempdir");
            let bytes = compile_wasm_component_in_dir(&tc, tmp.path(), &lib_rs, &shim_rs)
                .expect("compile wasm component without CARGO_MANIFEST_DIR");
            assert!(!bytes.is_empty());
            return;
        }
        let exe = std::env::current_exe().expect("current_exe");
        let out = kayo_process::run(
            &kayo_process::ProcessSpec::new(&exe)
                .env_remove("CARGO_MANIFEST_DIR")
                .env(SENTINEL, "1")
                .args([
                    "--exact",
                    "lang::ide_wasm::tests::wasm_component_compilation_succeeds_without_cargo_manifest_dir_in_env",
                    "--nocapture",
                ])
                .timeout(Duration::from_secs(300)),
        )
        .expect("spawn child test");
        assert!(
            out.success(),
            "wasm component compilation failed without CARGO_MANIFEST_DIR:\nstdout:\n{}\nstderr:\n{}",
            out.stdout_lossy(),
            out.stderr_lossy()
        );
    }
}

#[cfg(test)]
mod syntax_arena_tests {
    use std::collections::BTreeMap;

    use kayo_budget::NormativeLimits;
    use kayo_lang_eval::lang::tool_registry::{discover_project_tools, select_handler_for_effect};
    use serde_json::json;

    use super::super::compare::{CanonicalOutcome, CompareLeg, evaluate_core_leg_batch_with_hooks};
    use super::super::tool_provider::{
        ToolBackendSupport, ToolSandbox, call_tool_rule, rule_backend_support,
    };
    use crate::lang::elaborate_spec;

    const TOY_LANG_TOOL_SRC: &str = r#"
enum ToyExpr {
    Num(Int),
    Var(Str),
    Add(ToyExpr, ToyExpr),
}

enum ToyStmt {
    Let(Str, ToyExpr),
}

enum ToyProg {
    Prog(List<ToyStmt>),
}

tokens ToyLex {
    #[skip] LineComment = "//[^\n]*",
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}

grammar ToyLang: ToyLex <-> ToyProg {
    ToyProg {
        stmts:ToyStmt* <-> ToyProg::Prog(stmts);
    }
    ToyStmt {
        "let" name:Ident "=" rhs:ToyExpr ";" <-> ToyStmt::Let(name, rhs);
    }
    ToyExpr {
        Num(n) <-> ToyExpr::Num(n);
        Ident(s) <-> ToyExpr::Var(s);
        a:ToyExpr "+" b:ToyExpr <-> ToyExpr::Add(a, b);
        "(" e:ToyExpr ")" <-> e;
        precedence {
            left ToyExpr::Add;
        }
    }
}

pub struct IdentSpan {
    name: Str,
    start: U64,
    end: U64,
    line: U64,
    col: U64,
}

pub effect IdentExtractor {
    fn extract_tree(src: Str) -> Result<List<IdentSpan>, Str>;
    fn extract_flat(src: Str) -> Result<List<IdentSpan>, Str>;
}

#[decreases(budget)]
fn walk_dfs(
    arena: SyntaxArena,
    work: List<U64>,
    budget: U64,
    acc: List<IdentSpan>,
) -> List<IdentSpan> {
    if budget == 0 {
        acc
    } else {
        match List::get(work, 0) {
            Option::None => acc,
            Option::Some(id) => {
                let rest = List::drop(work, 1);
                if SyntaxArena::node_is_leaf(arena, id) {
                    let next_acc = if SyntaxArena::node_kind(arena, id) == "Ident" {
                        let sp = SyntaxArena::node_span(arena, id);
                        List::push(
                            acc,
                            new IdentSpan {
                                name: SyntaxArena::leaf_text(arena, id),
                                start: sp.start,
                                end: sp.end,
                                line: sp.line,
                                col: sp.col,
                            },
                        )
                    } else {
                        acc
                    };
                    walk_dfs(arena, rest, budget - 1, next_acc)
                } else {
                    let kids = SyntaxArena::children(arena, id);
                    let next_work = List::concat(kids, rest);
                    walk_dfs(arena, next_work, budget - 1, acc)
                }
            }
        }
    }
}

#[decreases(total - idx)]
fn scan_flat(
    arena: SyntaxArena,
    idx: U64,
    total: U64,
    acc: List<IdentSpan>,
) -> List<IdentSpan> requires idx <= total {
    if idx == total {
        acc
    } else {
        let next_acc = if SyntaxArena::node_is_leaf(arena, idx)
            && SyntaxArena::node_kind(arena, idx) == "Ident"
        {
            let sp = SyntaxArena::node_span(arena, idx);
            List::push(
                acc,
                new IdentSpan {
                    name: SyntaxArena::leaf_text(arena, idx),
                    start: sp.start,
                    end: sp.end,
                    line: sp.line,
                    col: sp.col,
                },
            )
        } else {
            acc
        };
        scan_flat(arena, idx + 1, total, next_acc)
    }
}

fn do_extract_tree(src: Str) -> Result<List<IdentSpan>, Str> {
    match ToyLang_parse_arena(src) {
        Result::Err(msg) => Result::Err(msg),
        Result::Ok(arena) => {
            let root = SyntaxArena::root(arena);
            let total = SyntaxArena::node_count(arena);
            Result::Ok(walk_dfs(arena, [root], total + 1, []))
        }
    }
}

fn do_extract_flat(src: Str) -> Result<List<IdentSpan>, Str> {
    match ToyLang_parse_arena(src) {
        Result::Err(msg) => Result::Err(msg),
        Result::Ok(arena) => {
            let total = SyntaxArena::node_count(arena);
            Result::Ok(scan_flat(arena, 0, total, []))
        }
    }
}

pub machine ToyLangWalker : IdentExtractor {
    rule extract_tree = do_extract_tree;
    rule extract_flat = do_extract_flat;
}
"#;

    const WORLD1_STUB_SRC: &str = "fn stub(x: U64) -> U64 { x }\n";

    fn write_toy_lang_tool_project() -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"toy-lang-arena-test\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\ntoy_walker = \"tools/toy_walker.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), WORLD1_STUB_SRC)
            .expect("write src/main.kayo");
        std::fs::write(dir.path().join("tools/toy_walker.kayo"), TOY_LANG_TOOL_SRC)
            .expect("write tools/toy_walker.kayo");
        dir
    }

    #[test]
    fn syntax_arena_toy_lang_walker_core_native_wasm_parity() {
        let dir = write_toy_lang_tool_project();
        let discovered = discover_project_tools(dir.path(), Some("toy_walker")).expect("discover");
        let handler = select_handler_for_effect(&discovered, "IdentExtractor", None)
            .expect("select IdentExtractor handler");

        for rule_name in ["extract_tree", "extract_flat"] {
            let rule = handler
                .info
                .rules
                .iter()
                .find(|r| r.name == rule_name)
                .expect("rule");
            assert_eq!(
                rule_backend_support(&handler.core, &handler.info, rule),
                ToolBackendSupport {
                    core: true,
                    native: true,
                    wasm: cfg!(feature = "wasm-hooks"),
                },
                "SyntaxArena walker `{rule_name}` must have zero span_of dependency"
            );
        }

        let sample = "// header\nlet alpha = 1 + beta;\nlet gamma = (alpha + delta);\n";
        let alpha1 = sample.find("alpha").expect("alpha1");
        let beta = sample.find("beta").expect("beta");
        let gamma = sample.find("gamma").expect("gamma");
        let alpha2 = sample.rfind("alpha").expect("alpha2");
        let delta = sample.find("delta").expect("delta");
        let expected_ok = json!({
            "Ok": [
                { "name": "alpha", "start": alpha1, "end": alpha1 + 5, "line": 2, "col": 5 },
                { "name": "beta",  "start": beta,   "end": beta + 4,   "line": 2, "col": 17 },
                { "name": "gamma", "start": gamma,  "end": gamma + 5,  "line": 3, "col": 5 },
                { "name": "alpha", "start": alpha2, "end": alpha2 + 5, "line": 3, "col": 14 },
                { "name": "delta", "start": delta,  "end": delta + 5,  "line": 3, "col": 22 },
            ]
        });

        for rule_name in ["extract_tree", "extract_flat"] {
            let args = json!([sample]);
            let core_out = call_tool_rule(
                handler,
                rule_name,
                &args,
                None,
                ToolSandbox::Core,
                NormativeLimits::DEFAULT,
            )
            .expect("core call");
            assert_eq!(core_out.backend, "core");
            assert_eq!(core_out.result, expected_ok, "{rule_name} core mismatch");

            let native_out = call_tool_rule(
                handler,
                rule_name,
                &args,
                None,
                ToolSandbox::Native,
                NormativeLimits::DEFAULT,
            )
            .expect("native call");
            assert_eq!(native_out.backend, "native");
            assert_eq!(native_out.result, core_out.result, "{rule_name} native parity");

            #[cfg(feature = "wasm-hooks")]
            {
                let wasm_out = call_tool_rule(
                    handler,
                    rule_name,
                    &args,
                    None,
                    ToolSandbox::Wasm,
                    NormativeLimits::DEFAULT,
                )
                .expect("strict wasm call");
                assert_eq!(wasm_out.backend, "wasm");
                assert_eq!(wasm_out.result, core_out.result, "{rule_name} wasm parity");
            }
        }

        // Parse error parity across CoreEval, Native, and Wasm.
        let bad_args = json!(["let = ;"]);
        let bad_core = call_tool_rule(
            handler,
            "extract_tree",
            &bad_args,
            None,
            ToolSandbox::Core,
            NormativeLimits::DEFAULT,
        )
        .expect("bad core");
        assert_eq!(bad_core.result, json!({ "Err": "parse-error" }));

        let bad_native = call_tool_rule(
            handler,
            "extract_tree",
            &bad_args,
            None,
            ToolSandbox::Native,
            NormativeLimits::DEFAULT,
        )
        .expect("bad native");
        assert_eq!(bad_native.backend, "native");
        assert_eq!(bad_native.result, bad_core.result);

        #[cfg(feature = "wasm-hooks")]
        {
            let bad_wasm = call_tool_rule(
                handler,
                "extract_tree",
                &bad_args,
                None,
                ToolSandbox::Wasm,
                NormativeLimits::DEFAULT,
            )
            .expect("bad wasm");
            assert_eq!(bad_wasm.backend, "wasm");
            assert_eq!(bad_wasm.result, bad_core.result);
        }
    }

    #[test]
    fn syntax_arena_direct_value_and_o1_builtins_core_native_parity() {
        let spec = r#"
enum ToyExpr { Num(Int), Var(Str), Add(ToyExpr, ToyExpr) }
tokens ToyLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
grammar ToyG: ToyLex <-> ToyExpr {
    ToyExpr {
        Num(n) <-> ToyExpr::Num(n);
        Ident(s) <-> ToyExpr::Var(s);
        a:ToyExpr "+" b:ToyExpr <-> ToyExpr::Add(a, b);
        precedence { left ToyExpr::Add; }
    }
}

struct O1Check {
    source: Str,
    root_children: U64,
    first_child: Option<U64>,
    oob_kind: Str,
    oob_leaf: Bool,
    oob_span: Span,
    root_leaf_text: Str,
}

fn check_o1(src: Str) -> Result<O1Check, Str> {
    match ToyG_parse_arena(src) {
        Result::Err(e) => Result::Err(e),
        Result::Ok(a) => {
            let root = SyntaxArena::root(a);
            let c0 = SyntaxArena::child_at(a, root, 0);
            let oob_sp = SyntaxArena::node_span(a, 999999);
            Result::Ok(new O1Check {
                source: SyntaxArena::source(a),
                root_children: SyntaxArena::child_count(a, root),
                first_child: c0,
                oob_kind: SyntaxArena::node_kind(a, 999999),
                oob_leaf: SyntaxArena::node_is_leaf(a, 999999),
                oob_span: oob_sp,
                root_leaf_text: SyntaxArena::leaf_text(a, root),
            })
        }
    }
}

test direct_arena { ToyG_parse_arena("foo + 42") }
test direct_err { ToyG_parse_arena("+ +") }
test o1_queries { check_o1("foo + 42") }
"#;
        let core = elaborate_spec(spec).expect("elaborate");
        let tests: Vec<_> = core.tests.iter().collect();
        let hooks = BTreeMap::new();
        let core_outcomes =
            evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &hooks);
        let native_outcomes =
            evaluate_core_leg_batch_with_hooks(CompareLeg::Native, &core, &tests, &hooks);
        assert!(
            core_outcomes
                .iter()
                .all(|o| matches!(o, CanonicalOutcome::Finished { .. })),
            "{core_outcomes:?}"
        );
        assert_eq!(native_outcomes, core_outcomes);
    }
}
