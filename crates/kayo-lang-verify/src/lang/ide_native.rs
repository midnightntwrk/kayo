#![forbid(unsafe_code)]
//! Persistent `-O2` native runner implementation of the IDE semantic provider contract.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use kayo_budget::NormativeLimits;
use kayo_lang_core::lang::core_ir::{
    CoreGrammar, CoreProgram, DeclNamespace, IntWidth, Param, TypeExpr,
};
use kayo_lang_core::lang::ide::IdeHover;
use kayo_lang_core::lang::ide_contract::{
    CancelToken, IdeCapabilities, IdeProviderError, IdeSemanticOutput, IdeSemanticProvider,
};
use kayo_lang_core::lang::manifest::IdeManifestSpec;
use kayo_lang_core::lang::u256::KayoU256;
use kayo_lang_core::lang::val::{Val, mask_width};
use kayo_lang_eval::lang::ide_provider::{
    CoreEvalIdeProvider, DocLineTable, IdeHookSpanOf, fn_or_rule_uses_span_of,
    ide_hook_span_of_map, json_to_val_for_type, project_diagnostics_json, project_hover_json,
    project_refs_json, project_symbols_json, slice_pure_for_native, validate_array_or_null,
};
use serde_json::Value as JsonValue;

use super::native_runner::{NativeJsonOutcome, NativeJsonSession};

/// Persistent `-O2` native runner implementation of [`IdeSemanticProvider`] with automatic
/// [`CoreEvalIdeProvider`] fallback when hooks rely on CST `span_of` or unsupported hook input
/// shapes. Native compilation failures, worker crashes, and timeouts are surfaced directly as
/// [`IdeProviderError`] rather than silently falling back to `CoreEval`.
pub struct NativeIdeProvider {
    fallback: CoreEvalIdeProvider,
    core: Arc<CoreProgram>,
    ide: IdeManifestSpec,
    has_cst_source: bool,
    hook_span_of: IdeHookSpanOf,
    all_hooks_use_span_of: bool,
    session: OnceLock<Result<NativeJsonSession, String>>,
    native_executions: AtomicU64,
    limits: NormativeLimits,
    grammar: Option<String>,
    diag_hook: Option<ResolvedHook>,
    symbols_hook: Option<ResolvedHook>,
    refs_hook: Option<ResolvedHook>,
    hover_hook: Option<ResolvedHook>,
}

impl std::fmt::Debug for NativeIdeProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NativeIdeProvider")
            .field("world1_digest", &self.core.semantic_digest)
            .field("hook_span_of", &self.hook_span_of)
            .field("uses_span_of", &self.all_hooks_use_span_of)
            .field("ran_natively", &self.ran_natively())
            .field("session_initialized", &self.session.get().is_some())
            .finish_non_exhaustive()
    }
}

impl NativeIdeProvider {
    /// Creates a new [`NativeIdeProvider`] for a sealed [`CoreProgram`] and optional `[ide]`
    /// manifest section.
    ///
    /// Native compilation is deferred until the first eligible invocation so specs whose `[ide]`
    /// hooks all require CST `span_of` incur zero native codegen overhead.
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
        let grammar = ide_spec
            .grammar
            .as_deref()
            .and_then(|name| resolve_grammar(&core, name))
            .map(|g| g.name.clone());
        let diag_hook = ide_spec.diag.as_deref().and_then(|n| resolve_hook(&core, n));
        let symbols_hook = ide_spec
            .symbols
            .as_deref()
            .and_then(|n| resolve_hook(&core, n));
        let refs_hook = ide_spec.refs.as_deref().and_then(|n| resolve_hook(&core, n));
        let hover_hook = ide_spec
            .hover
            .as_deref()
            .and_then(|n| resolve_hook(&core, n));
        Self {
            fallback,
            core,
            ide: ide_spec,
            has_cst_source,
            hook_span_of,
            all_hooks_use_span_of,
            session: OnceLock::new(),
            native_executions: AtomicU64::new(0),
            limits: NormativeLimits::DEFAULT,
            grammar,
            diag_hook,
            symbols_hook,
            refs_hook,
            hover_hook,
        }
    }

    /// Overrides the [`NormativeLimits`] applied during both native and fallback evaluations.
    #[must_use]
    pub fn with_limits(mut self, limits: NormativeLimits) -> Self {
        self.limits = limits;
        self.fallback = self.fallback.with_limits(limits);
        self
    }

    /// Returns `true` if at least one hook or query has executed on the compiled native runner.
    #[must_use]
    pub fn ran_natively(&self) -> bool {
        self.native_execution_count() > 0
    }

    /// Returns the total number of native runner hook/query executions completed by this provider.
    #[must_use]
    pub fn native_execution_count(&self) -> u64 {
        self.native_executions.load(Ordering::Acquire)
    }

    /// Returns per-hook CST `span_of` reachability flags for this provider's `[ide]` hooks.
    #[must_use]
    pub const fn hook_span_of(&self) -> IdeHookSpanOf {
        self.hook_span_of
    }

    /// Returns `true` when all configured `[ide]` hooks require CST `span_of` and therefore
    /// bypass native compilation completely in favor of [`CoreEvalIdeProvider`].
    #[must_use]
    pub const fn uses_span_of(&self) -> bool {
        self.all_hooks_use_span_of
    }

    /// Returns the underlying sealed [`CoreProgram`].
    #[must_use]
    pub const fn core_program(&self) -> &Arc<CoreProgram> {
        &self.core
    }

    /// Returns the `[ide]` manifest configuration used by this provider.
    #[must_use]
    pub const fn ide_spec(&self) -> &IdeManifestSpec {
        &self.ide
    }

    fn warm_session(&self) -> Result<&NativeJsonSession, IdeProviderError> {
        self.session
            .get_or_init(|| {
                let target = slice_pure_for_native(&self.core)?;
                NativeJsonSession::compile(target.as_ref())
            })
            .as_ref()
            .map_err(|e| IdeProviderError::SpecError(format!("native sandbox unavailable: {e}")))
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
                    && matches!(args.as_slice(), [TypeExpr::Named(inner, inner_args)] if inner_args.is_empty() && inner == &g.ast_ty)
        )
    }

    fn classify_analyze_input(&self, hook: &ResolvedHook) -> AnalyzeInputMode {
        match hook.params.as_slice() {
            [p] if is_files_list_type(&p.ty) => AnalyzeInputMode::FilesList,
            [p] if self.is_grammar_ast_type(&p.ty) => AnalyzeInputMode::GrammarAst,
            [p] if self.is_grammar_cst_type(&p.ty) => AnalyzeInputMode::GrammarCst,
            [p] if matches!(p.ty, TypeExpr::Str) => AnalyzeInputMode::DocText,
            [p0, p1] if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str)) => {
                AnalyzeInputMode::UriAndText
            }
            _ => AnalyzeInputMode::Unsupported,
        }
    }

    fn hook_is_natively_supported(session: &NativeJsonSession, hook: &ResolvedHook) -> bool {
        match &hook.kind {
            HookKind::Query => session.supports_query(&hook.canonical_name),
            HookKind::Fn => session.supports_fn(&hook.canonical_name),
            HookKind::MachineRule { .. } => false,
        }
    }

    fn invoke_native_hook(
        &self,
        session: &NativeJsonSession,
        hook: &ResolvedHook,
        args: &[Val],
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<JsonValue, IdeProviderError> {
        check_cancel(cancel, expected_gen)?;
        let outcome = match &hook.kind {
            HookKind::Query => session.invoke_query_json(&hook.canonical_name, args, self.limits),
            HookKind::Fn => session.invoke_fn_json(&hook.canonical_name, args, self.limits),
            HookKind::MachineRule { .. } => {
                return Err(IdeProviderError::Unsupported(format!(
                    "native runner cannot invoke machine rule hook `{}` directly",
                    hook.canonical_name
                )));
            }
        }
        .map_err(map_native_worker_error)?;
        check_cancel(cancel, expected_gen)?;
        match outcome {
            NativeJsonOutcome::Finished { value } => {
                self.native_executions.fetch_add(1, Ordering::AcqRel);
                Ok(value)
            }
            NativeJsonOutcome::Refused { code, .. } => {
                self.native_executions.fetch_add(1, Ordering::AcqRel);
                Err(IdeProviderError::SpecError(code))
            }
            NativeJsonOutcome::Incomplete { reason } => {
                self.native_executions.fetch_add(1, Ordering::AcqRel);
                Err(IdeProviderError::BudgetExceeded(reason))
            }
            NativeJsonOutcome::Error { message } => Err(map_native_worker_error(message)),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches one analyze hook across target documents with cancel snapshot"
    )]
    fn run_native_analyze_hook(
        &self,
        session: &NativeJsonSession,
        hook: &ResolvedHook,
        mode: AnalyzeInputMode,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Option<HookRows>, IdeProviderError> {
        if !Self::hook_is_natively_supported(session, hook) {
            return Ok(None);
        }
        match mode {
            AnalyzeInputMode::FilesList => {
                let args = [docs_to_val(docs)];
                let val = self.invoke_native_hook(session, hook, &args, cancel, expected_gen)?;
                Ok(Some(vec![(focus_uri.map(str::to_owned), val)]))
            }
            AnalyzeInputMode::DocText => {
                let mut out = Vec::new();
                for (uri, text) in target_docs(docs, focus_uri) {
                    let args = [Val::str(text)];
                    let val =
                        self.invoke_native_hook(session, hook, &args, cancel, expected_gen)?;
                    out.push((Some(uri.to_owned()), val));
                }
                Ok(Some(out))
            }
            AnalyzeInputMode::UriAndText => {
                let mut out = Vec::new();
                for (uri, text) in target_docs(docs, focus_uri) {
                    let args = [Val::str(uri), Val::str(text)];
                    let val =
                        self.invoke_native_hook(session, hook, &args, cancel, expected_gen)?;
                    out.push((Some(uri.to_owned()), val));
                }
                Ok(Some(out))
            }
            AnalyzeInputMode::GrammarAst
            | AnalyzeInputMode::GrammarCst
            | AnalyzeInputMode::Unsupported => Ok(None),
        }
    }

    fn build_native_hover_args(
        hook: &ResolvedHook,
        docs: &BTreeMap<String, String>,
        uri: &str,
        text: &str,
        line: u32,
        col: u32,
        byte_offset: usize,
    ) -> Option<Vec<Val>> {
        let offset_u64 = u64::try_from(byte_offset).unwrap_or(u64::MAX);
        match hook.params.as_slice() {
            [p0, p1, p2]
                if is_files_list_type(&p0.ty)
                    && matches!(p1.ty, TypeExpr::Str)
                    && is_int_type(&p2.ty) =>
            {
                Some(vec![
                    docs_to_val(docs),
                    Val::str(uri),
                    int_val_for_type(offset_u64, &p2.ty),
                ])
            }
            [p0, p1, p2, p3]
                if is_files_list_type(&p0.ty)
                    && matches!(p1.ty, TypeExpr::Str)
                    && is_int_type(&p2.ty)
                    && is_int_type(&p3.ty) =>
            {
                Some(vec![
                    docs_to_val(docs),
                    Val::str(uri),
                    int_val_for_type(u64::from(line), &p2.ty),
                    int_val_for_type(u64::from(col), &p3.ty),
                ])
            }
            [p0, p1] if matches!(p0.ty, TypeExpr::Str) && is_int_type(&p1.ty) => Some(vec![
                Val::str(text),
                int_val_for_type(offset_u64, &p1.ty),
            ]),
            [p0, p1, p2]
                if matches!(p0.ty, TypeExpr::Str) && is_int_type(&p1.ty) && is_int_type(&p2.ty) =>
            {
                Some(vec![
                    Val::str(text),
                    int_val_for_type(u64::from(line), &p1.ty),
                    int_val_for_type(u64::from(col), &p2.ty),
                ])
            }
            [p0, p1, p2]
                if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str))
                    && is_int_type(&p2.ty) =>
            {
                Some(vec![
                    Val::str(uri),
                    Val::str(text),
                    int_val_for_type(offset_u64, &p2.ty),
                ])
            }
            [p0, p1, p2, p3]
                if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str))
                    && is_int_type(&p2.ty)
                    && is_int_type(&p3.ty) =>
            {
                Some(vec![
                    Val::str(uri),
                    Val::str(text),
                    int_val_for_type(u64::from(line), &p2.ty),
                    int_val_for_type(u64::from(col), &p3.ty),
                ])
            }
            _ => None,
        }
    }
    fn plan_analyze_hook<'a>(
        &self,
        hook: Option<&'a ResolvedHook>,
        enabled: bool,
    ) -> Option<(&'a ResolvedHook, AnalyzeInputMode)> {
        enabled
            .then_some(hook)
            .flatten()
            .map(|h| (h, self.classify_analyze_input(h)))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "runs one native analyze hook and projects its validated JSON rows"
    )]
    fn run_and_project_native<T>(
        &self,
        session: &NativeJsonSession,
        plan: Option<(&ResolvedHook, AnalyzeInputMode)>,
        role: &str,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        cancel: &CancelToken,
        expected_gen: u64,
        out: &mut Vec<T>,
        project: impl Fn(&JsonValue, Option<&str>) -> Vec<T>,
    ) -> Result<bool, IdeProviderError> {
        let Some((hook, mode)) = plan else {
            return Ok(false);
        };
        let Some(rows) =
            self.run_native_analyze_hook(session, hook, mode, docs, focus_uri, cancel, expected_gen)?
        else {
            return Ok(true);
        };
        for (proj_focus, value) in rows {
            let _ = validate_array_or_null(&value, role)?;
            out.extend(project(&value, proj_focus.as_deref()));
        }
        Ok(false)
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

    /// Runs a selected subset of `[ide]` analyze hooks (`run_diag`, `run_symbols`, `run_refs`),
    /// routing each eligible hook natively and falling back to [`CoreEvalIdeProvider`] only for
    /// hooks requiring host CST `span_of`, machine rules, or unsupported input shapes.
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, unresolved configured hooks, compilation
    /// failure, worker failure, budget exhaustion, or malformed hook output.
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

        let diag_plan = self.plan_analyze_hook(self.diag_hook.as_ref(), run_diag);
        let sym_plan = self.plan_analyze_hook(self.symbols_hook.as_ref(), run_symbols);
        let ref_plan = self.plan_analyze_hook(self.refs_hook.as_ref(), run_refs);

        let diag_native = diag_plan.filter(|(h, m)| {
            !self.hook_span_of.diag
                && m.is_direct()
                && !matches!(h.kind, HookKind::MachineRule { .. })
        });
        let sym_native = sym_plan.filter(|(h, m)| {
            !self.hook_span_of.symbols
                && m.is_direct()
                && !matches!(h.kind, HookKind::MachineRule { .. })
        });
        let ref_native = ref_plan.filter(|(h, m)| {
            !self.hook_span_of.refs
                && m.is_direct()
                && !matches!(h.kind, HookKind::MachineRule { .. })
        });

        let mut fallback_diag = diag_plan.is_some() && diag_native.is_none();
        let mut fallback_sym = sym_plan.is_some() && sym_native.is_none();
        let mut fallback_ref = ref_plan.is_some() && ref_native.is_none();

        if diag_native.is_none() && sym_native.is_none() && ref_native.is_none() {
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

        let session = self.warm_session()?;
        check_cancel(cancel, expected_gen)?;

        let table = DocLineTable::from_docs(docs);
        let single_doc = docs.len() <= 1;
        let mut output = IdeSemanticOutput::default();

        if self.run_and_project_native(
            session, diag_native, "diag", docs, focus_uri, cancel, expected_gen,
            &mut output.diagnostics,
            |v, f| if single_doc { project_diagnostics_json(v, docs, f) } else { table.project_diagnostics(v, f) },
        )? {
            fallback_diag = true;
        }
        if self.run_and_project_native(
            session, sym_native, "symbols", docs, focus_uri, cancel, expected_gen,
            &mut output.symbols,
            |v, f| if single_doc { project_symbols_json(v, docs, f) } else { table.project_symbols(v, f) },
        )? {
            fallback_sym = true;
        }
        if self.run_and_project_native(
            session, ref_native, "refs", docs, focus_uri, cancel, expected_gen,
            &mut output.refs,
            |v, f| if single_doc { project_refs_json(v, docs, f) } else { table.project_refs(v, f) },
        )? {
            fallback_ref = true;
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

impl IdeSemanticProvider for NativeIdeProvider {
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
        if matches!(hook.kind, HookKind::MachineRule { .. }) {
            return self.fallback.hover(docs, uri, line, col, cancel);
        }
        let Some(text) = docs.get(uri) else {
            return Ok(None);
        };
        let table = DocLineTable::from_docs(docs);
        let Some(byte_offset) = table.byte_offset(uri, line, col) else {
            return Ok(None);
        };
        let Some(args) =
            Self::build_native_hover_args(hook, docs, uri, text, line, col, byte_offset)
        else {
            return self.fallback.hover(docs, uri, line, col, cancel);
        };
        let session = self.warm_session()?;
        if !Self::hook_is_natively_supported(session, hook) {
            return self.fallback.hover(docs, uri, line, col, cancel);
        }
        let value = self.invoke_native_hook(session, hook, &args, cancel, expected_gen)?;
        Ok(project_hover_json(&value, docs, Some(uri)))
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
            return self.fallback.eval_query(query_name, args, cancel);
        };
        if matches!(hook.kind, HookKind::MachineRule { .. }) {
            return self.fallback.eval_query(query_name, args, cancel);
        }
        if self.has_cst_source && fn_or_rule_uses_span_of(&self.core, &hook.canonical_name) {
            return self.fallback.eval_query(query_name, args, cancel);
        }
        if hook.params.len() != effective_args.len() {
            return self.fallback.eval_query(query_name, args, cancel);
        }
        let has_grammar_str_arg = hook
            .params
            .iter()
            .zip(effective_args)
            .any(|(p, a)| a.is_string() && is_any_grammar_param(&self.core, &p.ty));
        if has_grammar_str_arg {
            return self.fallback.eval_query(query_name, args, cancel);
        }

        let session = self.warm_session()?;
        if !Self::hook_is_natively_supported(session, &hook) {
            return self.fallback.eval_query(query_name, args, cancel);
        }

        let mut typed_args = Vec::with_capacity(effective_args.len());
        for (param, arg) in hook.params.iter().zip(effective_args) {
            typed_args.push(json_to_val_for_type(&self.core, &param.ty, arg)?);
        }
        self.invoke_native_hook(session, &hook, &typed_args, cancel, expected_gen)
    }
}

type HookRows = Vec<(Option<String>, JsonValue)>;

fn map_native_worker_error(message: String) -> IdeProviderError {
    if message.contains("timed out") {
        IdeProviderError::BudgetExceeded(message)
    } else {
        IdeProviderError::SpecError(format!("native worker failed: {message}"))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum HookKind {
    Query,
    Fn,
    MachineRule { machine: String, rule: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ResolvedHook {
    kind: HookKind,
    canonical_name: String,
    params: Vec<Param>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AnalyzeInputMode {
    FilesList,
    GrammarAst,
    GrammarCst,
    DocText,
    UriAndText,
    Unsupported,
}

impl AnalyzeInputMode {
    const fn is_direct(self) -> bool {
        matches!(self, Self::FilesList | Self::DocText | Self::UriAndText)
    }
}

fn check_cancel(cancel: &CancelToken, expected_gen: u64) -> Result<(), IdeProviderError> {
    if cancel.is_cancelled() || cancel.is_stale(expected_gen) {
        return Err(IdeProviderError::Cancelled);
    }
    Ok(())
}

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

fn resolve_grammar<'a>(core: &'a CoreProgram, name: &str) -> Option<&'a CoreGrammar> {
    resolve_decl_in_list(
        core,
        DeclNamespace::Grammar,
        name.trim(),
        &core.grammars,
        |g| g.name.as_str(),
    )
}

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

fn is_files_list_type(ty: &TypeExpr) -> bool {
    let TypeExpr::List(inner) = ty else {
        return false;
    };
    matches!(
        inner.as_ref(),
        TypeExpr::Tuple(a, b, false) if matches!((a.as_ref(), b.as_ref()), (TypeExpr::Str, TypeExpr::Str))
    )
}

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

fn int_val_for_type(value: u64, ty: &TypeExpr) -> Val {
    let width = IntWidth::from_type(ty);
    match width {
        IntWidth::Int => Val::Z(kayo_native_rt::KayoInt::from(value)),
        IntWidth::U256 => Val::U256(KayoU256::from_u64(value)),
        _ => Val::Int(width, mask_width(width, i128::from(value))),
    }
}

fn target_docs<'a>(
    docs: &'a BTreeMap<String, String>,
    focus_uri: Option<&'a str>,
) -> Vec<(&'a str, &'a str)> {
    if let Some(uri) = focus_uri {
        return docs
            .get_key_value(uri)
            .map(|(k, v)| vec![(k.as_str(), v.as_str())])
            .unwrap_or_default();
    }
    docs.iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect()
}

fn docs_to_val(docs: &BTreeMap<String, String>) -> Val {
    let entries: Vec<Val> = docs
        .iter()
        .map(|(uri, text)| {
            Val::Tuple(
                Box::new(Val::str(uri.clone())),
                Box::new(Val::str(text.clone())),
            )
        })
        .collect();
    Val::List(entries.into())
}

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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::backend::native::emit_json_runner_lib;
    use crate::lang::elaborate_spec;
    use crate::lang::project;
    use serde_json::json;

    fn load_ide_fixture(name: &str) -> (project::LoadedProject, CoreEvalIdeProvider, NativeIdeProvider) {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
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
            core,
            proj.manifest.ide.clone(),
            proj.manifest.name.clone(),
        );
        (proj, core_eval, native)
    }

    #[test]
    fn kayo_json_escapes_rfc8259_control_bytes_quotes_backslashes_newlines_and_unicode() {
        let src = r"
pub struct JsonPayload {
    text: Str,
    opt_some: Option<Str>,
    opt_none: Option<Str>,
    pair: (I64, U64),
    big: U256,
    ok_res: Result<U64, Str>,
    err_res: Result<U64, Str>,
    str_map: Map<Str, U64>,
    int_map: Map<U64, Str>,
    tag: Tag,
}

pub enum Tag {
    Plain,
    Tuple(Str),
    Named { label: Str },
}

pub fn echo_payload(s: Str) -> JsonPayload {
    new JsonPayload {
        text: s,
        opt_some: Option::Some(s),
        opt_none: Option::None,
        pair: (-7, 42),
        big: 999999999999999999999999999,
        ok_res: Result::Ok(11),
        err_res: Result::Err(s),
        str_map: Map::insert(Map::empty(), s, 1),
        int_map: Map::insert(Map::empty(), 3, s),
        tag: Tag::Named { label: s },
    }
}
";
        let core = elaborate_spec(src).expect("elaborate json escaping spec");
        let emitted = emit_json_runner_lib(&core);
        assert!(
            emitted.contains("pub trait KayoJson"),
            "emitted native lib must expose KayoJson"
        );
        assert!(
            emitted.contains("pub fn __kayo_json_escape_str"),
            "emitted native lib must include RFC 8259 escape helper"
        );
        assert!(
            emitted.contains("\\u{:04x}"),
            "control bytes must escape via \\u00xx"
        );
        assert!(
            emitted.contains("pub struct Span") && emitted.contains("impl KayoCanon for Span"),
            "Span and impl KayoCanon for Span must be emitted unconditionally"
        );

        let session = NativeJsonSession::compile(&core).expect("compile NativeJsonSession");
        let tricky = "\0\x01\x08\x0c\x1f\"\\\n\r\tλ🦀日本語";
        let outcome = session
            .invoke_fn_json(
                "echo_payload",
                &[Val::str(tricky)],
                NormativeLimits::DEFAULT,
            )
            .expect("invoke echo_payload");
        let NativeJsonOutcome::Finished { value } = outcome else {
            panic!("expected finished outcome, got {outcome:?}");
        };
        assert_eq!(value["text"], json!(tricky));
        assert_eq!(value["opt_some"], json!(tricky));
        assert_eq!(value["opt_none"], JsonValue::Null);
        assert_eq!(value["pair"], json!([-7, 42]));
        assert_eq!(value["big"], json!("999999999999999999999999999"));
        assert_eq!(value["ok_res"], json!({"Ok": 11}));
        assert_eq!(value["err_res"], json!({"Err": tricky}));
        assert_eq!(value["str_map"][tricky], json!(1));
        assert_eq!(value["int_map"], json!([[3, tricky]]));
        assert_eq!(
            value["tag"],
            json!({"enum": "Tag", "variant": "Named", "fields": {"label": tricky}})
        );

        let raw = serde_json::to_string(&value["text"]).expect("serialize text");
        assert!(raw.contains("\\u0000"), "NUL must escape as \\u0000: {raw}");
        assert!(raw.contains("\\u0001"), "0x01 must escape as \\u0001: {raw}");
        assert!(raw.contains("\\u001f"), "0x1f must escape as \\u001f: {raw}");
        assert!(!raw.contains("\\x"), "RFC 8259 forbids \\x escapes: {raw}");
        assert!(!raw.contains("\\0"), "RFC 8259 forbids \\0 escapes: {raw}");
    }

    #[test]
    fn native_ide_provider_runs_toy_isa_natively_with_exact_core_eval_parity() {
        let (_proj, core_eval, native) = load_ide_fixture("toy_isa");
        assert_eq!(native.capabilities(), core_eval.capabilities());
        assert!(!native.uses_span_of(), "grammarless toy_isa must run natively");
        assert!(!native.ran_natively(), "session compiles lazily");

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
            let expected = core_eval
                .analyze(&docs, focus, &cancel)
                .expect("core_eval analyze toy_isa");
            let actual = native
                .analyze(&docs, focus, &cancel)
                .expect("native analyze toy_isa");
            assert_eq!(actual, expected, "parity mismatch for focus={focus:?}");
        }
        assert!(
            native.ran_natively(),
            "toy_isa must execute on the compiled native runner, not silently fall back"
        );

        assert_eq!(
            native
                .hover(&docs, "file:///ok.isa", 1, 1, &cancel)
                .expect("native hover"),
            core_eval
                .hover(&docs, "file:///ok.isa", 1, 1, &cancel)
                .expect("core_eval hover")
        );

        let q_args = [json!([["file:///bad.isa", "NOP"], ["file:///ok.isa", "ISA:FF"]])];
        assert_eq!(
            native
                .eval_query("isa_diag", &q_args, &cancel)
                .expect("native eval_query isa_diag"),
            core_eval
                .eval_query("isa_diag", &q_args, &cancel)
                .expect("core_eval eval_query isa_diag")
        );
    }

    #[test]
    fn native_ide_provider_falls_back_gracefully_on_toy_ir_and_toy_lang_with_exact_parity() {
        let cancel = CancelToken::new();

        let (_ir_proj, ir_eval, ir_native) = load_ide_fixture("toy_ir");
        assert!(ir_native.uses_span_of(), "toy_ir uses CST span_of");
        assert_eq!(ir_native.capabilities(), ir_eval.capabilities());
        let ir_uri = "file:///entry.tir";
        let ir_src = "block entry {\n  %a = const 1;\n  %b = add %a, %missing;\n  ret %b;\n}\n";
        let ir_docs = BTreeMap::from([(ir_uri.to_owned(), ir_src.to_owned())]);
        assert_eq!(
            ir_native
                .analyze(&ir_docs, Some(ir_uri), &cancel)
                .expect("native fallback toy_ir analyze"),
            ir_eval
                .analyze(&ir_docs, Some(ir_uri), &cancel)
                .expect("core_eval toy_ir analyze")
        );
        assert_eq!(
            ir_native
                .hover(&ir_docs, ir_uri, 2, 3, &cancel)
                .expect("native fallback toy_ir hover"),
            ir_eval
                .hover(&ir_docs, ir_uri, 2, 3, &cancel)
                .expect("core_eval toy_ir hover")
        );
        assert!(
            !ir_native.ran_natively(),
            "toy_ir must bypass native compilation when CST span_of is used"
        );

        let (_lang_proj, lang_eval, lang_native) = load_ide_fixture("toy_lang");
        assert!(lang_native.uses_span_of(), "toy_lang uses CST span_of");
        assert_eq!(lang_native.capabilities(), lang_eval.capabilities());
        let lang_uri = "file:///sample.toy";
        let lang_src = "let x = 1;\nlet x = 2;\neval x + y;\n";
        let lang_docs = BTreeMap::from([(lang_uri.to_owned(), lang_src.to_owned())]);
        assert_eq!(
            lang_native
                .analyze(&lang_docs, Some(lang_uri), &cancel)
                .expect("native fallback toy_lang analyze"),
            lang_eval
                .analyze(&lang_docs, Some(lang_uri), &cancel)
                .expect("core_eval toy_lang analyze")
        );
        assert_eq!(
            lang_native
                .hover(&lang_docs, lang_uri, 1, 5, &cancel)
                .expect("native fallback toy_lang hover"),
            lang_eval
                .hover(&lang_docs, lang_uri, 1, 5, &cancel)
                .expect("core_eval toy_lang hover")
        );
        assert_eq!(
            lang_native
                .eval_query("check", &[json!(lang_src)], &cancel)
                .expect("native fallback toy_lang eval_query"),
            lang_eval
                .eval_query("check", &[json!(lang_src)], &cancel)
                .expect("core_eval toy_lang eval_query")
        );
        assert!(
            !lang_native.ran_natively(),
            "toy_lang must bypass native compilation when CST span_of is used"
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
    fn native_ide_provider_runs_pure_diag_symbols_refs_hover_and_honors_cancel_token() {
        let core = Arc::new(elaborate_spec(PURE_IDE_SPEC).expect("elaborate pure IDE spec"));
        let ide = IdeManifestSpec {
            extensions: vec!["pure".to_owned()],
            diag: Some("pure_diag".to_owned()),
            symbols: Some("pure_symbols".to_owned()),
            refs: Some("pure_refs".to_owned()),
            hover: Some("pure_hover".to_owned()),
            ..IdeManifestSpec::default()
        };
        let core_eval =
            CoreEvalIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "pure".to_owned());
        let native = NativeIdeProvider::new(core, Some(ide), "pure".to_owned());

        let docs = BTreeMap::from([
            ("file:///a.pure".to_owned(), "abcd\nef".to_owned()),
            ("file:///empty.pure".to_owned(), String::new()),
        ]);

        let cancelled = CancelToken::new();
        cancelled.cancel();
        assert_eq!(
            native.analyze(&docs, None, &cancelled),
            Err(IdeProviderError::Cancelled)
        );
        assert_eq!(
            native.hover(&docs, "file:///a.pure", 1, 1, &cancelled),
            Err(IdeProviderError::Cancelled)
        );
        assert_eq!(
            native.eval_query("pure_refs", &[json!("abcd")], &cancelled),
            Err(IdeProviderError::Cancelled)
        );

        let cancel = CancelToken::new();
        assert_eq!(
            native
                .analyze(&docs, Some("file:///a.pure"), &cancel)
                .expect("native pure analyze"),
            core_eval
                .analyze(&docs, Some("file:///a.pure"), &cancel)
                .expect("core_eval pure analyze")
        );
        assert_eq!(
            native
                .hover(&docs, "file:///a.pure", 2, 2, &cancel)
                .expect("native pure hover"),
            core_eval
                .hover(&docs, "file:///a.pure", 2, 2, &cancel)
                .expect("core_eval pure hover")
        );
        assert!(native.ran_natively());

        // Out-of-bounds hover coordinates must return Ok(None) instead of clamping to offset 0.
        assert_eq!(
            native
                .hover(&docs, "file:///a.pure", 99, 1, &cancel)
                .expect("OOB line hover"),
            None
        );
        assert_eq!(
            native
                .hover(&docs, "file:///a.pure", 0, 0, &cancel)
                .expect("zero line/col hover"),
            None
        );
    }

    #[test]
    fn kayo_json_matches_core_eval_for_floats_canonical_set_map_order_and_builtin_span() {
        let src = r"
pub struct FloatAndCollections {
    whole_f64: F64,
    whole_f32: F32,
    opt_set: Set<Option<U64>>,
    opt_map: Map<Option<U64>, Str>,
}

pub fn make_parity_payload() -> FloatAndCollections {
    let s1 = Set::insert(Set::empty(), Option::None);
    let s2 = Set::insert(s1, Option::Some(1));
    let m1 = Map::insert(Map::empty(), Option::None, 'n');
    let m2 = Map::insert(m1, Option::Some(1), 's');
    new FloatAndCollections {
        whole_f64: 1.0f64,
        whole_f32: 2.0f32,
        opt_set: s2,
        opt_map: m2,
    }
}

pub fn span_len(sp: Span) -> U64 {
    sp.end - sp.start
}
"
        .replace('\'', "\"");
        let core = Arc::new(elaborate_spec(&src).expect("elaborate parity spec"));
        let core_eval = CoreEvalIdeProvider::new(Arc::clone(&core), None, "parity".to_owned());
        let native = NativeIdeProvider::new(core, None, "parity".to_owned());
        let cancel = CancelToken::new();

        let expected = core_eval
            .eval_query("make_parity_payload", &[], &cancel)
            .expect("core_eval payload");
        let actual = native
            .eval_query("make_parity_payload", &[], &cancel)
            .expect("native payload");
        assert!(native.ran_natively());
        assert_eq!(
            actual, expected,
            "KayoJson float formatting and KayoCanon BTreeSet/BTreeMap ordering must match CoreEval"
        );
        assert!(actual["whole_f64"].is_f64(), "1.0f64 must serialize as JSON float");
        assert!(actual["whole_f32"].is_f64(), "2.0f32 must serialize as JSON float");

        // Built-in `Span` argument must be accepted natively without falling back.
        let span_arg = json!({"start": 10, "end": 27, "line": 2, "col": 3});
        let expected_len = core_eval
            .eval_query("span_len", std::slice::from_ref(&span_arg), &cancel)
            .expect("core_eval span_len");
        let actual_len = native
            .eval_query("span_len", &[span_arg], &cancel)
            .expect("native span_len");
        assert_eq!(actual_len, expected_len);
        assert_eq!(actual_len, json!(17));
    }

    #[test]
    fn native_ide_provider_surfaces_compile_failure_instead_of_falling_back() {
        let src = r#"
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
        let mut core = elaborate_spec(src).expect("elaborate grammar spec");
        // Strip compiled token DFAs to force NativeJsonSession::compile to fail on Tier-A check.
        core = core
            .try_reseal(|draft| {
                for g in &mut draft.grammars {
                    g.token_dfas.clear();
                }
            })
            .expect("reseal without token DFAs");
        let ide = IdeManifestSpec {
            diag: Some("direct_diag".to_owned()),
            ..IdeManifestSpec::default()
        };
        let native = NativeIdeProvider::new(Arc::new(core), Some(ide), "fail_test".to_owned());
        assert!(!native.uses_span_of());
        let docs = BTreeMap::from([("file:///a.txt".to_owned(), "a".to_owned())]);
        let err = native
            .analyze(&docs, Some("file:///a.txt"), &CancelToken::new())
            .expect_err("native compile failure must surface as SpecError, not silently fall back");
        assert!(
            matches!(err, IdeProviderError::SpecError(ref msg) if msg.contains("native sandbox unavailable")),
            "unexpected error: {err:?}"
        );
    }

    #[test]
    fn native_ide_provider_rejects_malformed_non_array_hook_outputs() {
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
        let core = Arc::new(elaborate_spec(src).expect("elaborate malformed hook spec"));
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
            let native =
                NativeIdeProvider::new(Arc::clone(&core), Some(ide), format!("bad_{role}"));
            let err = native
                .analyze(&docs, Some("file:///a.txt"), &cancel)
                .expect_err("malformed non-array hook output must fail with SpecError");
            assert!(native.ran_natively());
            assert!(
                matches!(err, IdeProviderError::SpecError(ref msg) if msg.contains(role)),
                "expected SpecError mentioning `{role}`, got {err:?}"
            );
        }
    }

    #[test]
    fn native_ide_provider_mixed_backend_per_hook_routing_on_toy_lang_tools() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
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
        let core_eval =
            CoreEvalIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "toy-lang-tools".to_owned());
        let native = NativeIdeProvider::new(core, Some(ide), "toy-lang-tools".to_owned());

        assert_eq!(
            native.hook_span_of(),
            IdeHookSpanOf {
                diag: true,
                symbols: false,
                refs: false,
                hover: false,
            }
        );
        assert!(
            !native.uses_span_of(),
            "mixed provider must not bypass native execution when symbols/refs/hover are pure"
        );
        assert!(!native.ran_natively());

        let uri = "file:///sample.toy";
        let src = "let x = 1;\nlet x = 2;\neval x + y;\n";
        let docs = BTreeMap::from([(uri.to_owned(), src.to_owned())]);
        let cancel = CancelToken::new();

        let expected = core_eval
            .analyze(&docs, Some(uri), &cancel)
            .expect("core_eval analyze");
        let actual = native
            .analyze(&docs, Some(uri), &cancel)
            .expect("native mixed analyze");
        assert_eq!(actual, expected, "mixed Native + CoreEval analyze must match CoreEval");
        assert_eq!(actual.diagnostics.len(), 2);
        assert_eq!(actual.symbols.len(), 2);
        assert_eq!(actual.refs.len(), 1);
        assert_eq!(
            native.native_execution_count(),
            2,
            "exactly symbols + refs must execute natively while diag routes to CoreEval"
        );

        let expected_hover_let = core_eval
            .hover(&docs, uri, 1, 5, &cancel)
            .expect("core_eval hover let");
        let actual_hover_let = native
            .hover(&docs, uri, 1, 5, &cancel)
            .expect("native hover let");
        assert_eq!(actual_hover_let, expected_hover_let);
        assert_eq!(native.native_execution_count(), 3);

        let expected_hover_eval = core_eval
            .hover(&docs, uri, 3, 2, &cancel)
            .expect("core_eval hover eval");
        let actual_hover_eval = native
            .hover(&docs, uri, 3, 2, &cancel)
            .expect("native hover eval");
        assert_eq!(actual_hover_eval, expected_hover_eval);
        assert_eq!(native.native_execution_count(), 4);

        let files_arg = json!([[uri, src]]);
        let sym_q = native
            .eval_query(&rule_fn("symbols"), std::slice::from_ref(&files_arg), &cancel)
            .expect("native eval_query symbols");
        assert_eq!(
            sym_q,
            core_eval
                .eval_query(&rule_fn("symbols"), std::slice::from_ref(&files_arg), &cancel)
                .expect("core_eval eval_query symbols")
        );
        assert_eq!(native.native_execution_count(), 5);

        let diag_q = native
            .eval_query(&rule_fn("diag"), std::slice::from_ref(&files_arg), &cancel)
            .expect("fallback eval_query diag");
        assert_eq!(
            diag_q,
            core_eval
                .eval_query(&rule_fn("diag"), &[files_arg], &cancel)
                .expect("core_eval eval_query diag")
        );
        assert_eq!(
            native.native_execution_count(),
            5,
            "span_of diag eval_query must route to CoreEval without invoking native"
        );
    }

    #[test]
    fn native_provider_resolves_machine_rule_hook_and_errors_on_unresolved_hook() {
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
        let core_eval =
            CoreEvalIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "lint".to_owned());
        let native = NativeIdeProvider::new(Arc::clone(&core), Some(ide), "lint".to_owned());
        let docs = BTreeMap::from([("file:///a.kayo".to_owned(), "x".to_owned())]);
        let cancel = CancelToken::new();

        let expected = core_eval.analyze(&docs, None, &cancel).expect("core analyze");
        let actual = native.analyze(&docs, None, &cancel).expect("native analyze");
        assert_eq!(expected.diagnostics.len(), 1);
        assert_eq!(actual.diagnostics, expected.diagnostics);
        assert!(!native.ran_natively());

        let bad_ide = IdeManifestSpec {
            diag: Some("Missing::nope".to_owned()),
            ..IdeManifestSpec::default()
        };
        let bad_native =
            NativeIdeProvider::new(Arc::clone(&core), Some(bad_ide), "bad".to_owned());
        let err = bad_native
            .analyze(&docs, None, &cancel)
            .expect_err("unresolved configured hook must error, not return empty Ok");
        assert!(
            matches!(err, IdeProviderError::SpecError(ref msg) if msg.contains("Missing::nope")),
            "expected SpecError mentioning Missing::nope, got {err:?}"
        );
    }
}
