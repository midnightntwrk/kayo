#![forbid(unsafe_code)]
//! Unified `kayo:tool-provider@0.1` multi-backend (`CoreEval` / Native / Wasm) dispatch and
//! descriptor discovery for `[tools]` effect handler machines.

use std::collections::VecDeque;
use std::fmt;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock};

use kayo_budget::NormativeLimits;
use kayo_lang_core::lang::core_ir::CoreProgram;
use kayo_lang_core::lang::span::{LangError, Span};
use kayo_lang_core::lang::tool_contract::{EffectContractId, ToolHandlerInfo, ToolRuleInfo};
use kayo_lang_eval::lang::ide_provider::{fn_or_rule_uses_span_of, program_contains_span_of};
use kayo_lang_eval::lang::tool_registry::{
    DiscoveredToolHandler, call_stateful_tool_rule_core, call_tool_rule_json,
    discover_project_tools, json_args_to_vals, json_tapes_to_vals, val_to_json,
};
use serde::{Deserialize, Serialize};
use serde_json::{Map as JsonMap, Value as JsonValue};

use super::native_runner::{NativeJsonOutcome, NativeJsonSession, supports_native_json_fn};

#[cfg(feature = "wasm-hooks")]
use kayo_lang_core::lang::ide_contract::{CancelToken, IdeProviderError, IdeSemanticProvider};

/// Execution sandbox backend policy for invoking a `[tools]` handler rule.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ToolSandbox {
    /// Prefer compiled Native execution for eligible stateless rules; fall back to `CoreEval`
    /// for stateful handlers or rules requiring host CST `span_of`.
    #[default]
    Auto,
    /// Direct `CoreEval` execution (supports both stateless and stateful handlers).
    Core,
    /// Strict compiled Native execution (refuses stateful handlers or `span_of` rules).
    Native,
    /// Strict Wasmtime WebAssembly Component execution (refuses stateful handlers or `span_of`
    /// rules, never silently downgrading to `CoreEval`).
    Wasm,
}

impl ToolSandbox {
    /// Canonical lowercase backend selector string.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Core => "core",
            Self::Native => "native",
            Self::Wasm => "wasm",
        }
    }
}

impl fmt::Display for ToolSandbox {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Result of executing one tool handler rule, tagging the exact backend that ran.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolCallOutcome {
    /// Exact backend that executed the call: `"core"`, `"native"`, or `"wasm"`.
    pub backend: String,
    /// JSON-encoded return value of the rule.
    pub result: JsonValue,
    /// JSON object of updated tape values for stateful handlers (`None` for stateless handlers).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub next_tapes: Option<JsonValue>,
}

/// Per-rule backend execution support flags reported by [`describe_tool_handlers`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolBackendSupport {
    /// `CoreEval` support (always `true`).
    pub core: bool,
    /// Compiled Native runner support (`true` iff stateless, synthesized fn present, no
    /// transitive `span_of`, and supported by `native_runner`).
    pub native: bool,
    /// Sandboxed Wasmtime Component support (`true` iff Native-eligible and Wasm runtime support
    /// is compiled in and compatible with the Wasm component path).
    pub wasm: bool,
}

/// Callable rule descriptor enriched with per-backend support flags.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolRuleDescriptorJson {
    /// Rule name.
    pub name: String,
    /// Synthesized `__tool__<Handler>__<rule>` function name when the handler is stateless and
    /// the function exists in `core.fns`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub synthetic_fn: Option<String>,
    /// Ordered `(param_name, formatted_type)` parameter descriptors.
    pub params: Vec<(String, String)>,
    /// Formatted return type (`"Unit"` when omitted).
    pub ret_ty: String,
    /// Per-backend execution eligibility flags.
    pub backends: ToolBackendSupport,
}

/// Discovered `[tools]` handler descriptor enriched with per-rule [`ToolBackendSupport`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolHandlerDescriptorJson {
    /// Tool entry key declared under `[tools]` in `kayo.toml`.
    pub tool: String,
    /// Canonical machine name in `core.machines`.
    pub handler: String,
    /// Whether the machine has no tapes, typestates, hooks, or emitted events.
    pub stateless: bool,
    /// Effects (`IfaceKind::Effect`) implemented by this handler, in declaration order.
    pub effects: Vec<EffectContractId>,
    /// Callable rules exposed by this handler with backend eligibility metadata.
    pub rules: Vec<ToolRuleDescriptorJson>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NativeEligibility<'a> {
    Eligible(&'a str),
    StatefulHandler,
    MissingSyntheticFn,
    UsesSpanOf,
    UnsupportedNativeRunner,
}

/// Returns `true` iff function, query, or `Machine::rule` `fn_name` in `core` transitively calls
/// `span_of` (including through `machine` rules).
#[must_use]
pub fn fn_uses_span_of(core: &CoreProgram, fn_name: &str) -> bool {
    fn_or_rule_uses_span_of(core, fn_name)
}

fn check_native_eligibility<'a>(
    core: &CoreProgram,
    handler: &ToolHandlerInfo,
    rule: &'a ToolRuleInfo,
) -> NativeEligibility<'a> {
    if !handler.stateless {
        return NativeEligibility::StatefulHandler;
    }
    let Some(fn_name) = rule.synthetic_fn.as_deref() else {
        return NativeEligibility::MissingSyntheticFn;
    };
    if fn_uses_span_of(core, fn_name)
        || fn_or_rule_uses_span_of(core, &format!("{}::{}", handler.handler, rule.name))
    {
        return NativeEligibility::UsesSpanOf;
    }
    if !supports_native_json_fn(core, fn_name) {
        return NativeEligibility::UnsupportedNativeRunner;
    }
    NativeEligibility::Eligible(fn_name)
}

/// Computes [`ToolBackendSupport`] for one rule of `handler` in `core`.
#[must_use]
pub fn rule_backend_support(
    core: &CoreProgram,
    handler: &ToolHandlerInfo,
    rule: &ToolRuleInfo,
) -> ToolBackendSupport {
    let native = matches!(
        check_native_eligibility(core, handler, rule),
        NativeEligibility::Eligible(_)
    );
    let wasm = native && cfg!(feature = "wasm-hooks");
    ToolBackendSupport {
        core: true,
        native,
        wasm,
    }
}

/// Builds a [`ToolHandlerDescriptorJson`] for an already-discovered handler.
#[must_use]
pub fn describe_discovered_handler(discovered: &DiscoveredToolHandler) -> ToolHandlerDescriptorJson {
    let rules = discovered
        .info
        .rules
        .iter()
        .map(|rule| ToolRuleDescriptorJson {
            name: rule.name.clone(),
            synthetic_fn: rule.synthetic_fn.clone(),
            params: rule.params.clone(),
            ret_ty: rule.ret_ty.clone(),
            backends: rule_backend_support(&discovered.core, &discovered.info, rule),
        })
        .collect();
    ToolHandlerDescriptorJson {
        tool: discovered.info.tool.clone(),
        handler: discovered.info.handler.clone(),
        stateless: discovered.info.stateless,
        effects: discovered.info.effects.clone(),
        rules,
    }
}

/// Discovers all `pub` effect-implementing tool handlers across `[tools]` entries of the project
/// at `path` (or only `only_tool` when given), enriched with per-rule [`ToolBackendSupport`].
///
/// Strictly loads `[tools]` entries and never scans World-1 `[package] entry`.
///
/// # Errors
///
/// Returns [`LangError`] if manifest or tool discovery/elaboration fails.
pub fn describe_tool_handlers(
    path: &Path,
    only_tool: Option<&str>,
) -> Result<Vec<ToolHandlerDescriptorJson>, LangError> {
    let discovered = discover_project_tools(path, only_tool)?;
    Ok(discovered.iter().map(describe_discovered_handler).collect())
}

fn extract_positional_args<'a>(
    handler: &ToolHandlerInfo,
    rule: &ToolRuleInfo,
    args_json: &'a JsonValue,
) -> Result<&'a [JsonValue], LangError> {
    match args_json {
        JsonValue::Array(items) => Ok(items.as_slice()),
        JsonValue::Null if rule.params.is_empty() => Ok(&[]),
        other if rule.params.len() == 1 => Ok(std::slice::from_ref(other)),
        _ => Err(LangError::refusal(
            "invalid-tool-args",
            Span::default(),
            format!(
                "tool rule `{}::{}` expects a JSON array of {} positional argument(s)",
                handler.handler,
                rule.name,
                rule.params.len()
            ),
        )),
    }
}

fn parse_tapes_object<'a>(
    handler: &ToolHandlerInfo,
    tapes_json: Option<&'a JsonValue>,
) -> Result<Option<&'a JsonMap<String, JsonValue>>, LangError> {
    let Some(raw) = tapes_json else {
        return Ok(None);
    };
    let Some(obj) = raw.as_object() else {
        return Err(LangError::refusal(
            "invalid-tool-tapes",
            Span::default(),
            format!(
                "tapes for tool handler `{}` must be a JSON object",
                handler.handler
            ),
        ));
    };
    Ok(Some(obj))
}

fn refuse_stateless_tapes(
    handler: &ToolHandlerInfo,
    tapes_obj: Option<&JsonMap<String, JsonValue>>,
) -> Result<(), LangError> {
    if let Some(obj) = tapes_obj
        && let Some(first_key) = obj.keys().next()
    {
        return Err(LangError::refusal(
            "unknown-tool-tape",
            Span::default(),
            format!(
                "stateless tool handler `{}` has no tape `{first_key}`",
                handler.handler
            ),
        ));
    }
    Ok(())
}

fn sandbox_refusal_error(
    sandbox_label: &str,
    handler: &ToolHandlerInfo,
    rule_name: &str,
    reason: NativeEligibility<'_>,
) -> LangError {
    let detail = match reason {
        NativeEligibility::StatefulHandler => format!(
            "{sandbox_label} sandbox refused for stateful handler `{}::{rule_name}`: \
             {sandbox_label} execution only supports stateless handlers; use `--sandbox core` or `--sandbox auto`",
            handler.handler
        ),
        NativeEligibility::MissingSyntheticFn => format!(
            "{sandbox_label} sandbox refused for `{}::{rule_name}`: \
             no synthesized stateless entry function is available",
            handler.handler
        ),
        NativeEligibility::UsesSpanOf => format!(
            "{sandbox_label} sandbox refused for `{}::{rule_name}`: \
             rule transitively calls `span_of`, which requires CoreEval CST spans",
            handler.handler
        ),
        NativeEligibility::UnsupportedNativeRunner => format!(
            "{sandbox_label} sandbox refused for `{}::{rule_name}`: \
             parameter types or grammar are not supported by the {sandbox_label} compiler path",
            handler.handler
        ),
        NativeEligibility::Eligible(_) => unreachable!("called only for ineligible rules"),
    };
    LangError::refusal("tool-sandbox-refused", Span::default(), detail)
}

fn target_core_for_fn(core: &Arc<CoreProgram>, fn_name: &str) -> Result<Arc<CoreProgram>, LangError> {
    let has_cst = !core.grammars.is_empty() || core.structs.iter().any(|s| s.name == "Cst");
    if has_cst && program_contains_span_of(core) {
        let sliced = kayo_lang_eval::lang::ide_provider::slice_pure_for_native(core).map_err(
            |detail| LangError::Backend {
                backend: "native",
                detail: format!("slice pure native target for `{fn_name}` failed: {detail}"),
            },
        )?;
        return Ok(Arc::new(sliced.into_owned()));
    }
    Ok(Arc::clone(core))
}

fn call_tool_rule_core_impl(
    discovered: &DiscoveredToolHandler,
    rule: &ToolRuleInfo,
    args_slice: &[JsonValue],
    tapes_obj: Option<&JsonMap<String, JsonValue>>,
    limits: NormativeLimits,
) -> Result<ToolCallOutcome, LangError> {
    if discovered.info.stateless && rule.synthetic_fn.is_some() {
        refuse_stateless_tapes(&discovered.info, tapes_obj)?;
        let result = call_tool_rule_json(
            &discovered.core,
            &discovered.info,
            &rule.name,
            args_slice,
            limits,
        )?;
        return Ok(ToolCallOutcome {
            backend: "core".to_owned(),
            result,
            next_tapes: None,
        });
    }

    let vals = json_args_to_vals(&discovered.core, &discovered.info, &rule.name, args_slice)?;
    let init_tapes = match tapes_obj {
        Some(obj) => Some(json_tapes_to_vals(&discovered.core, &discovered.info, obj)?),
        None => None,
    };
    let stateful = call_stateful_tool_rule_core(
        &discovered.core,
        &discovered.info,
        &rule.name,
        &vals,
        init_tapes,
        None,
        limits,
    )?;
    let next_tapes = JsonValue::Object(
        stateful
            .next_tapes
            .iter()
            .map(|(k, v)| (k.clone(), val_to_json(v)))
            .collect(),
    );
    Ok(ToolCallOutcome {
        backend: "core".to_owned(),
        result: val_to_json(&stateful.returned),
        next_tapes: Some(next_tapes),
    })
}

const MAX_NATIVE_SESSION_CACHE_ENTRIES: usize = 32;

type NativeSessionCacheKey = (String, String);

struct BoundedLruCache<K, V> {
    capacity: usize,
    entries: Mutex<VecDeque<(K, V)>>,
}

impl<K: PartialEq, V: Clone> BoundedLruCache<K, V> {
    fn new(capacity: usize) -> Self {
        Self {
            capacity: capacity.max(1),
            entries: Mutex::new(VecDeque::new()),
        }
    }

    fn get(&self, key: &K) -> Option<V> {
        let mut guard = self.entries.lock().ok()?;
        let pos = guard.iter().position(|(k, _)| k == key)?;
        let entry = guard.remove(pos)?;
        let value = entry.1.clone();
        guard.push_back(entry);
        drop(guard);
        Some(value)
    }

    fn insert(&self, key: K, value: V) -> V {
        let Ok(mut guard) = self.entries.lock() else {
            return value;
        };
        if let Some(pos) = guard.iter().position(|(k, _)| *k == key)
            && let Some(entry) = guard.remove(pos)
        {
            let existing = entry.1.clone();
            guard.push_back(entry);
            return existing;
        }
        while guard.len() >= self.capacity {
            guard.pop_front();
        }
        guard.push_back((key, value.clone()));
        value
    }

    fn get_or_try_insert_with<E>(
        &self,
        key: K,
        build: impl FnOnce() -> Result<V, E>,
    ) -> Result<V, E> {
        if let Some(hit) = self.get(&key) {
            return Ok(hit);
        }
        let value = build()?;
        Ok(self.insert(key, value))
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.entries.lock().map_or(0, |guard| guard.len())
    }
}

static NATIVE_SESSION_CACHE: OnceLock<
    BoundedLruCache<NativeSessionCacheKey, Arc<NativeJsonSession>>,
> = OnceLock::new();

fn native_session_cache() -> &'static BoundedLruCache<NativeSessionCacheKey, Arc<NativeJsonSession>> {
    NATIVE_SESSION_CACHE.get_or_init(|| BoundedLruCache::new(MAX_NATIVE_SESSION_CACHE_ENTRIES))
}

fn native_session_cache_key(core: &CoreProgram, fn_name: &str) -> NativeSessionCacheKey {
    (core.semantic_digest.clone(), fn_name.to_owned())
}

fn get_or_compile_native_session_in(
    cache: &BoundedLruCache<NativeSessionCacheKey, Arc<NativeJsonSession>>,
    core: &Arc<CoreProgram>,
    fn_name: &str,
) -> Result<Arc<NativeJsonSession>, LangError> {
    let key = native_session_cache_key(core, fn_name);
    cache.get_or_try_insert_with(key, || {
        let target_core = target_core_for_fn(core, fn_name)?;
        let session = NativeJsonSession::compile(&target_core).map_err(|detail| {
            LangError::Backend {
                backend: "native",
                detail,
            }
        })?;
        Ok(Arc::new(session))
    })
}

fn call_tool_rule_native_impl(
    discovered: &DiscoveredToolHandler,
    rule: &ToolRuleInfo,
    fn_name: &str,
    args_slice: &[JsonValue],
    tapes_obj: Option<&JsonMap<String, JsonValue>>,
    limits: NormativeLimits,
) -> Result<ToolCallOutcome, LangError> {
    refuse_stateless_tapes(&discovered.info, tapes_obj)?;
    let vals = json_args_to_vals(&discovered.core, &discovered.info, &rule.name, args_slice)?;
    let session = get_or_compile_native_session_in(
        native_session_cache(),
        &discovered.core,
        fn_name,
    )?;
    if !session.supports_fn(fn_name) {
        return Err(LangError::refusal(
            "tool-sandbox-refused",
            Span::default(),
            format!(
                "native sandbox does not expose entry `{fn_name}` for `{}::{}`",
                discovered.info.handler, rule.name
            ),
        ));
    }
    let outcome = session
        .invoke_fn_json(fn_name, &vals, limits)
        .map_err(|detail| LangError::Backend {
            backend: "native",
            detail,
        })?;
    match outcome {
        NativeJsonOutcome::Finished { value } => Ok(ToolCallOutcome {
            backend: "native".to_owned(),
            result: value,
            next_tapes: None,
        }),
        NativeJsonOutcome::Refused { code, .. } => Err(LangError::refusal(
            "tool-eval-refused",
            Span::default(),
            format!(
                "tool rule `{}::{}` refused in native sandbox: {code}",
                discovered.info.handler, rule.name
            ),
        )),
        NativeJsonOutcome::Incomplete { reason } => Err(LangError::refusal(
            "tool-eval-incomplete",
            Span::default(),
            format!(
                "tool rule `{}::{}` did not complete in native sandbox: {reason}",
                discovered.info.handler, rule.name
            ),
        )),
        NativeJsonOutcome::Error { message } => Err(LangError::Backend {
            backend: "native",
            detail: message,
        }),
    }
}

/// Optional Wasmtime resource caps applied when executing a tool rule in [`ToolSandbox::Wasm`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct WasmToolLimits {
    /// Per-call Wasmtime fuel ceiling (`None` derives from [`NormativeLimits`]).
    pub fuel: Option<u64>,
    /// Per-call linear-memory cap in bytes (`None` uses the IDE Wasm default).
    pub max_memory_bytes: Option<usize>,
}

#[cfg(feature = "wasm-hooks")]
pub(crate) fn effective_wasm_limits(
    limits: NormativeLimits,
    wasm_limits: Option<WasmToolLimits>,
) -> (u64, usize) {
    let default_fuel = if limits.call_fuel == NormativeLimits::DEFAULT_CALL_FUEL {
        super::ide_wasm::DEFAULT_IDE_WASM_FUEL_PER_CALL
    } else {
        limits.call_fuel.saturating_mul(10_000).max(1)
    };
    let fuel = wasm_limits.and_then(|w| w.fuel).unwrap_or(default_fuel);
    let max_memory_bytes = wasm_limits
        .and_then(|w| w.max_memory_bytes)
        .unwrap_or(super::ide_wasm::DEFAULT_IDE_WASM_MAX_MEMORY_BYTES);
    (fuel, max_memory_bytes)
}

#[cfg(feature = "wasm-hooks")]
fn call_tool_rule_wasm_impl(
    discovered: &DiscoveredToolHandler,
    rule: &ToolRuleInfo,
    fn_name: &str,
    args_slice: &[JsonValue],
    tapes_obj: Option<&JsonMap<String, JsonValue>>,
    limits: NormativeLimits,
    wasm_limits: Option<WasmToolLimits>,
) -> Result<ToolCallOutcome, LangError> {
    refuse_stateless_tapes(&discovered.info, tapes_obj)?;
    let _validated = json_args_to_vals(&discovered.core, &discovered.info, &rule.name, args_slice)?;
    let target_core = target_core_for_fn(&discovered.core, fn_name)?;
    let (fuel, max_memory_bytes) = effective_wasm_limits(limits, wasm_limits);
    let provider = super::ide_wasm::WasmComponentIdeProvider::new(
        target_core,
        None,
        discovered.info.handler.clone(),
    )
    .with_strict_sandbox(true)
    .with_limits(fuel, max_memory_bytes);
    let cancel = CancelToken::new();
    let result = provider
        .eval_query(fn_name, args_slice, &cancel)
        .map_err(|err| match err {
            IdeProviderError::BudgetExceeded(reason) => LangError::refusal(
                "tool-eval-incomplete",
                Span::default(),
                format!(
                    "tool rule `{}::{}` did not complete in wasm sandbox: {reason}",
                    discovered.info.handler, rule.name
                ),
            ),
            IdeProviderError::SpecError(msg) => LangError::refusal(
                "tool-eval-refused",
                Span::default(),
                format!(
                    "tool rule `{}::{}` refused in wasm sandbox: {msg}",
                    discovered.info.handler, rule.name
                ),
            ),
            IdeProviderError::Unsupported(msg) => LangError::refusal(
                "tool-sandbox-refused",
                Span::default(),
                msg,
            ),
            IdeProviderError::Cancelled => LangError::refusal(
                "tool-eval-cancelled",
                Span::default(),
                format!(
                    "tool rule `{}::{}` cancelled in wasm sandbox",
                    discovered.info.handler, rule.name
                ),
            ),
            IdeProviderError::SoundnessFault(reason) => LangError::refusal(
                "tool-eval-soundness-fault",
                Span::default(),
                format!(
                    "tool rule `{}::{}` soundness fault in wasm sandbox: {reason}",
                    discovered.info.handler, rule.name
                ),
            ),
        })?;
    if !provider.ran_in_wasm() {
        return Err(LangError::Backend {
            backend: "wasm",
            detail: format!(
                "wasm sandbox invariant violated: `{}::{}` did not execute inside Wasmtime",
                discovered.info.handler, rule.name
            ),
        });
    }
    Ok(ToolCallOutcome {
        backend: "wasm".to_owned(),
        result,
        next_tapes: None,
    })
}

#[cfg(not(feature = "wasm-hooks"))]
fn call_tool_rule_wasm_impl(
    discovered: &DiscoveredToolHandler,
    rule: &ToolRuleInfo,
    _fn_name: &str,
    _args_slice: &[JsonValue],
    _tapes_obj: Option<&JsonMap<String, JsonValue>>,
    _limits: NormativeLimits,
    _wasm_limits: Option<WasmToolLimits>,
) -> Result<ToolCallOutcome, LangError> {
    Err(LangError::refusal(
        "tool-sandbox-refused",
        Span::default(),
        format!(
            "wasm sandbox refused for `{}::{}`: `--sandbox wasm` requires building with `--features wasm-hooks`",
            discovered.info.handler, rule.name
        ),
    ))
}

/// Invokes `rule_name` on `discovered` under the requested [`ToolSandbox`] and [`NormativeLimits`].
///
/// Delegates to [`call_tool_rule_with_wasm_limits`] with `wasm_limits = None`.
///
/// # Errors
///
/// Returns [`LangError`] on unknown rule, invalid JSON arguments/tapes, strict sandbox refusal,
/// compilation failure, or runtime refusal/budget exhaustion.
pub fn call_tool_rule(
    discovered: &DiscoveredToolHandler,
    rule_name: &str,
    args_json: &JsonValue,
    tapes_json: Option<&JsonValue>,
    sandbox: ToolSandbox,
    limits: NormativeLimits,
) -> Result<ToolCallOutcome, LangError> {
    call_tool_rule_with_wasm_limits(
        discovered,
        rule_name,
        args_json,
        tapes_json,
        sandbox,
        limits,
        None,
    )
}

/// Invokes `rule_name` on `discovered` under the requested [`ToolSandbox`], [`NormativeLimits`],
/// and optional [`WasmToolLimits`].
///
/// - [`ToolSandbox::Core`] executes via `CoreEval` (both stateless and stateful handlers).
/// - [`ToolSandbox::Native`] compiles and invokes the synthesized stateless function via
///   `native_runner`, refusing stateful handlers or `span_of`-calling rules without silent fallback.
/// - [`ToolSandbox::Wasm`] compiles and invokes the synthesized stateless function inside Wasmtime
///   via the `ide_wasm` WebAssembly Component pipeline, enforcing `wasm_limits` (or limits derived
///   from `limits`), and refusing stateful handlers or `span_of` rules without silent fallback.
/// - [`ToolSandbox::Auto`] selects `Native` when eligible and stateless, else `Core`, always
///   reporting the exact backend that executed in [`ToolCallOutcome::backend`].
///
/// # Errors
///
/// Returns [`LangError`] on unknown rule, invalid JSON arguments/tapes, strict sandbox refusal,
/// compilation failure, or runtime refusal/budget exhaustion.
pub fn call_tool_rule_with_wasm_limits(
    discovered: &DiscoveredToolHandler,
    rule_name: &str,
    args_json: &JsonValue,
    tapes_json: Option<&JsonValue>,
    sandbox: ToolSandbox,
    limits: NormativeLimits,
    wasm_limits: Option<WasmToolLimits>,
) -> Result<ToolCallOutcome, LangError> {
    let Some(rule) = discovered.info.rules.iter().find(|r| r.name == rule_name) else {
        return Err(LangError::refusal(
            "unknown-tool-rule",
            Span::default(),
            format!(
                "tool handler `{}` has no callable rule `{rule_name}`",
                discovered.info.handler
            ),
        ));
    };
    let args_slice = extract_positional_args(&discovered.info, rule, args_json)?;
    let tapes_obj = parse_tapes_object(&discovered.info, tapes_json)?;

    match sandbox {
        ToolSandbox::Core => {
            call_tool_rule_core_impl(discovered, rule, args_slice, tapes_obj, limits)
        }
        ToolSandbox::Native => {
            match check_native_eligibility(&discovered.core, &discovered.info, rule) {
                NativeEligibility::Eligible(fn_name) => call_tool_rule_native_impl(
                    discovered, rule, fn_name, args_slice, tapes_obj, limits,
                ),
                ineligible => Err(sandbox_refusal_error(
                    "native",
                    &discovered.info,
                    rule_name,
                    ineligible,
                )),
            }
        }
        ToolSandbox::Wasm => {
            match check_native_eligibility(&discovered.core, &discovered.info, rule) {
                NativeEligibility::Eligible(fn_name) => call_tool_rule_wasm_impl(
                    discovered,
                    rule,
                    fn_name,
                    args_slice,
                    tapes_obj,
                    limits,
                    wasm_limits,
                ),
                ineligible => Err(sandbox_refusal_error(
                    "wasm",
                    &discovered.info,
                    rule_name,
                    ineligible,
                )),
            }
        }
        ToolSandbox::Auto => {
            match check_native_eligibility(&discovered.core, &discovered.info, rule) {
                NativeEligibility::Eligible(fn_name) => call_tool_rule_native_impl(
                    discovered, rule, fn_name, args_slice, tapes_obj, limits,
                ),
                _ => call_tool_rule_core_impl(discovered, rule, args_slice, tapes_obj, limits),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_eval::lang::tool_registry::select_handler_for_effect;
    use serde_json::json;

    const AUDIT_TOOL_SRC: &str = r#"
pub effect Audit {
    fn audit(label: Str, count: U64) -> Str;
    fn check_span(src: Str) -> U64;
}

fn do_audit(label: Str, count: U64) -> Str {
    if count == 0 {
        Str::concat(label, ":empty")
    } else {
        Str::concat(label, ":ok")
    }
}

fn helper_span(src: Str) -> U64 {
    let sp = span_of(src);
    sp.start + sp.end
}

fn do_check_span(src: Str) -> U64 {
    helper_span(src)
}

pub machine ToyAudit : Audit {
    rule audit = do_audit;
    rule check_span = do_check_span;
}

machine PrivateAudit : Audit {
    rule audit = do_audit;
    rule check_span = do_check_span;
}
"#;

    const STATEFUL_COUNTER_SRC: &str = r"
pub effect Counter {
    fn bump(delta: U64) -> U64;
}

pub machine StatefulCounter : Counter {
    tapes { count: U64 }
    rule bump(delta: U64) -> U64 { count: c => c + delta } where { c + delta }
}
";

    const WORLD1_MAIN_SRC: &str = r"
pub effect World1Only {
    fn ping(x: U64) -> U64;
}
fn id_u64(x: U64) -> U64 { x }
pub machine World1Handler : World1Only {
    rule ping = id_u64;
}
";

    fn write_test_project() -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"tool-provider-test\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\ncounter = \"tools/counter.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), WORLD1_MAIN_SRC)
            .expect("write src/main.kayo");
        std::fs::write(dir.path().join("tools/audit.kayo"), AUDIT_TOOL_SRC)
            .expect("write tools/audit.kayo");
        std::fs::write(dir.path().join("tools/counter.kayo"), STATEFUL_COUNTER_SRC)
            .expect("write tools/counter.kayo");
        dir
    }

    #[test]
    fn describe_tool_handlers_reports_per_rule_backends_and_hides_private_and_world1() {
        let dir = write_test_project();
        let descs = describe_tool_handlers(dir.path(), None).expect("describe_tool_handlers");

        let names: Vec<&str> = descs.iter().map(|d| d.handler.as_str()).collect();
        assert_eq!(names, vec!["ToyAudit", "StatefulCounter"]);

        let audit = &descs[0];
        assert!(audit.stateless);
        let audit_rule = audit
            .rules
            .iter()
            .find(|r| r.name == "audit")
            .expect("audit rule");
        assert!(audit_rule.backends.core);
        assert!(audit_rule.backends.native);
        assert_eq!(audit_rule.backends.wasm, cfg!(feature = "wasm-hooks"));

        let span_rule = audit
            .rules
            .iter()
            .find(|r| r.name == "check_span")
            .expect("check_span rule");
        assert!(span_rule.backends.core);
        assert!(
            !span_rule.backends.native,
            "transitive span_of must disable native backend"
        );
        assert!(
            !span_rule.backends.wasm,
            "transitive span_of must disable wasm backend"
        );

        let counter = &descs[1];
        assert!(!counter.stateless);
        assert_eq!(
            counter.rules[0].backends,
            ToolBackendSupport {
                core: true,
                native: false,
                wasm: false,
            }
        );
    }

    #[test]
    fn stateless_handler_executes_identically_across_core_native_auto_and_wasm() {
        let dir = write_test_project();
        let discovered = discover_project_tools(dir.path(), Some("audit")).expect("discover");
        let handler =
            select_handler_for_effect(&discovered, "Audit", None).expect("select Audit handler");
        let args = json!(["kayo", 3]);

        let core_out = call_tool_rule(
            handler,
            "audit",
            &args,
            None,
            ToolSandbox::Core,
            NormativeLimits::DEFAULT,
        )
        .expect("core call");
        assert_eq!(core_out.backend, "core");
        assert_eq!(core_out.result, json!("kayo:ok"));
        assert_eq!(core_out.next_tapes, None);

        let native_out = call_tool_rule(
            handler,
            "audit",
            &args,
            None,
            ToolSandbox::Native,
            NormativeLimits::DEFAULT,
        )
        .expect("native call");
        assert_eq!(native_out.backend, "native");
        assert_eq!(native_out.result, core_out.result);
        assert_eq!(native_out.next_tapes, None);

        let auto_out = call_tool_rule(
            handler,
            "audit",
            &args,
            None,
            ToolSandbox::Auto,
            NormativeLimits::DEFAULT,
        )
        .expect("auto call");
        assert_eq!(auto_out.backend, "native");
        assert_eq!(auto_out.result, core_out.result);

        #[cfg(feature = "wasm-hooks")]
        {
            let wasm_out = call_tool_rule(
                handler,
                "audit",
                &args,
                None,
                ToolSandbox::Wasm,
                NormativeLimits::DEFAULT,
            )
            .expect("strict wasm call");
            assert_eq!(wasm_out.backend, "wasm");
            assert_eq!(wasm_out.result, core_out.result);
            assert_eq!(wasm_out.next_tapes, None);
        }

        #[cfg(not(feature = "wasm-hooks"))]
        {
            let err = call_tool_rule(
                handler,
                "audit",
                &args,
                None,
                ToolSandbox::Wasm,
                NormativeLimits::DEFAULT,
            )
            .expect_err("strict wasm without wasm-hooks must refuse");
            assert!(
                err.to_string().contains("wasm-hooks"),
                "expected wasm-hooks refusal, got: {err}"
            );
        }
    }

    #[test]
    fn stateful_handler_runs_in_core_and_auto_and_refuses_strict_native_and_wasm() {
        let dir = write_test_project();
        let discovered = discover_project_tools(dir.path(), Some("counter")).expect("discover");
        let handler = select_handler_for_effect(&discovered, "Counter", None)
            .expect("select Counter handler");

        let core_out = call_tool_rule(
            handler,
            "bump",
            &json!([5]),
            Some(&json!({ "count": 10 })),
            ToolSandbox::Core,
            NormativeLimits::DEFAULT,
        )
        .expect("stateful core call");
        assert_eq!(core_out.backend, "core");
        assert_eq!(core_out.result, json!(15));
        assert_eq!(core_out.next_tapes, Some(json!({ "count": 15 })));

        let auto_out = call_tool_rule(
            handler,
            "bump",
            &json!([7]),
            None,
            ToolSandbox::Auto,
            NormativeLimits::DEFAULT,
        )
        .expect("stateful auto call routes to core");
        assert_eq!(auto_out.backend, "core");
        assert_eq!(auto_out.result, json!(7));
        assert_eq!(auto_out.next_tapes, Some(json!({ "count": 7 })));

        let native_err = call_tool_rule(
            handler,
            "bump",
            &json!([5]),
            None,
            ToolSandbox::Native,
            NormativeLimits::DEFAULT,
        )
        .expect_err("strict native must refuse stateful handler");
        assert!(
            native_err.to_string().contains("stateful"),
            "expected stateful refusal error, got: {native_err}"
        );

        let wasm_err = call_tool_rule(
            handler,
            "bump",
            &json!([5]),
            None,
            ToolSandbox::Wasm,
            NormativeLimits::DEFAULT,
        )
        .expect_err("strict wasm must refuse stateful handler");
        assert!(
            wasm_err.to_string().contains("stateful"),
            "expected stateful refusal error, got: {wasm_err}"
        );
    }

    #[test]
    fn span_of_rule_runs_in_core_and_auto_and_refuses_strict_native_and_wasm() {
        let dir = write_test_project();
        let discovered = discover_project_tools(dir.path(), Some("audit")).expect("discover");
        let handler =
            select_handler_for_effect(&discovered, "Audit", None).expect("select Audit handler");

        let core_out = call_tool_rule(
            handler,
            "check_span",
            &json!(["hello"]),
            None,
            ToolSandbox::Core,
            NormativeLimits::DEFAULT,
        )
        .expect("span_of core call");
        assert_eq!(core_out.backend, "core");
        assert_eq!(core_out.result, json!(0));

        let auto_out = call_tool_rule(
            handler,
            "check_span",
            &json!(["hello"]),
            None,
            ToolSandbox::Auto,
            NormativeLimits::DEFAULT,
        )
        .expect("span_of auto call routes to core");
        assert_eq!(auto_out.backend, "core");
        assert_eq!(auto_out.result, json!(0));

        let native_err = call_tool_rule(
            handler,
            "check_span",
            &json!(["hello"]),
            None,
            ToolSandbox::Native,
            NormativeLimits::DEFAULT,
        )
        .expect_err("strict native must refuse span_of rule");
        assert!(
            native_err.to_string().contains("span_of"),
            "expected span_of refusal, got: {native_err}"
        );

        let wasm_err = call_tool_rule(
            handler,
            "check_span",
            &json!(["hello"]),
            None,
            ToolSandbox::Wasm,
            NormativeLimits::DEFAULT,
        )
        .expect_err("strict wasm must refuse span_of rule");
        assert!(
            wasm_err.to_string().contains("span_of"),
            "expected span_of refusal, got: {wasm_err}"
        );
    }

    #[test]
    fn toy_lang_tools_reports_mixed_per_rule_backend_support_and_parity() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../kayo-lang-eval/tests/fixtures/ide/toy_lang_tools");
        let discovered = discover_project_tools(&dir, None).expect("discover toy_lang_tools");
        let handler = select_handler_for_effect(&discovered, "IdeCore", None)
            .expect("select ToyLangToolsIde");
        assert_eq!(handler.info.handler, "ToyLangToolsIde");

        let support_for = |name: &str| {
            let rule = handler
                .info
                .rules
                .iter()
                .find(|r| r.name == name)
                .unwrap_or_else(|| panic!("missing rule `{name}`"));
            rule_backend_support(&handler.core, &handler.info, rule)
        };

        assert_eq!(
            support_for("diag"),
            ToolBackendSupport {
                core: true,
                native: false,
                wasm: false,
            },
            "diag still uses span_of and must stay CoreEval-only"
        );
        for pure_rule in ["symbols", "refs", "hover"] {
            assert_eq!(
                support_for(pure_rule),
                ToolBackendSupport {
                    core: true,
                    native: true,
                    wasm: cfg!(feature = "wasm-hooks"),
                },
                "`{pure_rule}` migrated to SyntaxArena must be native/wasm-eligible"
            );
        }

        let uri = "file:///sample.toy";
        let src = "let x = 1;\nlet x = 2;\neval x + y;\n";
        let files_args = json!([[[uri, src]]]);
        let hover_args = json!([[[uri, src]], uri, 4]);

        // `diag` succeeds on Core and refuses strict Native/Wasm.
        let diag_core = call_tool_rule(
            handler,
            "diag",
            &files_args,
            None,
            ToolSandbox::Core,
            NormativeLimits::DEFAULT,
        )
        .expect("diag core");
        assert_eq!(diag_core.backend, "core");
        assert_eq!(diag_core.result.as_array().map(Vec::len), Some(2));
        assert!(
            call_tool_rule(
                handler,
                "diag",
                &files_args,
                None,
                ToolSandbox::Native,
                NormativeLimits::DEFAULT,
            )
            .expect_err("strict native must refuse span_of diag")
            .to_string()
            .contains("span_of")
        );
        assert!(
            call_tool_rule(
                handler,
                "diag",
                &files_args,
                None,
                ToolSandbox::Wasm,
                NormativeLimits::DEFAULT,
            )
            .expect_err("strict wasm must refuse span_of diag")
            .to_string()
            .contains("span_of")
        );

        // `symbols`, `refs`, and `hover` run identically across Core, Native, and Wasm.
        for (rule_name, args) in [
            ("symbols", &files_args),
            ("refs", &files_args),
            ("hover", &hover_args),
        ] {
            let core_out = call_tool_rule(
                handler,
                rule_name,
                args,
                None,
                ToolSandbox::Core,
                NormativeLimits::DEFAULT,
            )
            .expect("core call");
            let native_out = call_tool_rule(
                handler,
                rule_name,
                args,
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
                    args,
                    None,
                    ToolSandbox::Wasm,
                    NormativeLimits::DEFAULT,
                )
                .expect("strict wasm call");
                assert_eq!(wasm_out.backend, "wasm");
                assert_eq!(wasm_out.result, core_out.result, "{rule_name} wasm parity");
            }
        }
    }

    #[test]
    fn machine_rule_using_span_of_is_detected_by_fn_uses_span_of() {
        let src = r#"
pub effect MixedRules {
    fn pure_rule(s: Str) -> U64;
    fn inline_span(s: Str) -> U64;
}

pub machine HelperMachine {
    tapes { acc: U64 }
    rule touch_span(s: Str) -> U64 { acc: a => a + span_of(s).start } where { span_of(s).end }
    rule touch_pure(s: Str) -> U64 { acc: a => a + Str::len(s) } where { Str::len(s) }
}

fn do_pure(s: Str) -> U64 { Str::len(s) }

pub machine InlineSpanTool : MixedRules {
    rule pure_rule = do_pure;
    rule inline_span(s: Str) -> U64 { } where {
        let sp = span_of(s);
        sp.start + sp.end
    }
}
"#;
        let core = crate::lang::elaborate_spec(src).expect("elaborate machine rule span_of spec");
        assert!(
            fn_uses_span_of(&core, "HelperMachine::touch_span"),
            "machine rule calling span_of must be detected via CallNode::MachineRule"
        );
        assert!(
            !fn_uses_span_of(&core, "HelperMachine::touch_pure"),
            "pure machine rule must not be flagged as using span_of"
        );
        assert!(
            fn_uses_span_of(&core, "InlineSpanTool::inline_span"),
            "inline stateless tool machine rule calling span_of must be detected"
        );
        assert!(
            !fn_uses_span_of(&core, "InlineSpanTool::pure_rule"),
            "pure tool rule must not be flagged as using span_of"
        );

        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"mach-span-test\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nmixed = \"tools/mixed.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), "pub fn id(x: U64) -> U64 { x }\n")
            .expect("write main.kayo");
        std::fs::write(dir.path().join("tools/mixed.kayo"), src).expect("write mixed.kayo");

        let discovered = discover_project_tools(dir.path(), Some("mixed")).expect("discover");
        let handler = select_handler_for_effect(&discovered, "MixedRules", None)
            .expect("select InlineSpanTool");
        let span_rule = handler
            .info
            .rules
            .iter()
            .find(|r| r.name == "inline_span")
            .expect("inline_span rule");
        assert_eq!(
            rule_backend_support(&handler.core, &handler.info, span_rule),
            ToolBackendSupport {
                core: true,
                native: false,
                wasm: false,
            },
            "machine rule calling span_of must never be marked native/wasm-eligible"
        );
        let pure_rule = handler
            .info
            .rules
            .iter()
            .find(|r| r.name == "pure_rule")
            .expect("pure_rule");
        assert_eq!(
            rule_backend_support(&handler.core, &handler.info, pure_rule),
            ToolBackendSupport {
                core: true,
                native: true,
                wasm: cfg!(feature = "wasm-hooks"),
            }
        );
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn wasm_tool_rule_enforces_explicit_fuel_limit() {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"wasm-limit-test\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), "pub fn id(x: U64) -> U64 { x }\n")
            .expect("write main.kayo");
        std::fs::write(dir.path().join("tools/audit.kayo"), AUDIT_TOOL_SRC)
            .expect("write audit.kayo");

        let discovered = discover_project_tools(dir.path(), Some("audit")).expect("discover");
        let handler =
            select_handler_for_effect(&discovered, "Audit", None).expect("select ToyAudit");

        let err = call_tool_rule_with_wasm_limits(
            handler,
            "audit",
            &json!(["demo", 1]),
            None,
            ToolSandbox::Wasm,
            NormativeLimits::DEFAULT,
            Some(WasmToolLimits {
                fuel: Some(1),
                max_memory_bytes: Some(1_000_000),
            }),
        )
        .expect_err("fuel=1 must exhaust Wasmtime budget");
        assert_eq!(
            err.refusal_code(),
            Some("tool-eval-incomplete"),
            "expected tool-eval-incomplete, got {err:?}"
        );
    }

    #[test]
    fn bounded_lru_cache_hits_avoid_rebuild_isolates_keys_and_evicts_lru() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        let cache: BoundedLruCache<NativeSessionCacheKey, Arc<usize>> = BoundedLruCache::new(2);
        let builds = AtomicUsize::new(0);
        let fetch = |digest: &str, fn_name: &str| {
            cache
                .get_or_try_insert_with((digest.to_owned(), fn_name.to_owned()), || {
                    let id = builds.fetch_add(1, Ordering::Relaxed) + 1;
                    Ok::<_, ()>(Arc::new(id))
                })
                .expect("build")
        };

        let a1 = fetch("digest_a", "fn_one");
        let a1_hit = fetch("digest_a", "fn_one");
        assert!(Arc::ptr_eq(&a1, &a1_hit), "cache hit must reuse existing Arc");
        assert_eq!(builds.load(Ordering::Relaxed), 1);

        let a2 = fetch("digest_a", "fn_two");
        assert!(
            !Arc::ptr_eq(&a1, &a2),
            "distinct fn names on the same digest must not collide"
        );
        assert_eq!(builds.load(Ordering::Relaxed), 2);
        assert_eq!(cache.len(), 2);

        // Refresh ("digest_a", "fn_one") so ("digest_a", "fn_two") becomes LRU.
        let a1_again = fetch("digest_a", "fn_one");
        assert!(Arc::ptr_eq(&a1, &a1_again));
        assert_eq!(builds.load(Ordering::Relaxed), 2);

        // Inserting a distinct program digest with the same fn name evicts ("digest_a", "fn_two").
        let b1 = fetch("digest_b", "fn_one");
        assert!(
            !Arc::ptr_eq(&a1, &b1),
            "distinct program digests with the same fn name must not collide"
        );
        assert_eq!(cache.len(), 2);
        assert_eq!(builds.load(Ordering::Relaxed), 3);

        // ("digest_a", "fn_one") is still warm.
        assert!(Arc::ptr_eq(&a1, &fetch("digest_a", "fn_one")));
        assert_eq!(builds.load(Ordering::Relaxed), 3);

        // ("digest_a", "fn_two") was evicted and must rebuild.
        let a2_rebuilt = fetch("digest_a", "fn_two");
        assert!(!Arc::ptr_eq(&a2, &a2_rebuilt));
        assert_eq!(cache.len(), 2);
        assert_eq!(builds.load(Ordering::Relaxed), 4);
    }

    #[test]
    fn native_session_cache_reuses_warm_sessions_isolates_programs_and_respects_bound() {
        let spec_a = r"
pub effect Calc {
    fn compute(x: U64) -> U64;
    fn double(x: U64) -> U64;
}
fn do_compute(x: U64) -> U64 { x + 1 }
fn do_double(x: U64) -> U64 { x * 2 }
pub machine CalcTool : Calc {
    rule compute = do_compute;
    rule double = do_double;
}
";
        let spec_b = r"
pub effect Calc {
    fn compute(x: U64) -> U64;
    fn double(x: U64) -> U64;
}
fn do_compute(x: U64) -> U64 { x + 100 }
fn do_double(x: U64) -> U64 { x * 2 }
pub machine CalcTool : Calc {
    rule compute = do_compute;
    rule double = do_double;
}
";
        let core_a = Arc::new(crate::lang::elaborate_spec(spec_a).expect("elaborate spec_a"));
        let core_b = Arc::new(crate::lang::elaborate_spec(spec_b).expect("elaborate spec_b"));
        assert_ne!(
            core_a.semantic_digest, core_b.semantic_digest,
            "distinct tool programs must produce distinct semantic digests"
        );

        let fn_compute = kayo_lang_core::lang::tool_contract::synthesized_tool_fn_name(
            "CalcTool",
            "compute",
        );
        let fn_double = kayo_lang_core::lang::tool_contract::synthesized_tool_fn_name(
            "CalcTool",
            "double",
        );
        let cache = BoundedLruCache::new(2);

        let s_a1 = get_or_compile_native_session_in(&cache, &core_a, &fn_compute)
            .expect("compile spec_a compute");
        let s_a1_hit = get_or_compile_native_session_in(&cache, &core_a, &fn_compute)
            .expect("cached spec_a compute");
        assert!(
            Arc::ptr_eq(&s_a1, &s_a1_hit),
            "repeated native call must reuse cached NativeJsonSession"
        );
        assert_eq!(
            s_a1.invoke_fn_json(
                &fn_compute,
                &[kayo_lang_core::lang::val::Val::Int(
                    kayo_lang_core::lang::core_ir::IntWidth::U64,
                    5,
                )],
                NormativeLimits::DEFAULT,
            )
            .expect("invoke spec_a compute"),
            NativeJsonOutcome::Finished { value: json!(6) }
        );

        let s_b1 = get_or_compile_native_session_in(&cache, &core_b, &fn_compute)
            .expect("compile spec_b compute");
        assert!(
            !Arc::ptr_eq(&s_a1, &s_b1),
            "distinct programs with identical handler/rule names must not collide"
        );
        assert_eq!(
            s_b1.invoke_fn_json(
                &fn_compute,
                &[kayo_lang_core::lang::val::Val::Int(
                    kayo_lang_core::lang::core_ir::IntWidth::U64,
                    5,
                )],
                NormativeLimits::DEFAULT,
            )
            .expect("invoke spec_b compute"),
            NativeJsonOutcome::Finished { value: json!(105) }
        );

        // Touch (core_a, compute) so (core_b, compute) is LRU, then insert (core_a, double).
        assert!(Arc::ptr_eq(
            &s_a1,
            &get_or_compile_native_session_in(&cache, &core_a, &fn_compute).expect("hit")
        ));
        let s_a2 = get_or_compile_native_session_in(&cache, &core_a, &fn_double)
            .expect("compile spec_a double");
        assert!(!Arc::ptr_eq(&s_a1, &s_a2));
        assert_eq!(cache.len(), 2, "eviction must respect cache capacity bound");
        assert_eq!(
            s_a2.invoke_fn_json(
                &fn_double,
                &[kayo_lang_core::lang::val::Val::Int(
                    kayo_lang_core::lang::core_ir::IntWidth::U64,
                    5,
                )],
                NormativeLimits::DEFAULT,
            )
            .expect("invoke spec_a double"),
            NativeJsonOutcome::Finished { value: json!(10) }
        );

        // (core_a, compute) stays warm while evicted (core_b, compute) creates a fresh session.
        assert!(Arc::ptr_eq(
            &s_a1,
            &get_or_compile_native_session_in(&cache, &core_a, &fn_compute).expect("still warm")
        ));
        let s_b1_rebuilt = get_or_compile_native_session_in(&cache, &core_b, &fn_compute)
            .expect("re-compile evicted spec_b compute");
        assert!(
            !Arc::ptr_eq(&s_b1, &s_b1_rebuilt),
            "evicted entry must not remain cached"
        );
        assert_eq!(cache.len(), 2);
    }
}
