//! Pure, deterministic WebAssembly Component Model guest hook dispatcher powered by `wasmtime`.
//!
//! # Purity & Determinism Guardrails
//!
//! - Every component is compiled once with `wasm_component_model(true)`, `consume_fuel(true)`,
//!   and `cranelift_nan_canonicalization(true)` (and `pulley32` when targeting `wasm32`).
//! - Components MUST declare **zero host imports** (no WASI clocks, RNG, filesystem, or network),
//!   guaranteeing mathematical purity for differential verification (`CoreEval == Native == Symbolic == Lean`).
//! - Each call executes inside a fresh isolated [`wasmtime::Store`] bounded by
//!   [`GuestPoolConfig::fuel_per_call`] and [`GuestPoolConfig::per_instance_memory_bytes`].

use std::fmt;
use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use wasmtime::component::types::{ComponentFunc, ComponentItem};
use wasmtime::component::{Component, ComponentExportIndex, InstancePre, Linker, Val};
use wasmtime::{Config, Engine, Store};

use crate::HookError;
use crate::guest::{
    COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE, ComponentVal, GUEST_ENGINE_ID,
    GuestPoolConfig, WasmBinaryKind, guest_module_identity, guest_runtime_digest, to_wit_kebab,
};
#[cfg(feature = "wasm-hooks")]
use crate::wasm_guest::WasmGuestDispatcher;
use crate::wasm_limits::{GuestLimits, classify_wasmtime_error};

struct ComponentStoreState {
    limits: GuestLimits,
}

struct ActiveCallGuard<'a> {
    counter: &'a AtomicU32,
}

impl Drop for ActiveCallGuard<'_> {
    fn drop(&mut self) {
        self.counter.fetch_sub(1, Ordering::AcqRel);
    }
}

#[derive(Clone)]
struct ExportedHookFn {
    interface: Option<String>,
    name: String,
    index: ComponentExportIndex,
    result_count: usize,
}

/// Pure, fuel-metered WebAssembly Component Model hook dispatcher powered by `wasmtime`.
///
/// Supports dynamic typed invocation of any exported WIT function (top-level or inside an
/// exported interface instance) without host-side proc-macro code generation.
pub struct WasmComponentDispatcher {
    engine: Engine,
    instance_pre: InstancePre<ComponentStoreState>,
    config: GuestPoolConfig,
    exports: Vec<ExportedHookFn>,
    wasm_bytes: Vec<u8>,
    module_identity: [u8; 32],
    runtime_digest: [u8; 32],
    active_calls: AtomicU32,
    invocations: AtomicU64,
}

fn pre_instantiate(
    linker: &Linker<ComponentStoreState>,
    component: &Component,
) -> Result<InstancePre<ComponentStoreState>, HookError> {
    linker
        .instantiate_pre(component)
        .map_err(|err| HookError::GuestTrap(format!("failed to pre-instantiate component: {err}")))
}

impl fmt::Debug for WasmComponentDispatcher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasmComponentDispatcher")
            .field("config", &self.config)
            .field("export_count", &self.exports.len())
            .field("active_calls", &self.active_calls.load(Ordering::Relaxed))
            .field("invocations", &self.invocations.load(Ordering::Relaxed))
            .finish_non_exhaustive()
    }
}

impl WasmComponentDispatcher {
    /// Compiles and validates a pure WebAssembly Component from raw `.wasm` bytes.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `config` is invalid, or [`HookError::GuestTrap`] if
    /// `wasm_bytes` is not a valid WebAssembly Component or declares any host imports.
    pub fn from_wasm_bytes(wasm_bytes: &[u8], config: GuestPoolConfig) -> Result<Self, HookError> {
        config.validate()?;
        if WasmBinaryKind::detect(wasm_bytes) != Some(WasmBinaryKind::Component) {
            return Err(HookError::GuestTrap(
                "wasm bytes do not carry a WebAssembly Component Model header".to_owned(),
            ));
        }

        let engine = build_pure_component_engine()?;
        let component = Component::from_binary(&engine, wasm_bytes)
            .map_err(|err| HookError::GuestTrap(format!("invalid wasm component: {err}")))?;

        let comp_ty = component.component_type();
        if let Some((import_name, _)) = comp_ty.imports(&engine).next() {
            return Err(HookError::GuestTrap(format!(
                "pure kayo hook component must not declare host imports (found `{import_name}`)"
            )));
        }

        let exports = index_component_exports(&engine, &component);
        if exports.is_empty() {
            return Err(HookError::GuestTrap(
                "wasm component exports no callable WIT functions".to_owned(),
            ));
        }

        let instance_pre = pre_instantiate(&Linker::new(&engine), &component)?;
        let module_identity =
            guest_module_identity(COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE, &[wasm_bytes]);
        Ok(Self {
            engine,
            instance_pre,
            config,
            exports,
            wasm_bytes: wasm_bytes.to_vec(),
            module_identity,
            runtime_digest: guest_runtime_digest(module_identity, &config, &[]),
            active_calls: AtomicU32::new(0),
            invocations: AtomicU64::new(0),
        })
    }

    /// Compiles a WebAssembly Component whose imported WIT interfaces are satisfied exclusively
    /// by pure provider [`WasmComponentDispatcher`] instances (strictly rejecting WASI or any
    /// unsatisfied host import).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `config` is invalid, or [`HookError::GuestTrap`] if
    /// `wasm_bytes` is invalid, has an unsatisfied import, or exports no callable WIT functions.
    pub fn from_linked_components(
        wasm_bytes: &[u8],
        providers: &[Arc<Self>],
        config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        config.validate()?;
        if WasmBinaryKind::detect(wasm_bytes) != Some(WasmBinaryKind::Component) {
            return Err(HookError::GuestTrap(
                "wasm bytes do not carry a WebAssembly Component Model header".to_owned(),
            ));
        }

        let engine = build_pure_component_engine()?;
        let component = Component::from_binary(&engine, wasm_bytes)
            .map_err(|err| HookError::GuestTrap(format!("invalid wasm component: {err}")))?;

        let mut linker = Linker::<ComponentStoreState>::new(&engine);
        let comp_ty = component.component_type();
        for (import_name, item) in comp_ty.imports(&engine) {
            match item.ty {
                ComponentItem::ComponentInstance(inst_ty) => {
                    let provider = find_provider_for_interface(providers, import_name)?;
                    let mut inst_linker = linker.instance(import_name).map_err(|err| {
                        HookError::GuestTrap(format!(
                            "failed to define linked interface `{import_name}`: {err}"
                        ))
                    })?;
                    for (fn_name, fn_item) in inst_ty.exports(&engine) {
                        if matches!(fn_item.ty, ComponentItem::ComponentFunc(_)) {
                            let prov = Arc::clone(provider);
                            let iface_owned = import_name.to_owned();
                            let fn_owned = fn_name.to_owned();
                            inst_linker
                                .func_new(fn_name, move |mut store, _ty, params, results| {
                                    let caller_fuel = store
                                        .get_fuel()
                                        .map_err(|e| wasmtime::format_err!("{e}"))?;
                                    let remaining = prov
                                        .invoke_raw_with_fuel(
                                            Some(&iface_owned),
                                            &fn_owned,
                                            params,
                                            results,
                                            caller_fuel,
                                        )
                                        .map_err(wasmtime::Error::new)?;
                                    store
                                        .set_fuel(remaining)
                                        .map_err(|e| wasmtime::format_err!("{e}"))?;
                                    Ok(())
                                })
                                .map_err(|err| {
                                    HookError::GuestTrap(format!(
                                        "failed to link `{import_name}#{fn_name}`: {err}"
                                    ))
                                })?;
                        }
                    }
                }
                _ => {
                    return Err(HookError::GuestTrap(format!(
                        "unsupported top-level component import `{import_name}` (expected pure hook interface)"
                    )));
                }
            }
        }

        let exports = index_component_exports(&engine, &component);
        if exports.is_empty() {
            return Err(HookError::GuestTrap(
                "wasm component exports no callable WIT functions".to_owned(),
            ));
        }

        let mut provider_ids: Vec<[u8; 32]> = providers.iter().map(|p| p.module_identity).collect();
        provider_ids.sort_unstable();
        let mut identity_parts: Vec<&[u8]> = Vec::with_capacity(1 + provider_ids.len());
        identity_parts.push(wasm_bytes);
        identity_parts.extend(provider_ids.iter().map(<[u8; 32]>::as_slice));
        let module_identity =
            guest_module_identity(COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE, &identity_parts);
        let provider_digests: Vec<[u8; 32]> = providers.iter().map(|p| p.runtime_digest).collect();
        let instance_pre = pre_instantiate(&linker, &component)?;

        Ok(Self {
            engine,
            instance_pre,
            config,
            exports,
            wasm_bytes: wasm_bytes.to_vec(),
            module_identity,
            runtime_digest: guest_runtime_digest(module_identity, &config, &provider_digests),
            active_calls: AtomicU32::new(0),
            invocations: AtomicU64::new(0),
        })
    }

    /// Returns the [`crate::guest_runtime_digest`] of this component: its bytes, engine, target,
    /// pool configuration, and (recursively) the sorted runtime digests of linked providers.
    #[must_use]
    pub const fn runtime_digest(&self) -> [u8; 32] {
        self.runtime_digest
    }

    /// Returns the raw `.wasm` component bytes.
    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        &self.wasm_bytes
    }

    /// Returns the cache identity of this component (bytes, linked provider identities, engine
    /// id and profile, Wasmtime version); see [`crate::guest_module_identity`].
    #[must_use]
    pub const fn module_identity(&self) -> [u8; 32] {
        self.module_identity
    }

    /// Reads, compiles, and validates a pure WebAssembly Component from a `.wasm` file on disk.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::GuestTrap`] if reading or validating the component fails, or
    /// [`HookError::DomainError`] if `config` is invalid.
    pub fn from_wasm_file(
        path: impl AsRef<Path>,
        config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        let bytes = fs::read(path.as_ref()).map_err(|err| {
            HookError::GuestTrap(format!(
                "failed to read wasm component `{}`: {err}",
                path.as_ref().display()
            ))
        })?;
        Self::from_wasm_bytes(&bytes, config)
    }

    /// Returns the pool configuration enforcing fuel and memory ceilings.
    #[must_use]
    pub const fn pool_config(&self) -> &GuestPoolConfig {
        &self.config
    }

    /// Returns total completed or attempted invocations across this dispatcher.
    #[must_use]
    pub fn invocation_count(&self) -> u64 {
        self.invocations.load(Ordering::Relaxed)
    }

    /// Lists all discovered `(interface_name, function_name)` exports on this component.
    #[must_use]
    pub fn exported_functions(&self) -> Vec<(Option<String>, String)> {
        self.exports
            .iter()
            .map(|e| (e.interface.clone(), e.name.clone()))
            .collect()
    }

    /// Invokes an exported WIT function dynamically using typed [`ComponentVal`] arguments.
    ///
    /// Interface and function names are matched in canonical WIT kebab-case (e.g., `EvmCrypto`
    /// matches `evm-crypto` or `kayo:evm/evm-crypto@0.1.0`; `f32_add` matches `f32-add`).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::UnknownHook`] if no matching export exists,
    /// [`HookError::GuestResourceExhausted`] if fuel/memory/pool limits are exceeded, or
    /// [`HookError::GuestTrap`] if the component traps or returns an unsupported WIT value.
    pub fn invoke_typed(
        &self,
        interface: Option<&str>,
        func_name: &str,
        args: &[ComponentVal],
    ) -> Result<ComponentVal, HookError> {
        let target = self.resolve_export(interface, func_name).ok_or_else(|| {
            let label = interface.map_or_else(
                || func_name.to_owned(),
                |iface| format!("{iface}::{func_name}"),
            );
            HookError::UnknownHook(label)
        })?;

        let params: Vec<Val> = args.iter().map(component_val_to_wasmtime).collect();
        let mut results = vec![Val::Bool(false); target.result_count];
        let _remaining_fuel = self.invoke_raw_with_fuel(
            interface,
            func_name,
            &params,
            &mut results,
            self.config.fuel_per_call,
        )?;

        match results.as_slice() {
            [] => Ok(ComponentVal::Unit),
            [single] => wasmtime_val_to_component(single),
            many => {
                let mut items = Vec::with_capacity(many.len());
                for v in many {
                    items.push(wasmtime_val_to_component(v)?);
                }
                Ok(ComponentVal::Tuple(items))
            }
        }
    }

    /// Invokes an exported WIT function directly on `wasmtime::component::Val` slices using the
    /// supplied `fuel_budget`, returning the remaining fuel after the call.
    ///
    /// Used both by [`Self::invoke_typed`] and by linked-component trampolines so cross-component
    /// calls share the caller's single fuel budget and avoid lossy `ComponentVal` round-trips.
    fn invoke_raw_with_fuel(
        &self,
        interface: Option<&str>,
        func_name: &str,
        params: &[Val],
        results: &mut [Val],
        fuel_budget: u64,
    ) -> Result<u64, HookError> {
        let target = self.resolve_export(interface, func_name).ok_or_else(|| {
            let label = interface.map_or_else(
                || func_name.to_owned(),
                |iface| format!("{iface}::{func_name}"),
            );
            HookError::UnknownHook(label)
        })?;

        let prev_active = self.active_calls.fetch_add(1, Ordering::AcqRel);
        let _guard = ActiveCallGuard {
            counter: &self.active_calls,
        };
        let _strategy = self.config.select_strategy(prev_active)?;
        self.invocations.fetch_add(1, Ordering::Relaxed);

        let limits = GuestLimits {
            memory_bytes: self.config.per_instance_memory_bytes(),
            ..Default::default()
        };
        let mut store = Store::try_new(&self.engine, ComponentStoreState { limits })
            .map_err(|e| classify_wasmtime_error(&e))?;
        store.limiter(|state| &mut state.limits);
        store
            .set_fuel(fuel_budget)
            .map_err(|err| HookError::GuestTrap(format!("failed to set component fuel: {err}")))?;

        let instance = self
            .instance_pre
            .instantiate(&mut store)
            .map_err(|e| classify_wasmtime_error(&e))?;

        let func = instance.get_func(&mut store, target.index).ok_or_else(|| {
            HookError::GuestTrap(format!(
                "resolved export `{}` missing from instantiated component",
                target.name
            ))
        })?;

        func.call(&mut store, params, results)
            .map_err(|e| classify_wasmtime_error(&e))?;

        store
            .get_fuel()
            .map_err(|err| HookError::GuestTrap(format!("failed to read remaining fuel: {err}")))
    }

    fn resolve_export(&self, interface: Option<&str>, func_name: &str) -> Option<&ExportedHookFn> {
        let kebab_fn = to_wit_kebab(func_name);
        if let Some(iface) = interface {
            let is_qualified = iface.contains(':') || iface.contains('/') || iface.contains('@');
            if is_qualified {
                // Fully-qualified `ns:pkg/iface@version` lookups require exact equality.
                return self.exports.iter().find(|e| {
                    e.interface.as_deref() == Some(iface)
                        && (e.name == kebab_fn || e.name == func_name)
                });
            }
            let kebab_iface = to_wit_kebab(iface);
            let mut matches = self.exports.iter().filter(|e| {
                e.interface
                    .as_deref()
                    .is_some_and(|exp_iface| interface_matches(exp_iface, iface, &kebab_iface))
                    && (e.name == kebab_fn || e.name == func_name)
            });
            if let Some(first) = matches.next() {
                // Reject ambiguous short-name collisions across multiple packages or versions.
                return matches.next().is_none().then_some(first);
            }
        }
        // Fallback: top-level exported function with matching name.
        self.exports
            .iter()
            .find(|e| e.interface.is_none() && (e.name == kebab_fn || e.name == func_name))
            .or_else(|| {
                // If only a single exported interface provides this function, allow unqualified lookup.
                let mut matches = self
                    .exports
                    .iter()
                    .filter(|e| e.name == kebab_fn || e.name == func_name);
                let first = matches.next()?;
                if matches.next().is_none() {
                    Some(first)
                } else {
                    None
                }
            })
    }
}

/// Unified WebAssembly hook runtime supporting both Wasm Components (primary, `wasmtime`) and
/// Core Wasm ABI v1 modules (`wasmtime`), auto-detected from the 8-byte binary header.
#[derive(Debug)]
pub enum WasmHookRuntime {
    /// WebAssembly Component Model binary executed via `wasmtime`.
    Component(Box<WasmComponentDispatcher>),
    /// Core WebAssembly Guest Plugin ABI v1 module executed via `wasmtime`.
    #[cfg(feature = "wasm-hooks")]
    CoreModule(Box<WasmGuestDispatcher>),
}

impl WasmHookRuntime {
    /// Returns the raw `.wasm` binary bytes for content-addressed cache keying.
    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        match self {
            Self::Component(c) => c.wasm_bytes(),
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => m.wasm_bytes(),
        }
    }

    /// Returns the stable engine identity tag (`wasmtime-component-v1` or `wasmtime-core-v1`)
    /// for folding into content-addressed cache keys.
    #[must_use]
    pub const fn engine_identity(&self) -> &'static str {
        match self {
            Self::Component(_) => COMPONENT_ENGINE_ID,
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(_) => GUEST_ENGINE_ID,
        }
    }

    /// Returns the cache identity of the loaded binary (see [`crate::guest_module_identity`]).
    #[must_use]
    pub const fn module_identity(&self) -> [u8; 32] {
        match self {
            Self::Component(c) => c.module_identity(),
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => m.module_identity(),
        }
    }

    /// Returns the [`crate::guest_runtime_digest`] of the loaded binary, covering linked
    /// providers, target, and pool configuration.
    #[must_use]
    pub const fn runtime_digest(&self) -> [u8; 32] {
        match self {
            Self::Component(c) => c.runtime_digest(),
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => m.runtime_digest(),
        }
    }

    /// Returns the pool configuration (`fuel_per_call`, `max_memory_bytes`, ...) governing this
    /// runtime for folding into content-addressed cache keys.
    #[must_use]
    pub const fn pool_config(&self) -> &GuestPoolConfig {
        match self {
            Self::Component(c) => c.pool_config(),
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => m.pool_config_ref(),
        }
    }

    /// Loads a WebAssembly hook binary from raw bytes, auto-detecting Component vs Core Module.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::GuestTrap`] or [`HookError::DomainError`] if validation fails.
    pub fn from_wasm_bytes(bytes: &[u8], config: GuestPoolConfig) -> Result<Self, HookError> {
        match WasmBinaryKind::detect(bytes) {
            Some(WasmBinaryKind::Component) => Ok(Self::Component(Box::new(
                WasmComponentDispatcher::from_wasm_bytes(bytes, config)?,
            ))),
            Some(WasmBinaryKind::CoreModule) => {
                #[cfg(feature = "wasm-hooks")]
                {
                    Ok(Self::CoreModule(Box::new(
                        WasmGuestDispatcher::from_wasm_bytes(bytes, config)?,
                    )))
                }
                #[cfg(not(feature = "wasm-hooks"))]
                {
                    Err(HookError::GuestTrap(
                        "core wasm module supplied but `wasm-hooks` feature is disabled".to_owned(),
                    ))
                }
            }
            None => Err(HookError::GuestTrap(
                "file is neither a valid WebAssembly Component nor Core Module".to_owned(),
            )),
        }
    }

    /// Loads a WebAssembly hook binary from disk, auto-detecting Component vs Core Module.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::GuestTrap`] or [`HookError::DomainError`] if reading or validation fails.
    pub fn from_wasm_file(
        path: impl AsRef<Path>,
        config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        let bytes = fs::read(path.as_ref()).map_err(|err| {
            HookError::GuestTrap(format!(
                "failed to read wasm hook `{}`: {err}",
                path.as_ref().display()
            ))
        })?;
        Self::from_wasm_bytes(&bytes, config)
    }

    /// Returns whether this runtime holds a WebAssembly Component Model binary.
    #[must_use]
    pub const fn is_component(&self) -> bool {
        matches!(self, Self::Component(_))
    }
}

fn build_pure_component_engine() -> Result<Engine, HookError> {
    let mut cfg = Config::new();
    cfg.wasm_component_model(true);
    cfg.consume_fuel(true);
    cfg.wasm_relaxed_simd(false);
    cfg.cranelift_nan_canonicalization(true);
    cfg.wasm_gc(false);
    cfg.wasm_memory64(false);
    cfg.wasm_exceptions(false);
    #[cfg(target_arch = "wasm32")]
    {
        cfg.target("pulley32").map_err(|err| {
            HookError::GuestTrap(format!("failed to configure pulley32 target: {err}"))
        })?;
        cfg.signals_based_traps(false);
        cfg.memory_guard_size(0);
        cfg.memory_reservation(0);
        cfg.memory_init_cow(false);
    }
    Engine::new(&cfg).map_err(|err| {
        HookError::GuestTrap(format!("failed to initialize wasmtime component engine: {err}"))
    })
}

fn index_component_exports(engine: &Engine, component: &Component) -> Vec<ExportedHookFn> {
    let mut out = Vec::new();
    let comp_ty = component.component_type();
    for (name, item) in comp_ty.exports(engine) {
        match item.ty {
            ComponentItem::ComponentFunc(func_ty) => {
                if let Some(index) = component.get_export_index(None, name) {
                    out.push(ExportedHookFn {
                        interface: None,
                        name: name.to_owned(),
                        index,
                        result_count: count_func_results(&func_ty),
                    });
                }
            }
            ComponentItem::ComponentInstance(inst_ty) => {
                if let Some(inst_idx) = component.get_export_index(None, name) {
                    for (fn_name, fn_item) in inst_ty.exports(engine) {
                        if let ComponentItem::ComponentFunc(func_ty) = fn_item.ty
                            && let Some(fn_idx) = component.get_export_index(Some(&inst_idx), fn_name)
                        {
                            out.push(ExportedHookFn {
                                interface: Some(name.to_owned()),
                                name: fn_name.to_owned(),
                                index: fn_idx,
                                result_count: count_func_results(&func_ty),
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn count_func_results(func_ty: &ComponentFunc) -> usize {
    func_ty.results().len()
}

fn find_provider_for_interface<'a>(
    providers: &'a [Arc<WasmComponentDispatcher>],
    import_name: &str,
) -> Result<&'a Arc<WasmComponentDispatcher>, HookError> {
    let mut matched = providers.iter().filter(|p| {
        p.exports
            .iter()
            .any(|e| e.interface.as_deref() == Some(import_name))
    });
    let Some(first) = matched.next() else {
        return Err(HookError::GuestTrap(format!(
            "unsatisfied component import interface `{import_name}` (requires exact fully-qualified provider export)"
        )));
    };
    if matched.next().is_some() {
        return Err(HookError::GuestTrap(format!(
            "ambiguous providers for component import interface `{import_name}`"
        )));
    }
    Ok(first)
}

fn interface_matches(exported: &str, raw: &str, kebab: &str) -> bool {
    if exported == raw || exported == kebab {
        return true;
    }
    if raw.contains(':') || raw.contains('/') || raw.contains('@') {
        return false;
    }
    // Short unqualified lookup only (caller already verified uniqueness).
    let without_ver = exported.split_once('@').map_or(exported, |(head, _)| head);
    let short = without_ver
        .rsplit_once('/')
        .map_or(without_ver, |(_, tail)| tail);
    short == raw || short == kebab
}

fn component_val_to_wasmtime(v: &ComponentVal) -> Val {
    match v {
        ComponentVal::Unit => Val::Tuple(Vec::new()),
        ComponentVal::Bool(b) => Val::Bool(*b),
        ComponentVal::U8(n) => Val::U8(*n),
        ComponentVal::U16(n) => Val::U16(*n),
        ComponentVal::U32(n) => Val::U32(*n),
        ComponentVal::U64(n) => Val::U64(*n),
        ComponentVal::S64(n) => Val::S64(*n),
        ComponentVal::U256(limbs) => Val::Tuple(vec![
            Val::U64(limbs[0]),
            Val::U64(limbs[1]),
            Val::U64(limbs[2]),
            Val::U64(limbs[3]),
        ]),
        ComponentVal::String(s) => Val::String(s.clone()),
        ComponentVal::Bytes(bs) => Val::List(bs.iter().copied().map(Val::U8).collect()),
        ComponentVal::List(xs) => Val::List(xs.iter().map(component_val_to_wasmtime).collect()),
        ComponentVal::Option(opt) => Val::Option(
            opt.as_deref()
                .map(|inner| Box::new(component_val_to_wasmtime(inner))),
        ),
        ComponentVal::Result(res) => match res {
            Ok(ok_v) => Val::Result(Ok(Some(Box::new(component_val_to_wasmtime(ok_v))))),
            Err(err_v) => Val::Result(Err(Some(Box::new(component_val_to_wasmtime(err_v))))),
        },
        ComponentVal::Tuple(xs) => Val::Tuple(xs.iter().map(component_val_to_wasmtime).collect()),
        ComponentVal::Record(fs) => Val::Record(
            fs.iter()
                .map(|(k, fv)| (to_wit_kebab(k), component_val_to_wasmtime(fv)))
                .collect(),
        ),
        ComponentVal::Variant(tag, payload) => Val::Variant(
            to_wit_kebab(tag),
            payload
                .as_deref()
                .map(|p| Box::new(component_val_to_wasmtime(p))),
        ),
        ComponentVal::Enum(tag) => Val::Enum(to_wit_kebab(tag)),
    }
}

fn wasmtime_val_to_component(v: &Val) -> Result<ComponentVal, HookError> {
    match v {
        Val::Bool(b) => Ok(ComponentVal::Bool(*b)),
        Val::U8(n) => Ok(ComponentVal::U8(*n)),
        Val::U16(n) => Ok(ComponentVal::U16(*n)),
        Val::U32(n) => Ok(ComponentVal::U32(*n)),
        Val::U64(n) => Ok(ComponentVal::U64(*n)),
        Val::S64(n) => Ok(ComponentVal::S64(*n)),
        Val::S8(n) => Ok(ComponentVal::S64(i64::from(*n))),
        Val::S16(n) => Ok(ComponentVal::S64(i64::from(*n))),
        Val::S32(n) => Ok(ComponentVal::S64(i64::from(*n))),
        Val::String(s) => Ok(ComponentVal::String(s.clone())),
        Val::List(xs) => {
            if !xs.is_empty() && xs.iter().all(|x| matches!(x, Val::U8(_))) {
                let mut bytes = Vec::with_capacity(xs.len());
                for x in xs {
                    if let Val::U8(b) = x {
                        bytes.push(*b);
                    }
                }
                return Ok(ComponentVal::Bytes(bytes));
            }
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(wasmtime_val_to_component(x)?);
            }
            Ok(ComponentVal::List(out))
        }
        Val::Option(opt) => match opt {
            Some(inner) => Ok(ComponentVal::Option(Some(Box::new(
                wasmtime_val_to_component(inner)?,
            )))),
            None => Ok(ComponentVal::Option(None)),
        },
        Val::Result(res) => match res {
            Ok(Some(inner)) => Ok(ComponentVal::Result(Ok(Box::new(
                wasmtime_val_to_component(inner)?,
            )))),
            Ok(None) => Ok(ComponentVal::Result(Ok(Box::new(ComponentVal::Unit)))),
            Err(Some(inner)) => Ok(ComponentVal::Result(Err(Box::new(
                wasmtime_val_to_component(inner)?,
            )))),
            Err(None) => Ok(ComponentVal::Result(Err(Box::new(ComponentVal::Unit)))),
        },
        Val::Tuple(xs) => {
            if let [Val::U64(l0), Val::U64(l1), Val::U64(l2), Val::U64(l3)] = xs.as_slice() {
                return Ok(ComponentVal::U256([*l0, *l1, *l2, *l3]));
            }
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(wasmtime_val_to_component(x)?);
            }
            Ok(ComponentVal::Tuple(out))
        }
        Val::Record(fs) => {
            let mut out = Vec::with_capacity(fs.len());
            for (k, fv) in fs {
                out.push((k.clone(), wasmtime_val_to_component(fv)?));
            }
            Ok(ComponentVal::Record(out))
        }
        Val::Variant(tag, payload) => {
            let p = match payload {
                Some(inner) => Some(Box::new(wasmtime_val_to_component(inner)?)),
                None => None,
            };
            Ok(ComponentVal::Variant(tag.clone(), p))
        }
        Val::Enum(tag) => Ok(ComponentVal::Enum(tag.clone())),
        other => Err(HookError::GuestTrap(format!(
            "unsupported WIT return value from component: {other:?}"
        ))),
    }
}

/// Wraps a `wit-bindgen` core WebAssembly module (compiled for `wasm32-unknown-unknown`) into a
/// pure, self-contained WebAssembly Component Model binary using `wit-component`.
///
/// # Errors
///
/// Returns [`HookError::GuestTrap`] if `core_wasm` lacks embedded component-type metadata or
/// fails component validation.
pub fn componentize_core_module(core_wasm: &[u8]) -> Result<Vec<u8>, HookError> {
    wit_component::ComponentEncoder::default()
        .validate(true)
        .module(core_wasm)
        .map_err(|err| HookError::GuestTrap(format!("failed to load core module for componentization: {err}")))?
        .encode()
        .map_err(|err| HookError::GuestTrap(format!("failed to encode wasm component: {err}")))
}

/// Core WebAssembly scalar value exchanged with [`run_core_wasm_export`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreWasmVal {
    /// 32-bit integer bit pattern.
    I32(u32),
    /// 64-bit integer bit pattern.
    I64(u64),
    /// 32-bit IEEE-754 float bit pattern.
    F32(u32),
    /// 64-bit IEEE-754 float bit pattern.
    F64(u64),
}

/// Executes an exported function on a pure Core WebAssembly binary using `wasmtime` with
/// deterministic fuel metering and zero host imports (used as live WebAssembly reference oracle).
///
/// # Errors
///
/// Returns [`HookError::GuestResourceExhausted`] on host limits and [`HookError::GuestTrap`] on guest errors.
pub fn run_core_wasm_export(
    wasm_bytes: &[u8],
    export_name: &str,
    args: &[CoreWasmVal],
    fuel: u64,
) -> Result<Vec<CoreWasmVal>, HookError> {
    run_core_wasm_sequence(wasm_bytes, &[(export_name, args)], fuel)
}

/// Compile and instantiate a Core WebAssembly module once, execute a sequence of exported
/// calls in order against the same instance, and return the final call's results.
///
/// # Errors
///
/// Returns [`HookError::GuestResourceExhausted`] on host limits and [`HookError::GuestTrap`] on guest errors.
pub fn run_core_wasm_sequence(
    wasm_bytes: &[u8],
    calls: &[(&str, &[CoreWasmVal])],
    fuel: u64,
) -> Result<Vec<CoreWasmVal>, HookError> {
    let mut cfg = Config::new();
    cfg.consume_fuel(true);
    cfg.wasm_relaxed_simd(false);
    #[cfg(not(target_arch = "wasm32"))]
    cfg.cranelift_nan_canonicalization(true);
    #[cfg(target_arch = "wasm32")]
    {
        cfg.target("pulley32")
            .map_err(|e| HookError::GuestTrap(format!("pulley32 target: {e}")))?;
        cfg.signals_based_traps(false);
        cfg.memory_guard_size(0);
        cfg.memory_reservation(0);
        cfg.memory_init_cow(false);
    }
    let engine = Engine::new(&cfg)
        .map_err(|e| HookError::GuestTrap(format!("wasmtime engine init: {e}")))?;
    let module = wasmtime::Module::from_binary(&engine, wasm_bytes)
        .map_err(|e| HookError::GuestTrap(format!("core wasm compile: {e:#}")))?;
    let limits = GuestLimits::default();
    let mut store = Store::try_new(&engine, ComponentStoreState { limits })
        .map_err(|e| classify_wasmtime_error(&e))?;
    store.limiter(|state| &mut state.limits);
    store
        .set_fuel(fuel)
        .map_err(|e| HookError::GuestTrap(format!("set fuel: {e}")))?;
    let instance = wasmtime::Instance::new(&mut store, &module, &[])
        .map_err(|e| classify_wasmtime_error(&e))?;

    let mut last_out = Vec::new();
    for &(export_name, args) in calls {
        let func = instance
            .get_func(&mut store, export_name)
            .ok_or_else(|| HookError::GuestTrap(format!("missing export `{export_name}`")))?;
        let ty = func.ty(&store);
        let wt_args: Vec<wasmtime::Val> = args
            .iter()
            .map(|v| match *v {
                CoreWasmVal::I32(bits) => {
                    wasmtime::Val::I32(i32::from_ne_bytes(bits.to_ne_bytes()))
                }
                CoreWasmVal::I64(bits) => {
                    wasmtime::Val::I64(i64::from_ne_bytes(bits.to_ne_bytes()))
                }
                CoreWasmVal::F32(bits) => wasmtime::Val::F32(bits),
                CoreWasmVal::F64(bits) => wasmtime::Val::F64(bits),
            })
            .collect();
        let mut wt_results = vec![wasmtime::Val::I32(0); ty.results().len()];
        func.call(&mut store, &wt_args, &mut wt_results)
            .map_err(|e| classify_wasmtime_error(&e))?;
        last_out.clear();
        for v in wt_results {
            match v {
                wasmtime::Val::I32(x) => {
                    last_out.push(CoreWasmVal::I32(u32::from_ne_bytes(x.to_ne_bytes())));
                }
                wasmtime::Val::I64(x) => {
                    last_out.push(CoreWasmVal::I64(u64::from_ne_bytes(x.to_ne_bytes())));
                }
                wasmtime::Val::F32(bits) => last_out.push(CoreWasmVal::F32(bits)),
                wasmtime::Val::F64(bits) => last_out.push(CoreWasmVal::F64(bits)),
                other => {
                    return Err(HookError::GuestTrap(format!(
                        "unsupported core wasm result value: {other:?}"
                    )));
                }
            }
        }
    }
    Ok(last_out)
}

#[cfg(test)]
mod tests {
    use super::{WasmBinaryKind, WasmComponentDispatcher, WasmHookRuntime, interface_matches};
    use crate::HookError;
    use crate::guest::{GuestPoolConfig, to_wit_kebab};

    #[test]
    fn binary_kind_and_wit_naming_match_component_model_conventions() {
        assert_eq!(
            WasmBinaryKind::detect(b"\0asm\x01\x00\x00\x00"),
            Some(WasmBinaryKind::CoreModule)
        );
        assert_eq!(
            WasmBinaryKind::detect(b"\0asm\x0d\x00\x01\x00"),
            Some(WasmBinaryKind::Component)
        );
        assert_eq!(WasmBinaryKind::detect(b"not-wasm"), None);

        assert_eq!(to_wit_kebab("EvmCrypto"), "evm-crypto");
        assert_eq!(to_wit_kebab("WasmFloat"), "wasm-float");
        assert_eq!(to_wit_kebab("f32_add"), "f32-add");
        assert_eq!(to_wit_kebab("keccak256"), "keccak256");

        assert!(interface_matches(
            "kayo:evm/evm-crypto@0.1.0",
            "EvmCrypto",
            "evm-crypto"
        ));
        assert!(interface_matches("evm-crypto", "EvmCrypto", "evm-crypto"));
        assert!(!interface_matches("kayo:evm/other@0.1.0", "EvmCrypto", "evm-crypto"));
    }

    #[test]
    fn component_dispatcher_rejects_core_module_header() {
        let err = WasmComponentDispatcher::from_wasm_bytes(
            b"\0asm\x01\x00\x00\x00",
            GuestPoolConfig::default(),
        )
        .expect_err("core module must be rejected by component dispatcher");
        assert!(matches!(err, HookError::GuestTrap(_)));

        let runtime_err = WasmHookRuntime::from_wasm_bytes(b"bad", GuestPoolConfig::default())
            .expect_err("garbage bytes must fail");
        assert!(matches!(runtime_err, HookError::GuestTrap(_)));
    }

    fn encode_wat(src: &str) -> Vec<u8> {
        let buf = wast::parser::ParseBuffer::new(src).expect("wat lex");
        let mut wat = wast::parser::parse::<wast::Wat<'_>>(&buf).expect("wat parse");
        wat.encode().expect("wat encode")
    }

    #[test]
    fn table_growth_bomb_fails_with_resource_exhausted() {
        // Core Wasm table-growth bomb: tries to grow a funcref table by 200_000 elements.
        let core_bomb = encode_wat(
            r#"(module
                (table 1 funcref)
                (func (export "bomb") (result i32)
                    (table.grow 0 (ref.null func) (i32.const 200000))
                )
            )"#,
        );
        let core_err = super::run_core_wasm_export(&core_bomb, "bomb", &[], 1_000_000)
            .expect_err("core wasm table.grow past StoreLimits must fail");
        assert!(
            matches!(core_err, HookError::GuestResourceExhausted(_)),
            "expected GuestResourceExhausted for core table bomb, got: {core_err:?}"
        );

        // Component Model table-growth bomb: declares a core module whose table exceeds limit.
        let comp_bomb = encode_wat(
            r#"(component
                (core module $m
                    (table 1 funcref)
                    (func (export "bomb") (result i32)
                        (table.grow 0 (ref.null func) (i32.const 200000))
                    )
                )
                (core instance $i (instantiate $m))
                (func (export "bomb") (result u32)
                    (canon lift (core func $i "bomb"))
                )
            )"#,
        );
        let dispatcher =
            WasmComponentDispatcher::from_wasm_bytes(&comp_bomb, GuestPoolConfig::default())
                .expect("component compiles");
        let comp_err = dispatcher
            .invoke_typed(None, "bomb", &[])
            .expect_err("component table.grow past StoreLimits must fail");
        assert!(
            matches!(comp_err, HookError::GuestResourceExhausted(_)),
            "expected GuestResourceExhausted for component table bomb, got: {comp_err:?}"
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "constructs two providers and two consumers in WAT to exercise namespace and version isolation"
    )]
    fn linked_components_reject_short_name_and_version_collisions() {
        let provider_a = encode_wat(
            r#"(component
                (core module $m
                    (func (export "calc") (param i32) (result i32)
                        (i32.add (local.get 0) (i32.const 10))
                    )
                )
                (core instance $i (instantiate $m))
                (func $calc (param "x" u32) (result u32)
                    (canon lift (core func $i "calc"))
                )
                (instance $math (export "calc" (func $calc)))
                (export "foo:a/math@0.1.0" (instance $math))
            )"#,
        );
        let provider_b_v2 = encode_wat(
            r#"(component
                (core module $m
                    (func (export "calc") (param i32) (result i32)
                        (i32.add (local.get 0) (i32.const 20))
                    )
                )
                (core instance $i (instantiate $m))
                (func $calc (param "x" u32) (result u32)
                    (canon lift (core func $i "calc"))
                )
                (instance $math (export "calc" (func $calc)))
                (export "foo:a/math@0.2.0" (instance $math))
            )"#,
        );
        let consumer_bar = encode_wat(
            r#"(component
                (import "bar:b/math@0.1.0" (instance $math
                    (export "calc" (func (param "x" u32) (result u32)))
                ))
                (core func $calc (canon lower (func $math "calc")))
                (core module $m
                    (import "env" "calc" (func $c (param i32) (result i32)))
                    (func (export "run") (param i32) (result i32)
                        (call $c (local.get 0))
                    )
                )
                (core instance $env (export "calc" (func $calc)))
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "run") (param "x" u32) (result u32)
                    (canon lift (core func $i "run"))
                )
            )"#,
        );

        let disp_a = std::sync::Arc::new(
            WasmComponentDispatcher::from_wasm_bytes(&provider_a, GuestPoolConfig::default())
                .expect("provider A compiles"),
        );
        let disp_b = std::sync::Arc::new(
            WasmComponentDispatcher::from_wasm_bytes(&provider_b_v2, GuestPoolConfig::default())
                .expect("provider B v2 compiles"),
        );

        // Neither `foo:a/math@0.1.0` nor `foo:a/math@0.2.0` may satisfy `bar:b/math@0.1.0`.
        let err = WasmComponentDispatcher::from_linked_components(
            &consumer_bar,
            &[std::sync::Arc::clone(&disp_a), std::sync::Arc::clone(&disp_b)],
            GuestPoolConfig::default(),
        )
        .expect_err("short-name collision across namespaces must be rejected");
        assert!(
            err.to_string().contains("bar:b/math@0.1.0"),
            "unexpected error: {err}"
        );

        // Version mismatch: consumer importing `foo:a/math@0.1.0` cannot bind to `@0.2.0`.
        let consumer_v1 = encode_wat(
            r#"(component
                (import "foo:a/math@0.1.0" (instance $math
                    (export "calc" (func (param "x" u32) (result u32)))
                ))
                (core func $calc (canon lower (func $math "calc")))
                (core module $m
                    (import "env" "calc" (func $c (param i32) (result i32)))
                    (func (export "run") (param i32) (result i32)
                        (call $c (local.get 0))
                    )
                )
                (core instance $env (export "calc" (func $calc)))
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "run") (param "x" u32) (result u32)
                    (canon lift (core func $i "run"))
                )
            )"#,
        );
        let ver_err = WasmComponentDispatcher::from_linked_components(
            &consumer_v1,
            &[std::sync::Arc::clone(&disp_b)],
            GuestPoolConfig::default(),
        )
        .expect_err("version mismatch @0.1.0 vs @0.2.0 must be rejected");
        assert!(ver_err.to_string().contains("foo:a/math@0.1.0"));

        // Exact fully-qualified match succeeds.
        let linked = WasmComponentDispatcher::from_linked_components(
            &consumer_v1,
            &[disp_a, disp_b],
            GuestPoolConfig::default(),
        )
        .expect("exact fully-qualified match links cleanly");
        let out = linked
            .invoke_typed(None, "run", &[crate::guest::ComponentVal::U32(5)])
            .expect("exact match executes");
        assert_eq!(out, crate::guest::ComponentVal::U32(15));
    }

    #[test]
    fn linked_runtime_digest_folds_provider_code_and_ignores_order() {
        let provider = |iface: &str, delta: u32| {
            encode_wat(&format!(
                r#"(component
                    (core module $m
                        (func (export "calc") (param i32) (result i32)
                            (i32.add (local.get 0) (i32.const {delta}))
                        )
                    )
                    (core instance $i (instantiate $m))
                    (func $calc (param "x" u32) (result u32)
                        (canon lift (core func $i "calc"))
                    )
                    (instance $math (export "calc" (func $calc)))
                    (export "{iface}" (instance $math))
                )"#
            ))
        };
        let consumer = encode_wat(
            r#"(component
                (import "foo:a/math@0.1.0" (instance $math
                    (export "calc" (func (param "x" u32) (result u32)))
                ))
                (core func $calc (canon lower (func $math "calc")))
                (core module $m
                    (import "env" "calc" (func $c (param i32) (result i32)))
                    (func (export "run") (param i32) (result i32)
                        (call $c (local.get 0))
                    )
                )
                (core instance $env (export "calc" (func $calc)))
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "run") (param "x" u32) (result u32)
                    (canon lift (core func $i "run"))
                )
            )"#,
        );
        let load = |bytes: &[u8]| {
            std::sync::Arc::new(
                WasmComponentDispatcher::from_wasm_bytes(bytes, GuestPoolConfig::default())
                    .expect("provider compiles"),
            )
        };
        let a10 = load(&provider("foo:a/math@0.1.0", 10));
        let a11 = load(&provider("foo:a/math@0.1.0", 11));
        let other = load(&provider("foo:z/other@0.1.0", 1));
        let link = |providers: &[std::sync::Arc<WasmComponentDispatcher>]| {
            WasmComponentDispatcher::from_linked_components(&consumer, providers, GuestPoolConfig::default())
                .expect("links")
        };

        let with_a10 = link(&[std::sync::Arc::clone(&a10), std::sync::Arc::clone(&other)]);
        let with_a10_rev = link(&[std::sync::Arc::clone(&other), std::sync::Arc::clone(&a10)]);
        let with_a11 = link(&[std::sync::Arc::clone(&a11), std::sync::Arc::clone(&other)]);

        assert_eq!(with_a10.wasm_bytes(), with_a11.wasm_bytes(), "consumer bytes alone cannot key the cache");
        assert_ne!(with_a10.runtime_digest(), with_a11.runtime_digest());
        assert_ne!(with_a10.module_identity(), with_a11.module_identity());
        assert_eq!(with_a10.runtime_digest(), with_a10_rev.runtime_digest());
        assert_eq!(with_a10.module_identity(), with_a10_rev.module_identity());

        let run = |d: &WasmComponentDispatcher| d.invoke_typed(None, "run", &[crate::guest::ComponentVal::U32(5)]);
        assert_eq!(run(&with_a10).expect("runs"), crate::guest::ComponentVal::U32(15));
        assert_eq!(run(&with_a11).expect("runs"), crate::guest::ComponentVal::U32(16));

        let nested = std::sync::Arc::new(with_a10);
        let wrapper_digest = |inner: &std::sync::Arc<WasmComponentDispatcher>| {
            crate::guest::guest_runtime_digest(inner.module_identity(), &GuestPoolConfig::default(), &[inner.runtime_digest()])
        };
        assert_ne!(wrapper_digest(&nested), wrapper_digest(&std::sync::Arc::new(with_a11)));
    }

    #[test]
    fn linked_components_share_single_caller_fuel_budget() {
        // Provider burns ~20_000 loop iterations per call (enough to exceed a small caller budget
        // on a single invocation, even though provider's own GuestPoolConfig has 10_000_000 fuel).
        let provider_burn = encode_wat(
            r#"(component
                (core module $m
                    (func (export "burn") (param $n i32) (result i32)
                        (local $i i32)
                        (block $done
                            (loop $lp
                                (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
                                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                                (br $lp)
                            )
                        )
                        (local.get $i)
                    )
                )
                (core instance $i (instantiate $m))
                (func $burn (param "n" u32) (result u32)
                    (canon lift (core func $i "burn"))
                )
                (instance $work (export "burn" (func $burn)))
                (export "kayo:test/work@0.1.0" (instance $work))
            )"#,
        );
        let consumer = encode_wat(
            r#"(component
                (import "kayo:test/work@0.1.0" (instance $work
                    (export "burn" (func (param "n" u32) (result u32)))
                ))
                (core func $burn (canon lower (func $work "burn")))
                (core module $m
                    (import "env" "burn" (func $b (param i32) (result i32)))
                    (func (export "run") (param $n i32) (result i32)
                        (i32.add (call $b (local.get $n)) (call $b (local.get $n)))
                    )
                )
                (core instance $env (export "burn" (func $burn)))
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "run") (param "n" u32) (result u32)
                    (canon lift (core func $i "run"))
                )
            )"#,
        );
        let prov = std::sync::Arc::new(
            WasmComponentDispatcher::from_wasm_bytes(&provider_burn, GuestPoolConfig::default())
                .expect("provider compiles"),
        );
        let linked = WasmComponentDispatcher::from_linked_components(
            &consumer,
            &[prov],
            GuestPoolConfig {
                fuel_per_call: 500,
                ..GuestPoolConfig::default()
            },
        )
        .expect("links cleanly");

        let err = linked
            .invoke_typed(None, "run", &[crate::guest::ComponentVal::U32(500)])
            .expect_err("linked provider must draw from caller's 500-fuel budget");
        assert!(
            matches!(err, HookError::GuestResourceExhausted(_)),
            "expected GuestResourceExhausted from shared fuel budget, got: {err:?}"
        );
    }

    #[test]
    fn linked_components_preserve_lossless_val_types_and_canonicalize_nan() {
        // Provider exports `echo-s8(s8) -> s8` and `nan-bits() -> u32` (testing both direct
        // `wasmtime::component::Val` passing of narrow signed ints without widening to s64,
        // and deterministic NaN canonicalization on float arithmetic).
        let provider = encode_wat(
            r#"(component
                (core module $m
                    (func (export "echo_s8") (param i32) (result i32)
                        (local.get 0)
                    )
                    (func (export "nan_bits") (result i32)
                        (i32.reinterpret_f32
                            (f32.add
                                (f32.reinterpret_i32 (i32.const 0x7fc12345))
                                (f32.const 1.0)
                            )
                        )
                    )
                )
                (core instance $i (instantiate $m))
                (func $echo (param "v" s8) (result s8)
                    (canon lift (core func $i "echo_s8"))
                )
                (func $nan (result u32)
                    (canon lift (core func $i "nan_bits"))
                )
                (instance $iface
                    (export "echo-s8" (func $echo))
                    (export "nan-bits" (func $nan))
                )
                (export "kayo:test/types@0.1.0" (instance $iface))
            )"#,
        );
        let consumer = encode_wat(
            r#"(component
                (import "kayo:test/types@0.1.0" (instance $t
                    (export "echo-s8" (func (param "v" s8) (result s8)))
                    (export "nan-bits" (func (result u32)))
                ))
                (core func $echo (canon lower (func $t "echo-s8")))
                (core func $nan (canon lower (func $t "nan-bits")))
                (core module $m
                    (import "env" "echo" (func $e (param i32) (result i32)))
                    (import "env" "nan" (func $n (result i32)))
                    (func (export "check_s8") (result i32)
                        (call $e (i32.const -42))
                    )
                    (func (export "check_nan") (result i32)
                        (call $n)
                    )
                )
                (core instance $env
                    (export "echo" (func $echo))
                    (export "nan" (func $nan))
                )
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "check-s8") (result s32)
                    (canon lift (core func $i "check_s8"))
                )
                (func (export "check-nan") (result u32)
                    (canon lift (core func $i "check_nan"))
                )
            )"#,
        );
        let prov = std::sync::Arc::new(
            WasmComponentDispatcher::from_wasm_bytes(&provider, GuestPoolConfig::default())
                .expect("provider compiles"),
        );
        let linked = WasmComponentDispatcher::from_linked_components(
            &consumer,
            &[prov],
            GuestPoolConfig::default(),
        )
        .expect("links cleanly");

        // Direct `Val::S8` round-trip must NOT trap on S8->S64 widening mismatch!
        let s8_res = linked
            .invoke_typed(None, "check-s8", &[])
            .expect("lossless s8 linked call succeeds");
        assert_eq!(s8_res, crate::guest::ComponentVal::S64(-42));

        // Canonical quiet NaN bit pattern (0x7fc0_0000), stripping non-canonical payload 0x12345.
        let nan_res = linked
            .invoke_typed(None, "check-nan", &[])
            .expect("canonical NaN call succeeds");
        assert_eq!(nan_res, crate::guest::ComponentVal::U32(0x7fc0_0000));
    }
}
