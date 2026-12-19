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
use wasmtime::component::{Component, ComponentExportIndex, Linker, Val};
use wasmtime::{Config, Engine, Store, StoreLimits, StoreLimitsBuilder, Trap};

use crate::HookError;
use crate::guest::{ComponentVal, GuestPoolConfig, WasmBinaryKind, to_wit_kebab};
#[cfg(feature = "wasm-hooks")]
use crate::wasm_guest::WasmGuestDispatcher;

struct ComponentStoreState {
    limits: StoreLimits,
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
    component: Component,
    linker: Linker<ComponentStoreState>,
    config: GuestPoolConfig,
    exports: Vec<ExportedHookFn>,
    wasm_bytes: Vec<u8>,
    active_calls: AtomicU32,
    invocations: AtomicU64,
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

        Ok(Self {
            linker: Linker::new(&engine),
            engine,
            component,
            config,
            exports,
            wasm_bytes: wasm_bytes.to_vec(),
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
                    let provider = find_provider_for_interface(providers, import_name).ok_or_else(|| {
                        HookError::GuestTrap(format!(
                            "unsatisfied component import interface `{import_name}` (only pure kayo hook providers are permitted)"
                        ))
                    })?;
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
                                .func_new(fn_name, move |_store, _ty, params, results| {
                                    let mut cargs = Vec::with_capacity(params.len());
                                    for p in params {
                                        let cv = wasmtime_val_to_component(p)
                                            .map_err(|e| wasmtime::format_err!("{e}"))?;
                                        cargs.push(cv);
                                    }
                                    let ret = prov
                                        .invoke_typed(Some(&iface_owned), &fn_owned, &cargs)
                                        .map_err(|e| wasmtime::format_err!("{e}"))?;
                                    if let Some(slot) = results.first_mut() {
                                        *slot = component_val_to_wasmtime(&ret);
                                    }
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

        Ok(Self {
            engine,
            component,
            linker,
            config,
            exports,
            wasm_bytes: wasm_bytes.to_vec(),
            active_calls: AtomicU32::new(0),
            invocations: AtomicU64::new(0),
        })
    }

    /// Returns the raw `.wasm` component bytes for content-addressed cache keying.
    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        &self.wasm_bytes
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

        let prev_active = self.active_calls.fetch_add(1, Ordering::AcqRel);
        let _guard = ActiveCallGuard {
            counter: &self.active_calls,
        };
        let _strategy = self.config.select_strategy(prev_active)?;
        self.invocations.fetch_add(1, Ordering::Relaxed);

        let limits = StoreLimitsBuilder::new()
            .memory_size(self.config.per_instance_memory_bytes())
            .build();
        let mut store = Store::new(&self.engine, ComponentStoreState { limits });
        store.limiter(|state| &mut state.limits);
        store
            .set_fuel(self.config.fuel_per_call)
            .map_err(|err| HookError::GuestTrap(format!("failed to set component fuel: {err}")))?;

        let instance = self
            .linker
            .instantiate(&mut store, &self.component)
            .map_err(|e| classify_wasmtime_error(&e))?;

        let func = instance.get_func(&mut store, target.index).ok_or_else(|| {
            HookError::GuestTrap(format!(
                "resolved export `{}` missing from instantiated component",
                target.name
            ))
        })?;

        let params: Vec<Val> = args.iter().map(component_val_to_wasmtime).collect();
        let mut results = vec![Val::Bool(false); target.result_count];
        func.call(&mut store, &params, &mut results)
            .map_err(|e| classify_wasmtime_error(&e))?;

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

    fn resolve_export(&self, interface: Option<&str>, func_name: &str) -> Option<&ExportedHookFn> {
        let kebab_fn = to_wit_kebab(func_name);
        if let Some(iface) = interface {
            let kebab_iface = to_wit_kebab(iface);
            if let Some(found) = self.exports.iter().find(|e| {
                e.interface
                    .as_deref()
                    .is_some_and(|exp_iface| interface_matches(exp_iface, iface, &kebab_iface))
                    && (e.name == kebab_fn || e.name == func_name)
            }) {
                return Some(found);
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
/// legacy Core Wasm ABI v1 modules (`wasmi`), auto-detected from the 8-byte binary header.
#[derive(Debug)]
pub enum WasmHookRuntime {
    /// WebAssembly Component Model binary executed via `wasmtime`.
    Component(Box<WasmComponentDispatcher>),
    /// Legacy core WebAssembly Guest Plugin ABI v1 module executed via `wasmi`.
    #[cfg(feature = "wasm-hooks")]
    CoreModule(WasmGuestDispatcher),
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
                    Ok(Self::CoreModule(WasmGuestDispatcher::from_wasm_bytes(
                        bytes, config,
                    )?))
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
    cfg.cranelift_nan_canonicalization(true);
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
) -> Option<&'a Arc<WasmComponentDispatcher>> {
    let short_import = import_name
        .split_once('@')
        .map_or(import_name, |(h, _)| h)
        .rsplit_once('/')
        .map_or(import_name, |(_, t)| t);
    providers.iter().find(|p| {
        p.exports.iter().any(|e| {
            e.interface
                .as_deref()
                .is_some_and(|exp| interface_matches(exp, short_import, short_import))
        })
    })
}

fn interface_matches(exported: &str, raw: &str, kebab: &str) -> bool {
    if exported == raw || exported == kebab {
        return true;
    }
    // Strip optional `@semver` suffix and optional `ns:pkg/` prefix.
    let without_ver = exported.split_once('@').map_or(exported, |(head, _)| head);
    let short = without_ver
        .rsplit_once('/')
        .map_or(without_ver, |(_, tail)| tail);
    short == raw || short == kebab
}

fn classify_wasmtime_error(err: &wasmtime::Error) -> HookError {
    if let Some(trap) = err.downcast_ref::<Trap>() {
        if matches!(trap, Trap::OutOfFuel) {
            return HookError::GuestResourceExhausted("component fuel exhausted".to_owned());
        }
        return HookError::GuestTrap(format!("component trap: {trap}"));
    }
    let msg = err.to_string();
    if msg.contains("out of fuel") || msg.contains("memory") && msg.contains("limit") {
        HookError::GuestResourceExhausted(msg)
    } else {
        HookError::GuestTrap(msg)
    }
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

/// Validates a WIT document string with `wit-parser` (via `wit-component`'s parser).
///
/// # Errors
///
/// Returns [`HookError::InvalidEncoding`] if the WIT document fails parsing or type-checking.
pub fn validate_wit_document(wit_source: &str) -> Result<(), HookError> {
    let mut resolve = wit_parser::Resolve::new();
    let group = wit_parser::UnresolvedPackageGroup::parse("hooks.wit", wit_source)
        .map_err(|(_, err)| HookError::InvalidEncoding(format!("WIT parse error: {err}")))?;
    let _ = resolve
        .push_group(group)
        .map_err(|err| HookError::InvalidEncoding(format!("WIT resolve error: {err}")))?;
    Ok(())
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
/// Returns [`HookError::GuestTrap`] on compilation, instantiation, trap, or fuel exhaustion.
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
/// Returns [`HookError::GuestTrap`] on compilation, instantiation, trap, or fuel exhaustion.
pub fn run_core_wasm_sequence(
    wasm_bytes: &[u8],
    calls: &[(&str, &[CoreWasmVal])],
    fuel: u64,
) -> Result<Vec<CoreWasmVal>, HookError> {
    let mut cfg = Config::new();
    cfg.consume_fuel(true);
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
    let mut store = Store::new(&engine, ());
    store
        .set_fuel(fuel)
        .map_err(|e| HookError::GuestTrap(format!("set fuel: {e}")))?;
    let instance = wasmtime::Instance::new(&mut store, &module, &[])
        .map_err(|e| HookError::GuestTrap(format!("core wasm instantiate: {e}")))?;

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
            .map_err(|e| {
                let msg = e
                    .downcast_ref::<wasmtime::Trap>()
                    .map_or_else(|| format!("{e:#}"), ToString::to_string);
                HookError::GuestTrap(msg)
            })?;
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
}
