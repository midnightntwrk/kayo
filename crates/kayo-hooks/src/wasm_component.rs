//! Pure, deterministic WebAssembly Component Model guest hook dispatcher powered by `wasmtime`.
//!
//! # Purity & Determinism Guardrails
//!
//! - Every component is compiled once with [`WasmProfile::COMPONENT`].
//! - Components MUST declare **zero host imports** (no WASI clocks, RNG, filesystem, or network),
//!   guaranteeing mathematical purity for differential verification (`CoreEval == Native == Symbolic == Lean`).
//! - Every exported and imported function signature is checked at load time; a type that
//!   [`ComponentVal`] cannot represent is refused with [`HookError::Host`].
//! - Linked providers are matched to imports by interface name and checked structurally against
//!   the imported function types at link time.
//! - Each call executes inside a fresh isolated [`wasmtime::Store`] bounded by
//!   [`GuestPoolConfig::fuel_per_call`] and [`GuestPoolConfig::per_instance_memory_bytes`]; the
//!   stores of all calls of one dispatcher, and of linked providers they call, share one
//!   [`GuestPoolConfig::max_memory_bytes`] budget.

use std::fmt;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use wasmtime::component::types::{ComponentFunc, ComponentItem};
use wasmtime::component::{Component, ComponentExportIndex, InstancePre, Linker, Type, Val};
use wasmtime::{Engine, Store};

use crate::HookError;
use crate::guest::{
    COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE, ComponentVal, GUEST_ENGINE_ID,
    GuestAllocationStrategy, GuestPoolConfig, WasmBinaryKind, canonicalize_nan32,
    canonicalize_nan64, guest_module_identity, guest_runtime_digest, to_wit_kebab,
};
#[cfg(feature = "wasm-hooks")]
use crate::wasm_guest::WasmGuestDispatcher;
use crate::tape::{CallOutcome, HookOp, SharedHookTape, TapeCall, TapeMode};
use crate::wasm_limits::{ByteBudget, CallAccount, GuestLimits, classify_wasmtime_error};
use crate::wasm_profile::WasmProfile;

/// Error message emitted inside [`HookError::GuestResourceExhausted`] when a guest store is
/// interrupted by a Wasmtime epoch deadline.
pub const EPOCH_INTERRUPTED_MSG: &str = "guest execution interrupted by epoch deadline";

/// Returns `true` when `err` represents a Wasmtime epoch interruption (`Trap::Interrupt`).
#[must_use]
pub fn is_epoch_interrupted(err: &HookError) -> bool {
    matches!(
        err,
        HookError::GuestResourceExhausted(msg)
            if msg == EPOCH_INTERRUPTED_MSG || msg.contains("interrupt")
    )
}

/// Cloneable, thread-safe handle to a [`WasmComponentDispatcher`]'s Wasmtime epoch counter.
///
/// Calling [`Self::increment_epoch`] interrupts any in-flight guest store created under a
/// [`WasmProfile`] with `epoch_interruption == true` on either the primary pooled engine or
/// the lazily initialized on-demand fallback engine.
#[derive(Clone)]
pub struct WasmEpochHandle {
    primary: Engine,
    fallback: Arc<OnceLock<Engine>>,
}

impl fmt::Debug for WasmEpochHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasmEpochHandle")
            .field("fallback_initialized", &self.fallback.get().is_some())
            .finish_non_exhaustive()
    }
}

impl WasmEpochHandle {
    /// Advances the backing Wasmtime engine epoch counters by one, interrupting any active
    /// guest store whose epoch deadline has been reached.
    pub fn increment_epoch(&self) {
        self.primary.increment_epoch();
        if let Some(fallback) = self.fallback.get() {
            fallback.increment_epoch();
        }
    }
}

fn classify_component_error(err: &wasmtime::Error) -> HookError {
    if err.chain().any(|cause| {
        matches!(
            cause.downcast_ref::<wasmtime::Trap>(),
            Some(wasmtime::Trap::Interrupt)
        ) || cause.to_string() == EPOCH_INTERRUPTED_MSG
    }) {
        return HookError::GuestResourceExhausted(EPOCH_INTERRUPTED_MSG.to_owned());
    }
    classify_wasmtime_error(err)
}

struct ComponentLimits {
    inner: GuestLimits,
    pooled_table_cap: Option<usize>,
}

impl wasmtime::ResourceLimiter for ComponentLimits {
    fn memory_growing(
        &mut self,
        current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        self.inner.memory_growing(current, desired, maximum)
    }

    fn table_growing(
        &mut self,
        current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        let effective_max = if self.pooled_table_cap.is_some() && maximum == self.pooled_table_cap {
            None
        } else {
            maximum
        };
        self.inner.table_growing(current, desired, effective_max)
    }

    fn memory_grow_failed(&mut self, err: wasmtime::Error) -> wasmtime::Result<()> {
        self.inner.memory_grow_failed(err)
    }

    fn table_grow_failed(&mut self, err: wasmtime::Error) -> wasmtime::Result<()> {
        self.inner.table_grow_failed(err)
    }

    fn instances(&self) -> usize {
        self.inner.instances()
    }

    fn tables(&self) -> usize {
        self.inner.tables()
    }

    fn memories(&self) -> usize {
        self.inner.memories()
    }
}

struct ComponentStoreState {
    limits: ComponentLimits,
    requested_max_memory: usize,
}

struct ActiveCallGuard<'a> {
    counter: &'a AtomicU32,
}

impl Drop for ActiveCallGuard<'_> {
    fn drop(&mut self) {
        self.counter.fetch_sub(1, Ordering::AcqRel);
    }
}

/// One compiled allocation tier: an engine, the component pre-instantiated against it, and
/// export indices bound to that tier's compiled [`Component`].
struct ComponentTier {
    engine: Engine,
    instance_pre: InstancePre<ComponentStoreState>,
    export_indices: Vec<ComponentExportIndex>,
    pooled_table_cap: Option<usize>,
}

#[derive(Clone)]
struct ExportedHookFn {
    interface: Option<String>,
    name: String,
    params: Vec<Type>,
    results: Vec<Type>,
}

impl ExportedHookFn {
    fn new(interface: Option<String>, name: &str, ty: &ComponentFunc) -> Self {
        Self {
            interface,
            name: name.to_owned(),
            params: ty.params().map(|(_, param)| param).collect(),
            results: ty.results().collect(),
        }
    }

    fn label(&self) -> String {
        self.interface.as_ref().map_or_else(
            || self.name.clone(),
            |iface| format!("{iface}#{}", self.name),
        )
    }
}

fn encode_params(target: &ExportedHookFn, args: &[ComponentVal]) -> Result<Vec<Val>, HookError> {
    if args.len() != target.params.len() {
        return Err(HookError::DomainError(format!(
            "`{}` expects {} arguments, got {}",
            target.label(),
            target.params.len(),
            args.len()
        )));
    }
    args.iter()
        .zip(&target.params)
        .map(|(arg, ty)| component_val_to_wasmtime(arg, ty))
        .collect()
}

fn unique_item<T>(mut matches: impl Iterator<Item = T>) -> Option<T> {
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}

/// Pure, fuel-metered WebAssembly Component Model hook dispatcher powered by `wasmtime`.
///
/// Supports dynamic typed invocation of any exported WIT function (top-level or inside an
/// exported interface instance) without host-side proc-macro code generation.
pub struct WasmComponentDispatcher {
    primary: Arc<ComponentTier>,
    primary_is_pooled: bool,
    on_demand: Arc<OnceLock<Result<ComponentTier, HookError>>>,
    on_demand_engine: Arc<OnceLock<Engine>>,
    profile: WasmProfile,
    providers: Option<Arc<[Arc<Self>]>>,
    config: GuestPoolConfig,
    exports: Arc<[ExportedHookFn]>,
    wasm_bytes: Arc<[u8]>,
    module_identity: [u8; 32],
    runtime_digest: [u8; 32],
    memory_pool: Arc<ByteBudget>,
    active_calls: Arc<AtomicU32>,
    invocations: AtomicU64,
    tape: SharedHookTape,
}

fn pre_instantiate(
    linker: &Linker<ComponentStoreState>,
    component: &Component,
) -> Result<InstancePre<ComponentStoreState>, HookError> {
    linker
        .instantiate_pre(component)
        .map_err(|err| HookError::Host(format!("failed to pre-instantiate component: {err}")))
}

fn validate_component_bytes(wasm_bytes: &[u8], profile: WasmProfile) -> Result<(), HookError> {
    if !profile.component_model() {
        return Err(HookError::Host(
            "WasmComponentDispatcher requires a WasmProfile with component_model enabled"
                .to_owned(),
        ));
    }
    if WasmBinaryKind::detect(wasm_bytes) != Some(WasmBinaryKind::Component) {
        return Err(HookError::Host(
            "wasm bytes do not carry a WebAssembly Component Model header".to_owned(),
        ));
    }
    wasmparser::Validator::new_with_features(profile.wasm_features())
        .validate_all(wasm_bytes)
        .map_err(|err| HookError::Host(format!("invalid wasm component: {err}")))?;
    Ok(())
}

#[cfg(all(feature = "pooling-allocator", not(target_family = "wasm")))]
const POOLED_TABLE_ELEMENTS: usize = crate::guest::DEFAULT_MAX_TABLE_ELEMENTS + 1;

/// Pooling-allocator engine whose slots mirror component [`GuestLimits`], using copy-on-write
/// memory initialization and Linux `pagemap_scan` with resident warm memory/table floors.
#[cfg(all(feature = "pooling-allocator", not(target_family = "wasm")))]
fn build_pooling_component_engine(
    profile: WasmProfile,
    config: &GuestPoolConfig,
) -> Result<Engine, HookError> {
    use crate::guest::{
        DEFAULT_MAX_COMPONENT_INSTANCES, DEFAULT_MAX_MEMORIES, DEFAULT_MAX_TABLES, WASM_PAGE_BYTES,
    };

    let memory_bytes = config.per_instance_memory_bytes();
    let instances = config.max_instances;
    let core_instances_per_component =
        u32::try_from(DEFAULT_MAX_COMPONENT_INSTANCES).unwrap_or(u32::MAX);
    let memories_per_component = u32::try_from(DEFAULT_MAX_MEMORIES).unwrap_or(u32::MAX);
    let tables_per_component = u32::try_from(DEFAULT_MAX_TABLES).unwrap_or(u32::MAX);
    let keep_resident = memory_bytes.min(WASM_PAGE_BYTES);

    let mut pool = wasmtime::PoolingAllocationConfig::default();
    pool.total_component_instances(instances)
        .total_core_instances(instances.saturating_mul(core_instances_per_component))
        .max_core_instances_per_component(core_instances_per_component)
        .total_memories(instances.saturating_mul(memories_per_component))
        .max_memories_per_component(memories_per_component)
        .max_memories_per_module(memories_per_component)
        .total_tables(instances.saturating_mul(tables_per_component))
        .max_tables_per_component(tables_per_component)
        .max_tables_per_module(tables_per_component)
        .table_elements(POOLED_TABLE_ELEMENTS)
        .max_memory_size(memory_bytes)
        .pagemap_scan(wasmtime::Enabled::Auto)
        .linear_memory_keep_resident(keep_resident)
        .table_keep_resident(WASM_PAGE_BYTES);

    let mut cfg = profile.wasmtime_config()?;
    cfg.memory_init_cow(true);
    cfg.memory_reservation(u64::try_from(memory_bytes).unwrap_or(u64::MAX));
    cfg.allocation_strategy(pool);
    crate::wasm_profile::engine_from_config(&cfg)
}

fn build_primary_engine(
    profile: WasmProfile,
    config: &GuestPoolConfig,
) -> Result<(Engine, Option<usize>), HookError> {
    #[cfg(all(feature = "pooling-allocator", not(target_family = "wasm")))]
    if config.max_instances > 0 {
        return Ok((
            build_pooling_component_engine(profile, config)?,
            Some(POOLED_TABLE_ELEMENTS),
        ));
    }
    let _ = config;
    Ok((profile.engine()?, None))
}

fn compile_component_tier(
    engine: Engine,
    wasm_bytes: &[u8],
    providers: Option<&[Arc<WasmComponentDispatcher>]>,
    pooled_table_cap: Option<usize>,
) -> Result<(ComponentTier, Vec<ExportedHookFn>), HookError> {
    let component = Component::from_binary(&engine, wasm_bytes)
        .map_err(|err| HookError::Host(format!("invalid wasm component: {err}")))?;
    let mut linker = Linker::<ComponentStoreState>::new(&engine);
    let comp_ty = component.component_type();
    match providers {
        None => {
            if let Some((import_name, _)) = comp_ty.imports(&engine).next() {
                return Err(HookError::Host(format!(
                    "pure kayo hook component must not declare host imports (found `{import_name}`)"
                )));
            }
        }
        Some(providers) => {
            for (import_name, item) in comp_ty.imports(&engine) {
                let ComponentItem::ComponentInstance(inst_ty) = item.ty else {
                    return Err(HookError::Host(format!(
                        "unsupported top-level component import `{import_name}` (expected pure hook interface)"
                    )));
                };
                let provider = find_provider_for_interface(providers, import_name)?;
                let mut inst_linker = linker.instance(import_name).map_err(|err| {
                    HookError::Host(format!(
                        "failed to define linked interface `{import_name}`: {err}"
                    ))
                })?;
                for (fn_name, fn_item) in inst_ty.exports(&engine) {
                    let import_ty = match fn_item.ty {
                        ComponentItem::ComponentFunc(import_ty) => import_ty,
                        ComponentItem::Type(_) => continue,
                        _ => {
                            return Err(HookError::Host(format!(
                                "unsupported non-function import `{import_name}#{fn_name}`"
                            )));
                        }
                    };
                    check_provider_signature(provider, import_name, fn_name, &import_ty)?;
                    let prov = Arc::clone(provider);
                    let iface_owned = import_name.to_owned();
                    let fn_owned = fn_name.to_owned();
                    inst_linker
                        .func_new(fn_name, move |mut store, _ty, params, results| {
                            let account = Arc::clone(store.data().limits.inner.account());
                            let requested_max_memory = store.data().requested_max_memory;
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
                                    account,
                                    requested_max_memory,
                                )
                                .map_err(wasmtime::Error::new)?;
                            store
                                .set_fuel(remaining)
                                .map_err(|e| wasmtime::format_err!("{e}"))?;
                            Ok(())
                        })
                        .map_err(|err| {
                            HookError::Host(format!(
                                "failed to link `{import_name}#{fn_name}`: {err}"
                            ))
                        })?;
                }
            }
        }
    }

    let (exports, export_indices) = index_component_exports(&engine, &component)?;
    let instance_pre = pre_instantiate(&linker, &component)?;
    Ok((
        ComponentTier {
            engine,
            instance_pre,
            export_indices,
            pooled_table_cap,
        },
        exports,
    ))
}

/// Returns the first type inside `ty` that [`ComponentVal`] cannot represent.
fn unsupported_type(ty: &Type) -> Option<String> {
    match ty {
        Type::Bool
        | Type::S8
        | Type::U8
        | Type::S16
        | Type::U16
        | Type::S32
        | Type::U32
        | Type::S64
        | Type::U64
        | Type::Float32
        | Type::Float64
        | Type::Char
        | Type::String
        | Type::Enum(_) => None,
        Type::List(list) => unsupported_type(&list.ty()),
        Type::Record(record) => record.fields().find_map(|field| unsupported_type(&field.ty)),
        Type::Tuple(tuple) => tuple.types().find_map(|item| unsupported_type(&item)),
        Type::Variant(variant) => variant
            .cases()
            .find_map(|case| case.ty.as_ref().and_then(unsupported_type)),
        Type::Option(option) => unsupported_type(&option.ty()),
        Type::Result(result) => result
            .ok()
            .as_ref()
            .and_then(unsupported_type)
            .or_else(|| result.err().as_ref().and_then(unsupported_type)),
        other => Some(format!("{other:?}")),
    }
}

/// Refuses a function signature that mentions a type [`ComponentVal`] cannot represent
/// (`flags`, `own`, `borrow`, maps, and async types).
fn check_supported_signature(
    label: &str,
    params: &[Type],
    results: &[Type],
) -> Result<(), HookError> {
    match params.iter().chain(results).find_map(unsupported_type) {
        Some(ty) => Err(HookError::Host(format!(
            "component function `{label}` uses unsupported WIT type {ty}"
        ))),
        None => Ok(()),
    }
}

fn same_optional_type(a: Option<Type>, b: Option<Type>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => same_type(&a, &b),
        _ => false,
    }
}

/// Structural equality of two WIT value types that may come from different components.
fn same_type(a: &Type, b: &Type) -> bool {
    match (a, b) {
        (Type::Bool, Type::Bool)
        | (Type::S8, Type::S8)
        | (Type::U8, Type::U8)
        | (Type::S16, Type::S16)
        | (Type::U16, Type::U16)
        | (Type::S32, Type::S32)
        | (Type::U32, Type::U32)
        | (Type::S64, Type::S64)
        | (Type::U64, Type::U64)
        | (Type::Float32, Type::Float32)
        | (Type::Float64, Type::Float64)
        | (Type::Char, Type::Char)
        | (Type::String, Type::String) => true,
        (Type::List(x), Type::List(y)) => same_type(&x.ty(), &y.ty()),
        (Type::Option(x), Type::Option(y)) => same_type(&x.ty(), &y.ty()),
        (Type::Result(x), Type::Result(y)) => {
            same_optional_type(x.ok(), y.ok()) && same_optional_type(x.err(), y.err())
        }
        (Type::Enum(x), Type::Enum(y)) => x.names().eq(y.names()),
        (Type::Tuple(x), Type::Tuple(y)) => same_types(x.types(), y.types()),
        (Type::Record(x), Type::Record(y)) => {
            let xs: Vec<_> = x.fields().collect();
            let ys: Vec<_> = y.fields().collect();
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(&ys)
                    .all(|(f, g)| f.name == g.name && same_type(&f.ty, &g.ty))
        }
        (Type::Variant(x), Type::Variant(y)) => {
            let xs: Vec<_> = x.cases().collect();
            let ys: Vec<_> = y.cases().collect();
            xs.len() == ys.len()
                && xs.into_iter().zip(ys).all(|(c, d)| {
                    c.name == d.name && same_optional_type(c.ty, d.ty)
                })
        }
        _ => false,
    }
}

fn same_types(a: impl IntoIterator<Item = Type>, b: impl IntoIterator<Item = Type>) -> bool {
    let a: Vec<Type> = a.into_iter().collect();
    let b: Vec<Type> = b.into_iter().collect();
    a.len() == b.len() && a.iter().zip(&b).all(|(x, y)| same_type(x, y))
}

/// Checks that `provider` exports `import_name#fn_name` with exactly the imported signature.
fn check_provider_signature(
    provider: &WasmComponentDispatcher,
    import_name: &str,
    fn_name: &str,
    import_ty: &ComponentFunc,
) -> Result<(), HookError> {
    let label = format!("{import_name}#{fn_name}");
    let export = unique_item(
        provider
            .exports
            .iter()
            .filter(|e| e.interface.as_deref() == Some(import_name) && e.name == fn_name),
    )
    .ok_or_else(|| HookError::Host(format!("linked provider does not export `{label}`")))?;
    let params: Vec<Type> = import_ty.params().map(|(_, ty)| ty).collect();
    let results: Vec<Type> = import_ty.results().collect();
    check_supported_signature(&label, &params, &results)?;
    if !same_types(params, export.params.iter().cloned())
        || !same_types(results, export.results.iter().cloned())
    {
        return Err(HookError::Host(format!(
            "linked provider signature of `{label}` does not match the import"
        )));
    }
    Ok(())
}

impl fmt::Debug for WasmComponentDispatcher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasmComponentDispatcher")
            .field("config", &self.config)
            .field("primary_is_pooled", &self.primary_is_pooled)
            .field("on_demand_compiled", &self.on_demand.get().is_some())
            .field("export_count", &self.exports.len())
            .field("active_calls", &self.active_calls.load(Ordering::Relaxed))
            .field("invocations", &self.invocations.load(Ordering::Relaxed))
            .field("tape_mode", &self.tape.mode())
            .finish_non_exhaustive()
    }
}

impl WasmComponentDispatcher {
    /// Compiles and validates a pure WebAssembly Component from raw `.wasm` bytes.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `config` is invalid, or [`HookError::Host`] if
    /// `wasm_bytes` is not a valid WebAssembly Component, declares any host imports, or exports a
    /// function whose signature uses a type [`ComponentVal`] cannot represent.
    pub fn from_wasm_bytes(wasm_bytes: &[u8], config: GuestPoolConfig) -> Result<Self, HookError> {
        Self::from_wasm_bytes_with_profile(wasm_bytes, WasmProfile::COMPONENT, config)
    }

    /// Compiles and validates a pure WebAssembly Component from raw `.wasm` bytes using an
    /// explicit [`WasmProfile`] (for example [`WasmProfile::IDE_COMPONENT`], which enables Wasm
    /// 3.0 exception handling and Wasmtime epoch interruption).
    ///
    /// The profile's canonical [`WasmProfile::describe`] string is folded into
    /// [`Self::module_identity`].
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `pool` is invalid, or [`HookError::Host`] if
    /// `profile` does not enable the Component Model, `bytes` fails `wasmparser` validation under
    /// `profile.wasm_features()`, declares any host imports, or exports an unsupported WIT type.
    pub fn from_wasm_bytes_with_profile(
        bytes: &[u8],
        profile: WasmProfile,
        pool: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        pool.validate()?;
        validate_component_bytes(bytes, profile)?;
        let (engine, pooled_table_cap) = build_primary_engine(profile, &pool)?;
        let primary_is_pooled = pooled_table_cap.is_some();
        let (primary, exports) = compile_component_tier(engine, bytes, None, pooled_table_cap)?;
        let profile_desc = profile.describe();
        let module_identity = guest_module_identity(COMPONENT_ENGINE_ID, &profile_desc, &[bytes]);
        Ok(Self {
            primary: Arc::new(primary),
            primary_is_pooled,
            on_demand: Arc::new(OnceLock::new()),
            on_demand_engine: Arc::new(OnceLock::new()),
            profile,
            providers: None,
            config: pool,
            exports: Arc::from(exports),
            wasm_bytes: Arc::from(bytes),
            module_identity,
            runtime_digest: guest_runtime_digest(module_identity, &pool, &[]),
            memory_pool: Arc::new(ByteBudget::new(pool.max_memory_bytes)),
            active_calls: Arc::new(AtomicU32::new(0)),
            invocations: AtomicU64::new(0),
            tape: SharedHookTape::default(),
        })
    }

    /// Returns the [`WasmProfile`] used to compile and execute this component.
    #[must_use]
    pub const fn profile(&self) -> WasmProfile {
        self.profile
    }

    /// Returns whether the pooled tier runs on a Wasmtime pooling allocator.
    #[must_use]
    pub const fn uses_pooling_allocator(&self) -> bool {
        self.primary_is_pooled
    }

    /// Returns whether the lazily compiled on-demand fallback tier has been built.
    #[must_use]
    pub fn on_demand_tier_compiled(&self) -> bool {
        self.on_demand.get().is_some()
    }

    fn tier(
        &self,
        strategy: GuestAllocationStrategy,
        requested_max_memory: usize,
    ) -> Result<&ComponentTier, HookError> {
        let per_instance = self.config.per_instance_memory_bytes();
        let exceeds_pooled_memory = requested_max_memory > per_instance;
        if self.primary_is_pooled && exceeds_pooled_memory && !self.config.fallback_to_ondemand {
            return Err(HookError::GuestResourceExhausted(format!(
                "requested call memory ({requested_max_memory} bytes) exceeds pooled per-instance limit ({per_instance} bytes) with on-demand fallback disabled"
            )));
        }
        let needs_on_demand =
            strategy == GuestAllocationStrategy::OnDemandFallback || exceeds_pooled_memory;
        if !self.primary_is_pooled || !needs_on_demand {
            return Ok(&self.primary);
        }
        self.on_demand
            .get_or_init(|| {
                let engine = self.profile.engine()?;
                let (tier, _exports) = compile_component_tier(
                    engine.clone(),
                    &self.wasm_bytes,
                    self.providers.as_deref(),
                    None,
                )?;
                let _ = self.on_demand_engine.set(engine);
                Ok(tier)
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    /// Advances the backing engine epoch counters by one, interrupting any active store created
    /// under a profile with `epoch_interruption == true`.
    pub fn increment_epoch(&self) {
        self.primary.engine.increment_epoch();
        if let Some(fallback) = self.on_demand_engine.get() {
            fallback.increment_epoch();
        }
    }

    /// Returns a cloneable, thread-safe [`WasmEpochHandle`] that another thread may use to
    /// interrupt in-flight guest calls on this dispatcher.
    #[must_use]
    pub fn epoch_handle(&self) -> WasmEpochHandle {
        WasmEpochHandle {
            primary: self.primary.engine.clone(),
            fallback: Arc::clone(&self.on_demand_engine),
        }
    }

    /// Compiles a WebAssembly Component whose imported WIT interfaces are satisfied exclusively
    /// by pure provider [`WasmComponentDispatcher`] instances (strictly rejecting WASI or any
    /// unsatisfied host import).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `config` is invalid, or [`HookError::Host`] if
    /// `wasm_bytes` is invalid, has an unsatisfied import, imports a function whose provider
    /// signature differs structurally, uses a type [`ComponentVal`] cannot represent, or exports
    /// no callable WIT functions.
    ///
    /// A linked provider runs in its own store, but its linear memory is charged to the calling
    /// store's per-call and pool-wide budgets.
    pub fn from_linked_components(
        wasm_bytes: &[u8],
        providers: &[Arc<Self>],
        config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        config.validate()?;
        let profile = WasmProfile::COMPONENT;
        validate_component_bytes(wasm_bytes, profile)?;
        let (engine, pooled_table_cap) = build_primary_engine(profile, &config)?;
        let primary_is_pooled = pooled_table_cap.is_some();
        let (primary, exports) =
            compile_component_tier(engine, wasm_bytes, Some(providers), pooled_table_cap)?;

        let mut provider_ids: Vec<[u8; 32]> = providers.iter().map(|p| p.module_identity).collect();
        provider_ids.sort_unstable();
        let mut identity_parts: Vec<&[u8]> = Vec::with_capacity(1 + provider_ids.len());
        identity_parts.push(wasm_bytes);
        identity_parts.extend(provider_ids.iter().map(<[u8; 32]>::as_slice));
        let module_identity =
            guest_module_identity(COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE, &identity_parts);
        let provider_digests: Vec<[u8; 32]> = providers.iter().map(|p| p.runtime_digest).collect();

        Ok(Self {
            primary: Arc::new(primary),
            primary_is_pooled,
            on_demand: Arc::new(OnceLock::new()),
            on_demand_engine: Arc::new(OnceLock::new()),
            profile,
            providers: Some(Arc::from(providers)),
            config,
            exports: Arc::from(exports),
            wasm_bytes: Arc::from(wasm_bytes),
            module_identity,
            runtime_digest: guest_runtime_digest(module_identity, &config, &provider_digests),
            memory_pool: Arc::new(ByteBudget::new(config.max_memory_bytes)),
            active_calls: Arc::new(AtomicU32::new(0)),
            invocations: AtomicU64::new(0),
            tape: SharedHookTape::default(),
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
    /// Returns [`HookError::Host`] if reading or validating the component fails, or
    /// [`HookError::DomainError`] if `config` is invalid.
    pub fn from_wasm_file(
        path: impl AsRef<Path>,
        config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        let bytes = fs::read(path.as_ref()).map_err(|err| {
            HookError::Host(format!(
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

    /// Replaces the hook tape with an empty recorder for `mode`.
    pub fn set_tape_mode(&mut self, mode: TapeMode) {
        self.tape = SharedHookTape::new(mode);
    }

    /// Returns this dispatcher recording [`Self::invoke_typed`] calls under `mode`.
    #[must_use]
    pub fn with_tape_mode(mut self, mode: TapeMode) -> Self {
        self.set_tape_mode(mode);
        self
    }

    /// Replaces the hook tape.
    pub fn set_hook_tape(&mut self, tape: SharedHookTape) {
        self.tape = tape;
    }

    /// Returns a lightweight clone sharing the compiled tiers, exports, providers, module bytes,
    /// and pool limits with `self`, but bound to `tape`.
    #[must_use]
    pub fn clone_with_hook_tape(&self, tape: SharedHookTape) -> Self {
        Self {
            primary: Arc::clone(&self.primary),
            primary_is_pooled: self.primary_is_pooled,
            on_demand: Arc::clone(&self.on_demand),
            on_demand_engine: Arc::clone(&self.on_demand_engine),
            profile: self.profile,
            providers: self.providers.as_ref().map(Arc::clone),
            config: self.config,
            exports: Arc::clone(&self.exports),
            wasm_bytes: Arc::clone(&self.wasm_bytes),
            module_identity: self.module_identity,
            runtime_digest: self.runtime_digest,
            memory_pool: Arc::clone(&self.memory_pool),
            active_calls: Arc::clone(&self.active_calls),
            invocations: AtomicU64::new(0),
            tape,
        }
    }

    /// Borrows the hook tape of this dispatcher.
    #[must_use]
    pub const fn hook_tape(&self) -> &SharedHookTape {
        &self.tape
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
    /// An explicitly requested interface must export the function; lookup never falls back to a
    /// top-level export or to another interface.
    ///
    /// Arguments and results are converted against the export's WIT parameter and result types:
    /// `list<u8>` is always [`ComponentVal::Bytes`] (including the empty list), an absent
    /// `result` payload is [`ComponentVal::Unit`], `s8`/`s16`/`s32`/`s64` are
    /// [`ComponentVal::S64`] range-checked against the WIT width, `char` is a one-scalar
    /// [`ComponentVal::String`], and `f32`/`f64` NaNs are canonicalized in both directions.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::UnknownHook`] if no matching export exists,
    /// [`HookError::DomainError`] if an argument does not fit its WIT parameter type,
    /// [`HookError::GuestResourceExhausted`] if fuel/memory/pool limits are exceeded,
    /// [`HookError::GuestTrap`] if the component traps or returns an unsupported WIT value,
    /// [`HookError::AckermannViolation`] if the hook tape rejects the call, or
    /// [`HookError::Host`] if the host fails around the call.
    ///
    /// A recording dispatcher records every call that reaches the guest boundary, including one
    /// that fails, as a [`TapeCall`] before returning. A call refused for an unknown export or an
    /// argument that does not fit its WIT type is not recorded. The recorded arguments are the
    /// values the guest received, decoded from their WIT types, so every accepted spelling of one
    /// argument list is recorded alike. A replaying dispatcher returns the recorded outcome
    /// without running the guest, or [`HookError::Host`] on a [`crate::tape::TapeMismatch`].
    pub fn invoke_typed(
        &self,
        interface: Option<&str>,
        func_name: &str,
        args: &[ComponentVal],
    ) -> Result<ComponentVal, HookError> {
        let (export_pos, target) = self.resolve_or_unknown(interface, func_name)?;
        let params = encode_params(target, args)?;
        if !self.tape.is_recording() && !self.tape.is_replaying() {
            return self.run_typed(export_pos, target, &params).0;
        }
        let op = self.hook_op(export_pos, target);
        let received = params
            .iter()
            .zip(&target.params)
            .map(|(value, ty)| wasmtime_val_to_component(value, ty))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(recorded) = self.tape.replay_next(self.module_identity, &op, &received) {
            return recorded?.into_result();
        }
        let (result, fuel_used) = self.run_typed(export_pos, target, &params);
        self.tape.record_call(TapeCall {
            module_digest: self.module_identity,
            op,
            args: received,
            outcome: CallOutcome::from(result.clone()),
            fuel_used,
        })?;
        result
    }

    /// Invokes a function exported from `iface` with explicit per-call `fuel` and
    /// `max_memory_bytes` ceilings.
    ///
    /// Supports every WIT value type representable by [`ComponentVal`] (including nested records,
    /// lists, tuples, options, and results such as `kayo:ide-provider@0.1.0/provider`). Fuel
    /// exhaustion, linear-memory limit violations, and epoch interruptions all surface as
    /// [`HookError::GuestResourceExhausted`] (with [`is_epoch_interrupted`] distinguishing epoch
    /// cancellation).
    ///
    /// # Errors
    ///
    /// Returns [`HookError::UnknownHook`] if `iface#func` is not exported,
    /// [`HookError::DomainError`] if `args` do not match the WIT parameter signature,
    /// [`HookError::GuestResourceExhausted`] on fuel, memory, pool, or epoch-interrupt limits,
    /// [`HookError::GuestTrap`] if the guest traps, or [`HookError::Host`] on host failure.
    pub fn call_interface_func(
        &self,
        iface: &str,
        func: &str,
        args: &[ComponentVal],
        fuel: u64,
        max_memory_bytes: usize,
    ) -> Result<ComponentVal, HookError> {
        self.call_interface_func_cancellable(iface, func, args, fuel, max_memory_bytes, None)
    }

    /// Invokes a function exported from `iface` with explicit per-call `fuel`, `max_memory_bytes`,
    /// and an optional per-call `cancel_flag`.
    ///
    /// When `cancel_flag` is `Some(flag)` and [`WasmProfile::epoch_interruption`] is enabled, the
    /// store's epoch deadline callback checks `flag` on every engine epoch tick: if `flag` is set,
    /// the call aborts with [`EPOCH_INTERRUPTED_MSG`]; otherwise the deadline advances so
    /// cancelling an unrelated concurrent call on the same shared [`Engine`] never aborts this
    /// call.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::UnknownHook`] if `iface#func` is not exported,
    /// [`HookError::DomainError`] if `args` do not match the WIT parameter signature,
    /// [`HookError::GuestResourceExhausted`] on fuel, memory, pool, or epoch-interrupt limits,
    /// [`HookError::GuestTrap`] if the guest traps, or [`HookError::Host`] on host failure.
    pub fn call_interface_func_cancellable(
        &self,
        iface: &str,
        func: &str,
        args: &[ComponentVal],
        fuel: u64,
        max_memory_bytes: usize,
        cancel_flag: Option<Arc<AtomicBool>>,
    ) -> Result<ComponentVal, HookError> {
        let (export_pos, target) = self.resolve_or_unknown(Some(iface), func)?;
        let params = encode_params(target, args)?;
        let mut results = vec![Val::Bool(false); target.results.len()];
        let mut remaining_fuel = fuel;
        let account = CallAccount::new(max_memory_bytes, Arc::clone(&self.memory_pool));
        self.invoke_resolved(
            export_pos,
            target,
            &params,
            &mut results,
            &mut remaining_fuel,
            account,
            max_memory_bytes,
            cancel_flag,
        )?;
        let values = results
            .iter()
            .zip(&target.results)
            .map(|(value, ty)| wasmtime_val_to_component(value, ty))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(match <[ComponentVal; 1]>::try_from(values) {
            Ok([single]) => single,
            Err(values) if values.is_empty() => ComponentVal::Unit,
            Err(values) => ComponentVal::Tuple(values),
        })
    }

    fn hook_op(&self, export_pos: usize, target: &ExportedHookFn) -> HookOp {
        let _ = self;
        HookOp::Export {
            fn_id: u32::try_from(export_pos).unwrap_or(u32::MAX),
            interface: target.interface.clone(),
            name: target.name.clone(),
        }
    }

    /// Runs `target` without the hook tape and returns its result and the fuel it used.
    fn run_typed(
        &self,
        export_pos: usize,
        target: &ExportedHookFn,
        params: &[Val],
    ) -> (Result<ComponentVal, HookError>, u64) {
        let mut results = vec![Val::Bool(false); target.results.len()];
        let mut fuel = self.config.fuel_per_call;
        let requested_max_memory = self.config.per_instance_memory_bytes();
        let called = self.invoke_resolved(
            export_pos,
            target,
            params,
            &mut results,
            &mut fuel,
            self.new_call_account(),
            requested_max_memory,
            None,
        );
        let result = called.and_then(|()| {
            let values = results
                .iter()
                .zip(&target.results)
                .map(|(value, ty)| wasmtime_val_to_component(value, ty))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(match <[ComponentVal; 1]>::try_from(values) {
                Ok([single]) => single,
                Err(values) if values.is_empty() => ComponentVal::Unit,
                Err(values) => ComponentVal::Tuple(values),
            })
        });
        (result, self.config.fuel_per_call.saturating_sub(fuel))
    }

    /// Runs a recorded call in a fresh store without the hook tape.
    pub(crate) fn rerun(&self, call: &TapeCall) -> CallOutcome {
        let run = || {
            let (export_pos, target) = self
                .exports
                .iter()
                .enumerate()
                .find(|&(pos, export)| self.hook_op(pos, export) == call.op)
                .ok_or_else(|| HookError::UnknownHook(call.op.to_string()))?;
            self.run_typed(export_pos, target, &encode_params(target, &call.args)?)
                .0
        };
        run().into()
    }

    fn resolve_or_unknown(
        &self,
        interface: Option<&str>,
        func_name: &str,
    ) -> Result<(usize, &ExportedHookFn), HookError> {
        self.resolve_export(interface, func_name).ok_or_else(|| {
            HookError::UnknownHook(interface.map_or_else(
                || func_name.to_owned(),
                |iface| format!("{iface}::{func_name}"),
            ))
        })
    }

    /// Invokes an exported WIT function directly on `wasmtime::component::Val` slices using the
    /// supplied `fuel_budget` and memory `account`, returning the remaining fuel after the call.
    ///
    /// Used by linked-component trampolines so cross-component calls share the caller's single
    /// fuel budget, charge the caller's memory `account`, and avoid lossy `ComponentVal`
    /// round-trips.
    #[expect(
        clippy::too_many_arguments,
        reason = "internal trampoline forwards caller fuel, account, and memory ceiling directly"
    )]
    fn invoke_raw_with_fuel(
        &self,
        interface: Option<&str>,
        func_name: &str,
        params: &[Val],
        results: &mut [Val],
        fuel_budget: u64,
        account: Arc<CallAccount>,
        requested_max_memory: usize,
    ) -> Result<u64, HookError> {
        let (export_pos, target) = self.resolve_or_unknown(interface, func_name)?;
        let params: Vec<Val> = params
            .iter()
            .cloned()
            .map(|mut param| {
                canonicalize_val_nans(&mut param);
                param
            })
            .collect();
        let mut fuel = fuel_budget;
        self.invoke_resolved(
            export_pos,
            target,
            &params,
            results,
            &mut fuel,
            account,
            requested_max_memory,
            None,
        )?;
        results.iter_mut().for_each(canonicalize_val_nans);
        Ok(fuel)
    }

    /// A fresh per-call memory account drawing from this dispatcher's pool budget.
    fn new_call_account(&self) -> Arc<CallAccount> {
        CallAccount::new(
            self.config.per_instance_memory_bytes(),
            Arc::clone(&self.memory_pool),
        )
    }

    /// Bytes of linear memory currently held by live stores charged to this dispatcher's pool.
    #[cfg(test)]
    fn pool_memory_in_use(&self) -> usize {
        self.memory_pool.used()
    }

    /// Runs `target` in a fresh store with a budget of `fuel`, which is left at the unspent
    /// amount whether or not the call succeeds.
    #[expect(
        clippy::too_many_arguments,
        reason = "internal dispatch helper carries export position, target metadata, fuel, memory budget, and cancellation"
    )]
    fn invoke_resolved(
        &self,
        export_pos: usize,
        target: &ExportedHookFn,
        params: &[Val],
        results: &mut [Val],
        fuel: &mut u64,
        account: Arc<CallAccount>,
        requested_max_memory: usize,
        cancel_flag: Option<Arc<AtomicBool>>,
    ) -> Result<(), HookError> {
        let prev_active = self.active_calls.fetch_add(1, Ordering::AcqRel);
        let _guard = ActiveCallGuard {
            counter: &self.active_calls,
        };
        let strategy = self.config.select_strategy(prev_active)?;
        let tier = self.tier(strategy, requested_max_memory)?;
        self.invocations.fetch_add(1, Ordering::Relaxed);

        let limits = ComponentLimits {
            inner: GuestLimits::new(account),
            pooled_table_cap: tier.pooled_table_cap,
        };
        let mut store = Store::try_new(
            &tier.engine,
            ComponentStoreState {
                limits,
                requested_max_memory,
            },
        )
        .map_err(|e| classify_component_error(&e))?;
        store.limiter(|state| &mut state.limits);
        if self.profile.epoch_interruption {
            store.set_epoch_deadline(1);
            if let Some(flag) = cancel_flag {
                store.epoch_deadline_callback(move |_| {
                    if flag.load(Ordering::Acquire) {
                        Err(wasmtime::Error::msg(EPOCH_INTERRUPTED_MSG))
                    } else {
                        Ok(wasmtime::UpdateDeadline::Continue(1))
                    }
                });
            }
        }
        store
            .set_fuel(*fuel)
            .map_err(|err| HookError::Host(format!("failed to set component fuel: {err}")))?;

        let called = call_in_store(&mut store, tier, export_pos, &target.name, params, results);
        *fuel = store
            .get_fuel()
            .map_err(|err| HookError::Host(format!("failed to read remaining fuel: {err}")))?;
        called
    }

    /// Resolves `func_name`, inside `interface` when one is given.
    ///
    /// A requested interface fails closed: the function must be exported by exactly one matching
    /// interface (exact equality for a fully-qualified `ns:pkg/iface@version`, a unique short-name
    /// match otherwise). Without an interface, a top-level export wins, and otherwise the function
    /// must be exported by exactly one interface.
    fn resolve_export(
        &self,
        interface: Option<&str>,
        func_name: &str,
    ) -> Option<(usize, &ExportedHookFn)> {
        let kebab_fn = to_wit_kebab(func_name);
        let named = |&(_, e): &(usize, &ExportedHookFn)| e.name == kebab_fn || e.name == func_name;
        let Some(iface) = interface else {
            return self
                .exports
                .iter()
                .enumerate()
                .filter(named)
                .find(|&(_, e)| e.interface.is_none())
                .or_else(|| unique_item(self.exports.iter().enumerate().filter(named)));
        };
        if iface.contains([':', '/', '@']) {
            return unique_item(
                self.exports
                    .iter()
                    .enumerate()
                    .filter(named)
                    .filter(|&(_, e)| e.interface.as_deref() == Some(iface)),
            );
        }
        let kebab_iface = to_wit_kebab(iface);
        unique_item(self.exports.iter().enumerate().filter(named).filter(|&(_, e)| {
            e.interface
                .as_deref()
                .is_some_and(|exported| interface_matches(exported, iface, &kebab_iface))
        }))
    }
}

fn call_in_store(
    store: &mut Store<ComponentStoreState>,
    tier: &ComponentTier,
    export_pos: usize,
    target_name: &str,
    params: &[Val],
    results: &mut [Val],
) -> Result<(), HookError> {
    let instance = tier
        .instance_pre
        .instantiate(&mut *store)
        .map_err(|e| classify_component_error(&e))?;
    let export_index = *tier.export_indices.get(export_pos).ok_or_else(|| {
        HookError::Host(format!(
            "resolved export `{target_name}` missing from component tier index"
        ))
    })?;
    let func = instance.get_func(&mut *store, export_index).ok_or_else(|| {
        HookError::Host(format!(
            "resolved export `{target_name}` missing from instantiated component"
        ))
    })?;
    func.call(&mut *store, params, results)
        .map_err(|e| classify_component_error(&e))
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
    /// Returns [`HookError::Host`] or [`HookError::DomainError`] if validation fails.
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
                    Err(HookError::Host(
                        "core wasm module supplied but `wasm-hooks` feature is disabled".to_owned(),
                    ))
                }
            }
            None => Err(HookError::Host(
                "file is neither a valid WebAssembly Component nor Core Module".to_owned(),
            )),
        }
    }

    /// Loads a WebAssembly hook binary from disk, auto-detecting Component vs Core Module.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::Host`] or [`HookError::DomainError`] if reading or validation fails.
    pub fn from_wasm_file(
        path: impl AsRef<Path>,
        config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        let bytes = fs::read(path.as_ref()).map_err(|err| {
            HookError::Host(format!(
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

/// Indexes every exported function and refuses the component when any exported signature uses
/// an unsupported type or when it exports no callable function.
fn index_component_exports(
    engine: &Engine,
    component: &Component,
) -> Result<(Vec<ExportedHookFn>, Vec<ComponentExportIndex>), HookError> {
    let (out, indices) = collect_component_exports(engine, component);
    if out.is_empty() {
        return Err(HookError::Host(
            "wasm component exports no callable WIT functions".to_owned(),
        ));
    }
    for export in &out {
        check_supported_signature(&export.label(), &export.params, &export.results)?;
    }
    Ok((out, indices))
}

fn collect_component_exports(
    engine: &Engine,
    component: &Component,
) -> (Vec<ExportedHookFn>, Vec<ComponentExportIndex>) {
    let mut out = Vec::new();
    let mut indices = Vec::new();
    let comp_ty = component.component_type();
    for (name, item) in comp_ty.exports(engine) {
        match item.ty {
            ComponentItem::ComponentFunc(func_ty) => {
                if let Some(index) = component.get_export_index(None, name) {
                    out.push(ExportedHookFn::new(None, name, &func_ty));
                    indices.push(index);
                }
            }
            ComponentItem::ComponentInstance(inst_ty) => {
                if let Some(inst_idx) = component.get_export_index(None, name) {
                    for (fn_name, fn_item) in inst_ty.exports(engine) {
                        if let ComponentItem::ComponentFunc(func_ty) = fn_item.ty
                            && let Some(fn_idx) = component.get_export_index(Some(&inst_idx), fn_name)
                        {
                            out.push(ExportedHookFn::new(
                                Some(name.to_owned()),
                                fn_name,
                                &func_ty,
                            ));
                            indices.push(fn_idx);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    (out, indices)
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
        return Err(HookError::Host(format!(
            "unsatisfied component import interface `{import_name}` (requires exact fully-qualified provider export)"
        )));
    };
    if matched.next().is_some() {
        return Err(HookError::Host(format!(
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

/// Canonicalizes every `f32`/`f64` NaN inside `v`, as every component boundary does.
fn canonicalize_val_nans(v: &mut Val) {
    match v {
        Val::Float32(f) => *f = f32::from_bits(canonicalize_nan32(f.to_bits())),
        Val::Float64(f) => *f = f64::from_bits(canonicalize_nan64(f.to_bits())),
        Val::List(xs) | Val::Tuple(xs) => xs.iter_mut().for_each(canonicalize_val_nans),
        Val::Record(fields) => fields.iter_mut().for_each(|(_, x)| canonicalize_val_nans(x)),
        Val::Map(entries) => entries.iter_mut().for_each(|(k, x)| {
            canonicalize_val_nans(k);
            canonicalize_val_nans(x);
        }),
        Val::Variant(_, Some(x))
        | Val::Option(Some(x))
        | Val::Result(Ok(Some(x)) | Err(Some(x))) => canonicalize_val_nans(x),
        _ => {}
    }
}

fn encode_mismatch(v: &ComponentVal, ty: &Type) -> HookError {
    HookError::DomainError(format!("cannot encode {v:?} as WIT type {ty:?}"))
}

fn wit_name_matches(wit: &str, name: &str) -> bool {
    wit == name || wit == to_wit_kebab(name)
}

fn component_int(v: &ComponentVal) -> Option<i128> {
    match v {
        ComponentVal::U8(n) => Some(i128::from(*n)),
        ComponentVal::U16(n) => Some(i128::from(*n)),
        ComponentVal::U32(n) => Some(i128::from(*n)),
        ComponentVal::U64(n) => Some(i128::from(*n)),
        ComponentVal::S64(n) => Some(i128::from(*n)),
        ComponentVal::String(s) => s.parse().ok(),
        _ => None,
    }
}

fn component_char(v: &ComponentVal) -> Option<char> {
    match v {
        ComponentVal::String(s) => {
            let mut chars = s.chars();
            let c = chars.next()?;
            chars.next().is_none().then_some(c)
        }
        ComponentVal::U32(n) => char::from_u32(*n),
        _ => None,
    }
}

/// Encodes a scalar WIT value; integers are range-checked against the exact WIT width.
fn scalar_to_wasmtime(v: &ComponentVal, ty: &Type) -> Result<Val, HookError> {
    let mismatch = || encode_mismatch(v, ty);
    let int = || component_int(v).ok_or_else(mismatch);
    Ok(match (ty, v) {
        (Type::Bool, ComponentVal::Bool(b)) => Val::Bool(*b),
        (Type::U8, _) => Val::U8(u8::try_from(int()?).map_err(|_| mismatch())?),
        (Type::U16, _) => Val::U16(u16::try_from(int()?).map_err(|_| mismatch())?),
        (Type::U32, _) => Val::U32(u32::try_from(int()?).map_err(|_| mismatch())?),
        (Type::U64, _) => Val::U64(u64::try_from(int()?).map_err(|_| mismatch())?),
        (Type::S8, _) => Val::S8(i8::try_from(int()?).map_err(|_| mismatch())?),
        (Type::S16, _) => Val::S16(i16::try_from(int()?).map_err(|_| mismatch())?),
        (Type::S32, _) => Val::S32(i32::try_from(int()?).map_err(|_| mismatch())?),
        (Type::S64, _) => Val::S64(i64::try_from(int()?).map_err(|_| mismatch())?),
        (Type::Float32, ComponentVal::F32(bits)) => {
            Val::Float32(f32::from_bits(canonicalize_nan32(*bits)))
        }
        (Type::Float64, ComponentVal::F64(bits)) => {
            Val::Float64(f64::from_bits(canonicalize_nan64(*bits)))
        }
        (Type::Char, _) => Val::Char(component_char(v).ok_or_else(mismatch)?),
        (Type::String, ComponentVal::String(s)) => Val::String(s.clone()),
        _ => return Err(mismatch()),
    })
}

fn payload_to_wasmtime(v: &ComponentVal, ty: Option<Type>) -> Result<Option<Box<Val>>, HookError> {
    match (ty, v) {
        (Some(ty), _) => Ok(Some(Box::new(component_val_to_wasmtime(v, &ty)?))),
        (None, ComponentVal::Unit) => Ok(None),
        (None, _) => Err(HookError::DomainError(format!(
            "cannot encode {v:?} as an absent WIT payload"
        ))),
    }
}

/// Encodes `v` as a value of the WIT type `ty`, failing closed on any shape or range mismatch.
fn component_val_to_wasmtime(v: &ComponentVal, ty: &Type) -> Result<Val, HookError> {
    let mismatch = || encode_mismatch(v, ty);
    Ok(match ty {
        Type::List(list) => {
            let elem = list.ty();
            match v {
                ComponentVal::Bytes(bs) => Val::List(
                    bs.iter()
                        .map(|b| scalar_to_wasmtime(&ComponentVal::U8(*b), &elem))
                        .collect::<Result<_, _>>()?,
                ),
                ComponentVal::List(xs) => Val::List(
                    xs.iter()
                        .map(|x| component_val_to_wasmtime(x, &elem))
                        .collect::<Result<_, _>>()?,
                ),
                _ => return Err(mismatch()),
            }
        }
        Type::Record(record) => {
            let ComponentVal::Record(fs) = v else {
                return Err(mismatch());
            };
            if fs.len() != record.fields().len() {
                return Err(mismatch());
            }
            let mut out = Vec::with_capacity(fs.len());
            for field in record.fields() {
                let (_, fv) = fs
                    .iter()
                    .find(|(k, _)| wit_name_matches(field.name, k))
                    .ok_or_else(mismatch)?;
                out.push((field.name.to_owned(), component_val_to_wasmtime(fv, &field.ty)?));
            }
            Val::Record(out)
        }
        Type::Tuple(tuple) => {
            let limbs;
            let items: &[ComponentVal] = match v {
                ComponentVal::Tuple(xs) => xs,
                ComponentVal::Unit => &[],
                ComponentVal::U256(words) => {
                    limbs = words.map(ComponentVal::U64);
                    &limbs
                }
                _ => return Err(mismatch()),
            };
            if items.len() != tuple.types().len() {
                return Err(mismatch());
            }
            Val::Tuple(
                items
                    .iter()
                    .zip(tuple.types())
                    .map(|(x, ty)| component_val_to_wasmtime(x, &ty))
                    .collect::<Result<_, _>>()?,
            )
        }
        Type::Variant(variant) => {
            let (tag, payload) = match v {
                ComponentVal::Variant(tag, payload) => (tag, payload.as_deref()),
                ComponentVal::Enum(tag) => (tag, None),
                _ => return Err(mismatch()),
            };
            let case = variant
                .cases()
                .find(|case| wit_name_matches(case.name, tag))
                .ok_or_else(mismatch)?;
            let payload = match (case.ty, payload) {
                (Some(ty), Some(p)) => Some(Box::new(component_val_to_wasmtime(p, &ty)?)),
                (None, None | Some(ComponentVal::Unit)) => None,
                _ => return Err(mismatch()),
            };
            Val::Variant(case.name.to_owned(), payload)
        }
        Type::Enum(cases) => {
            let (ComponentVal::Enum(tag) | ComponentVal::Variant(tag, None)) = v else {
                return Err(mismatch());
            };
            let name = cases
                .names()
                .find(|name| wit_name_matches(name, tag))
                .ok_or_else(mismatch)?;
            Val::Enum(name.to_owned())
        }
        Type::Option(option) => match v {
            ComponentVal::Option(None) => Val::Option(None),
            ComponentVal::Option(Some(inner)) => {
                Val::Option(Some(Box::new(component_val_to_wasmtime(inner, &option.ty())?)))
            }
            _ => return Err(mismatch()),
        },
        Type::Result(result) => match v {
            ComponentVal::Result(Ok(inner)) => Val::Result(Ok(payload_to_wasmtime(inner, result.ok())?)),
            ComponentVal::Result(Err(inner)) => {
                Val::Result(Err(payload_to_wasmtime(inner, result.err())?))
            }
            _ => return Err(mismatch()),
        },
        _ => scalar_to_wasmtime(v, ty)?,
    })
}

fn decode_mismatch(v: &Val, ty: &Type) -> HookError {
    HookError::Host(format!("component returned {v:?} for WIT type {ty:?}"))
}

fn payload_to_component(
    payload: Option<&Val>,
    ty: Option<Type>,
) -> Result<Option<ComponentVal>, HookError> {
    match (payload, ty) {
        (None, None) => Ok(None),
        (Some(p), Some(ty)) => wasmtime_val_to_component(p, &ty).map(Some),
        (p, ty) => Err(HookError::Host(format!(
            "component returned payload {p:?} for WIT payload type {ty:?}"
        ))),
    }
}

/// Decodes a value returned by the component as the WIT type `ty`.
///
/// `list<u8>` always decodes to [`ComponentVal::Bytes`], `tuple<>` to [`ComponentVal::Unit`],
/// `tuple<u64, u64, u64, u64>` to [`ComponentVal::U256`], and an absent `result` payload to
/// [`ComponentVal::Unit`].
fn wasmtime_val_to_component(v: &Val, ty: &Type) -> Result<ComponentVal, HookError> {
    let mismatch = || decode_mismatch(v, ty);
    Ok(match (v, ty) {
        (Val::Bool(b), Type::Bool) => ComponentVal::Bool(*b),
        (Val::U8(n), Type::U8) => ComponentVal::U8(*n),
        (Val::U16(n), Type::U16) => ComponentVal::U16(*n),
        (Val::U32(n), Type::U32) => ComponentVal::U32(*n),
        (Val::U64(n), Type::U64) => ComponentVal::U64(*n),
        (Val::S8(n), Type::S8) => ComponentVal::S64(i64::from(*n)),
        (Val::S16(n), Type::S16) => ComponentVal::S64(i64::from(*n)),
        (Val::S32(n), Type::S32) => ComponentVal::S64(i64::from(*n)),
        (Val::S64(n), Type::S64) => ComponentVal::S64(*n),
        (Val::Float32(f), Type::Float32) => ComponentVal::F32(canonicalize_nan32(f.to_bits())),
        (Val::Float64(f), Type::Float64) => ComponentVal::F64(canonicalize_nan64(f.to_bits())),
        (Val::Char(c), Type::Char) => ComponentVal::String(c.to_string()),
        (Val::String(s), Type::String) => ComponentVal::String(s.clone()),
        (Val::List(xs), Type::List(list)) => {
            let elem = list.ty();
            if matches!(elem, Type::U8) {
                ComponentVal::Bytes(
                    xs.iter()
                        .map(|x| match x {
                            Val::U8(b) => Ok(*b),
                            _ => Err(mismatch()),
                        })
                        .collect::<Result<_, _>>()?,
                )
            } else {
                ComponentVal::List(
                    xs.iter()
                        .map(|x| wasmtime_val_to_component(x, &elem))
                        .collect::<Result<_, _>>()?,
                )
            }
        }
        (Val::Option(opt), Type::Option(option)) => ComponentVal::Option(match opt {
            None => None,
            Some(inner) => Some(Box::new(wasmtime_val_to_component(inner, &option.ty())?)),
        }),
        (Val::Result(res), Type::Result(result)) => ComponentVal::Result(match res {
            Ok(p) => Ok(Box::new(
                payload_to_component(p.as_deref(), result.ok())?.unwrap_or(ComponentVal::Unit),
            )),
            Err(p) => Err(Box::new(
                payload_to_component(p.as_deref(), result.err())?.unwrap_or(ComponentVal::Unit),
            )),
        }),
        (Val::Tuple(xs), Type::Tuple(tuple)) => {
            if xs.len() != tuple.types().len() {
                return Err(mismatch());
            }
            match xs.as_slice() {
                [] => ComponentVal::Unit,
                [Val::U64(l0), Val::U64(l1), Val::U64(l2), Val::U64(l3)] => {
                    ComponentVal::U256([*l0, *l1, *l2, *l3])
                }
                _ => ComponentVal::Tuple(
                    xs.iter()
                        .zip(tuple.types())
                        .map(|(x, ty)| wasmtime_val_to_component(x, &ty))
                        .collect::<Result<_, _>>()?,
                ),
            }
        }
        (Val::Record(fs), Type::Record(record)) => {
            if fs.len() != record.fields().len() {
                return Err(mismatch());
            }
            let mut out = Vec::with_capacity(fs.len());
            for ((name, fv), field) in fs.iter().zip(record.fields()) {
                if name != field.name {
                    return Err(mismatch());
                }
                out.push((name.clone(), wasmtime_val_to_component(fv, &field.ty)?));
            }
            ComponentVal::Record(out)
        }
        (Val::Variant(tag, payload), Type::Variant(variant)) => {
            let case = variant
                .cases()
                .find(|case| case.name == tag.as_str())
                .ok_or_else(mismatch)?;
            let payload = payload_to_component(payload.as_deref(), case.ty)?;
            ComponentVal::Variant(tag.clone(), payload.map(Box::new))
        }
        (Val::Enum(tag), Type::Enum(cases)) if cases.names().any(|name| name == tag.as_str()) => {
            ComponentVal::Enum(tag.clone())
        }
        _ => return Err(mismatch()),
    })
}

/// Wraps a `wit-bindgen` core WebAssembly module (compiled for `wasm32-unknown-unknown`) into a
/// pure, self-contained WebAssembly Component Model binary using `wit-component`.
///
/// # Errors
///
/// Returns [`HookError::Host`] if `core_wasm` lacks embedded component-type metadata or
/// fails component validation.
pub fn componentize_core_module(core_wasm: &[u8]) -> Result<Vec<u8>, HookError> {
    wit_component::ComponentEncoder::default()
        .validate(true)
        .module(core_wasm)
        .map_err(|err| HookError::Host(format!("failed to load core module for componentization: {err}")))?
        .encode()
        .map_err(|err| HookError::Host(format!("failed to encode wasm component: {err}")))
}

#[cfg(test)]
mod tests {
    use super::{WasmBinaryKind, WasmComponentDispatcher, WasmHookRuntime, interface_matches};
    use crate::HookError;
    use crate::tape::{
        CallOutcome, HookCallRepro, HookCassette, SharedHookTape, TapeMode, TapeValue,
        hash_component_args, hash_component_ret,
    };
    use crate::guest::{
        CANONICAL_NAN32_BITS, CANONICAL_NAN64_BITS, ComponentVal, GuestPoolConfig, to_wit_kebab,
    };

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
        assert!(matches!(err, HookError::Host(_)));

        let runtime_err = WasmHookRuntime::from_wasm_bytes(b"bad", GuestPoolConfig::default())
            .expect_err("garbage bytes must fail");
        assert!(matches!(runtime_err, HookError::Host(_)));
    }

    #[test]
    fn unsupported_export_types_are_refused_at_load_time() {
        let flags = encode_wat(
            r#"(component
                (core module $m (func (export "f") (param i32) (result i32) local.get 0))
                (core instance $i (instantiate $m))
                (type $perms' (flags "read" "write"))
                (export $perms "perms" (type $perms'))
                (func (export "f") (param "p" $perms) (result u32)
                    (canon lift (core func $i "f"))))"#,
        );
        let err = WasmComponentDispatcher::from_wasm_bytes(&flags, GuestPoolConfig::default())
            .expect_err("a flags parameter cannot be represented");
        assert!(
            matches!(&err, HookError::Host(msg) if msg.contains("unsupported WIT type")),
            "{err:?}"
        );
    }

    const MEMORY_PROVIDER: &str = r#"(component
        (core module $m
            (memory 40)
            (func (export "calc") (param i32) (result i32) (i32.add (local.get 0) (i32.const 1))))
        (core instance $i (instantiate $m))
        (func $calc (param "x" u32) (result u32) (canon lift (core func $i "calc")))
        (instance $math (export "calc" (func $calc)))
        (export "kayo:test/mem@0.1.0" (instance $math)))"#;

    #[test]
    fn linked_provider_signature_mismatch_is_refused_at_link_time() {
        let provider = std::sync::Arc::new(
            WasmComponentDispatcher::from_wasm_bytes(
                &encode_wat(MEMORY_PROVIDER),
                GuestPoolConfig::default(),
            )
            .expect("provider compiles"),
        );
        let consumer = encode_wat(
            r#"(component
                (import "kayo:test/mem@0.1.0" (instance $math
                    (export "calc" (func (param "x" u64) (result u64)))))
                (core func $calc (canon lower (func $math "calc")))
                (core module $m
                    (import "env" "calc" (func $c (param i64) (result i64)))
                    (func (export "run") (param i64) (result i64) (call $c (local.get 0))))
                (core instance $env (export "calc" (func $calc)))
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "run") (param "x" u64) (result u64)
                    (canon lift (core func $i "run"))))"#,
        );
        let err = WasmComponentDispatcher::from_linked_components(
            &consumer,
            &[provider],
            GuestPoolConfig::default(),
        )
        .expect_err("u64 import cannot bind a u32 provider");
        assert!(
            matches!(&err, HookError::Host(msg) if msg.contains("does not match")),
            "{err:?}"
        );
    }

    #[test]
    fn memory_ceiling_sums_every_memory_of_a_call() {
        let two_memories = encode_wat(
            r#"(component
                (core module $a (memory 40) (func (export "f") (result i32) i32.const 1))
                (core module $b (memory 40))
                (core instance $ia (instantiate $a))
                (core instance $ib (instantiate $b))
                (func (export "f") (result u32) (canon lift (core func $ia "f"))))"#,
        );
        let dispatcher =
            WasmComponentDispatcher::from_wasm_bytes(&two_memories, GuestPoolConfig::default())
                .expect("component compiles");
        let err = dispatcher
            .invoke_typed(None, "f", &[])
            .expect_err("80 pages exceed the 64-page per-call share of a 64 MiB / 16 pool");
        assert!(matches!(err, HookError::GuestResourceExhausted(_)), "{err:?}");
        assert_eq!(dispatcher.pool_memory_in_use(), 0, "failed calls release their memory");

        let provider = WasmComponentDispatcher::from_wasm_bytes(
            &encode_wat(MEMORY_PROVIDER),
            GuestPoolConfig::default(),
        )
        .expect("provider compiles");
        assert_eq!(
            provider
                .invoke_typed(Some("kayo:test/mem@0.1.0"), "calc", &[ComponentVal::U32(1)])
                .expect("40 pages fit"),
            ComponentVal::U32(2)
        );
        assert_eq!(provider.pool_memory_in_use(), 0, "completed calls release their memory");
    }

    #[test]
    fn nested_provider_memory_is_charged_to_the_caller() {
        let provider = std::sync::Arc::new(
            WasmComponentDispatcher::from_wasm_bytes(
                &encode_wat(MEMORY_PROVIDER),
                GuestPoolConfig::default(),
            )
            .expect("provider compiles"),
        );
        let consumer = encode_wat(
            r#"(component
                (import "kayo:test/mem@0.1.0" (instance $math
                    (export "calc" (func (param "x" u32) (result u32)))))
                (core func $calc (canon lower (func $math "calc")))
                (core module $m
                    (import "env" "calc" (func $c (param i32) (result i32)))
                    (memory 40)
                    (func (export "run") (param i32) (result i32) (call $c (local.get 0))))
                (core instance $env (export "calc" (func $calc)))
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "run") (param "x" u32) (result u32)
                    (canon lift (core func $i "run"))))"#,
        );
        let linked = WasmComponentDispatcher::from_linked_components(
            &consumer,
            &[std::sync::Arc::clone(&provider)],
            GuestPoolConfig::default(),
        )
        .expect("links");
        let err = linked
            .invoke_typed(None, "run", &[ComponentVal::U32(1)])
            .expect_err("caller and nested provider together need 80 pages");
        assert!(matches!(err, HookError::GuestResourceExhausted(_)), "{err:?}");
        assert_eq!(linked.pool_memory_in_use(), 0);
        assert_eq!(provider.pool_memory_in_use(), 0, "nested stores never draw the provider pool");
    }

    #[test]
    fn concurrent_fallback_calls_never_exceed_the_pool_ceiling() {
        let one_page = encode_wat(
            r#"(component
                (core module $m (memory 1) (func (export "f") (result i32) i32.const 7))
                (core instance $i (instantiate $m))
                (func (export "f") (result u32) (canon lift (core func $i "f"))))"#,
        );
        let config = GuestPoolConfig {
            max_instances: 1,
            max_memory_bytes: crate::guest::WASM_PAGE_BYTES,
            fallback_to_ondemand: true,
            ..GuestPoolConfig::default()
        };
        let dispatcher =
            WasmComponentDispatcher::from_wasm_bytes(&one_page, config).expect("compiles");
        let results: Vec<Result<ComponentVal, HookError>> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..8)
                .map(|_| {
                    scope.spawn(|| {
                        (0..20)
                            .map(|_| dispatcher.invoke_typed(None, "f", &[]))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().expect("thread"))
                .collect()
        });
        assert!(results.iter().any(Result::is_ok));
        for result in &results {
            assert!(
                matches!(result, Ok(ComponentVal::U32(7)) | Err(HookError::GuestResourceExhausted(_))),
                "{result:?}"
            );
        }
        assert_eq!(dispatcher.pool_memory_in_use(), 0);
    }

    fn encode_wat(src: &str) -> Vec<u8> {
        let buf = wast::parser::ParseBuffer::new(src).expect("wat lex");
        let mut wat = wast::parser::parse::<wast::Wat<'_>>(&buf).expect("wat parse");
        wat.encode().expect("wat encode")
    }

    #[test]
    fn table_growth_bomb_fails_with_resource_exhausted() {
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
    fn component_runtime_tapes_pure_calls() {
        let wasm = encode_wat(
            r#"(component
                (core module $m
                    (func (export "inc") (param i32) (result i32)
                        (i32.add (local.get 0) (i32.const 1))
                    )
                )
                (core instance $i (instantiate $m))
                (func $inc (param "x" u32) (result u32) (canon lift (core func $i "inc")))
                (export "inc" (func $inc))
            )"#,
        );
        let runtime = WasmHookRuntime::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("component loads")
            .with_tape_mode(TapeMode::DedupTable);
        let WasmHookRuntime::Component(component) = &runtime else {
            panic!("expected component runtime");
        };
        for x in [5_u32, 6, 5] {
            assert_eq!(
                component.invoke_typed(None, "inc", &[ComponentVal::U32(x)]),
                Ok(ComponentVal::U32(x + 1))
            );
        }
        let snapshot = runtime.tape_snapshot().expect("taped");
        assert_eq!(snapshot.total_calls, 3);
        assert_eq!(snapshot.entries.len(), 2);
        assert_eq!(snapshot.entries[0].fn_id, 0);
        assert_eq!(snapshot.entries[0].args_hash, hash_component_args(&[ComponentVal::U32(5)]));
        assert_eq!(snapshot.entries[0].ret_hash, hash_component_ret(&ComponentVal::U32(6)));
        assert!(snapshot.entries[0].fuel_used > 0);
    }

    fn fault_component() -> Vec<u8> {
        encode_wat(
            r#"(component
                (core module $m
                    (func (export "div") (param i32) (result i32)
                        (i32.div_u (i32.const 12) (local.get 0)))
                    (func (export "spin") (param i32) (result i32)
                        (loop $l (br $l)) (unreachable))
                )
                (core instance $i (instantiate $m))
                (func (export "div") (param "x" u32) (result u32) (canon lift (core func $i "div")))
                (func (export "spin") (param "x" u32) (result u32) (canon lift (core func $i "spin")))
            )"#,
        )
    }

    fn fault_runtime() -> WasmHookRuntime {
        let config = GuestPoolConfig {
            fuel_per_call: 10_000,
            ..GuestPoolConfig::default()
        };
        WasmHookRuntime::from_wasm_bytes(&fault_component(), config).expect("component loads")
    }

    fn call_u32(runtime: &WasmHookRuntime, name: &str, x: u32) -> Result<ComponentVal, HookError> {
        let WasmHookRuntime::Component(component) = runtime else {
            panic!("expected component runtime");
        };
        component.invoke_typed(None, name, &[ComponentVal::U32(x)])
    }

    #[test]
    fn faults_are_recorded_before_the_error_returns_and_replay() {
        let recorded = fault_runtime().with_tape_mode(TapeMode::FullCassette);
        let calls = [("div", 4), ("div", 0), ("spin", 1), ("div", 0)];
        let run = |runtime: &WasmHookRuntime| calls.map(|(name, x)| call_u32(runtime, name, x));
        let results = run(&recorded);
        assert_eq!(results[0], Ok(ComponentVal::U32(3)));
        assert!(matches!(results[1], Err(HookError::GuestTrap(_))));
        assert!(matches!(results[2], Err(HookError::GuestResourceExhausted(_))));

        assert!(matches!(
            call_u32(&recorded, "missing", 0),
            Err(HookError::UnknownHook(_))
        ));
        let cassette = recorded.hook_tape().and_then(SharedHookTape::cassette).expect("cassette");
        assert_eq!(cassette.calls.len(), 4, "a call that never reached the guest is not recorded");
        for (call, result) in cassette.calls.iter().zip(&results) {
            assert_eq!(&call.outcome.clone().into_result(), result);
            assert_eq!(call.module_digest, recorded.module_identity());
        }
        assert!(cassette.calls[0].fuel_used > 0 && cassette.calls[2].fuel_used > 0);
        assert_eq!(cassette.calls[1], cassette.calls[3]);
        assert_eq!(recorded.tape_snapshot().map(|s| s.total_calls), Some(3));
        let cassette = HookCassette::decode(&cassette.encode()).expect("round trip");

        let mut replayed = fault_runtime();
        replayed.set_hook_tape(SharedHookTape::replaying(cassette.clone()));
        assert_eq!(run(&replayed), results);
        assert_eq!(replayed.finish_replay(), Ok(()));
        let WasmHookRuntime::Component(component) = &replayed else {
            panic!("expected component runtime");
        };
        assert_eq!(component.invocation_count(), 0, "a replay does not run the guest");

        replayed.set_hook_tape(SharedHookTape::replaying(cassette));
        call_u32(&replayed, "div", 4).expect("call 0 matches");
        assert!(call_u32(&replayed, "div", 1).is_err());
        let mismatch = replayed.finish_replay().expect_err("call 1 differs");
        assert_eq!(mismatch.index, 1);
        assert_eq!(mismatch.expected, TapeValue::Args(vec![ComponentVal::U32(0)]));
        assert_eq!(mismatch.actual, TapeValue::Args(vec![ComponentVal::U32(1)]));
    }

    #[test]
    fn dedup_tape_rejects_a_trap_that_contradicts_an_earlier_value() {
        let runtime = fault_runtime().with_tape_mode(TapeMode::DedupTable);
        assert!(call_u32(&runtime, "div", 0).is_err());
        let recorded = fault_runtime().with_tape_mode(TapeMode::FullCassette);
        assert!(call_u32(&recorded, "div", 0).is_err());
        let mut forged = recorded.hook_tape().and_then(SharedHookTape::cassette).expect("cassette").calls.remove(0);
        forged.outcome = CallOutcome::Ok(ComponentVal::U32(1));
        let runtime = runtime.with_tape_mode(TapeMode::DedupTable);
        runtime.hook_tape().expect("tape").record_call(forged).expect("first call");
        assert!(matches!(call_u32(&runtime, "div", 0), Err(HookError::AckermannViolation(_))));
    }

    #[test]
    fn single_call_repro_reruns_in_a_fresh_runtime() {
        let recorded = fault_runtime().with_tape_mode(TapeMode::FullCassette);
        for (name, x) in [("div", 4), ("div", 0), ("spin", 1)] {
            let _ = call_u32(&recorded, name, x);
        }
        let repros: Vec<_> = recorded
            .hook_tape()
            .and_then(SharedHookTape::cassette)
            .expect("cassette")
            .failures()
            .map(|repro| HookCallRepro::decode(&repro.encode()).expect("round trip"))
            .collect();
        assert_eq!(repros.len(), 2);
        let fresh = fault_runtime();
        for repro in &repros {
            assert_eq!(fresh.rerun_call(repro), Ok(()));
        }
        let mut wrong = repros[0].clone();
        wrong.call.args = vec![ComponentVal::U32(4)];
        let mismatch = fresh.rerun_call(&wrong).expect_err("4 does not trap");
        assert_eq!(mismatch.index, 1);
        assert_eq!(
            mismatch.actual,
            TapeValue::Outcome(CallOutcome::Ok(ComponentVal::U32(3)))
        );
    }

    #[test]
    fn equal_guest_inputs_share_one_args_hash() {
        let wasm = encode_wat(
            r#"(component
                (core module $m
                    (func (export "one") (param i32) (result i32) (local.get 0))
                    (func (export "two") (param i32 i32) (result i32) (local.get 1))
                    (func (export "tag") (param i32) (result i32) (local.get 0))
                )
                (core instance $i (instantiate $m))
                (type $rec' (record (field "a" u32) (field "b-c" u32)))
                (export $rec "rec" (type $rec'))
                (type $color' (enum "red" "blue"))
                (export $color "color" (type $color'))
                (func (export "num") (param "x" u32) (result u32) (canon lift (core func $i "one")))
                (func (export "rec-fn") (param "x" $rec) (result u32) (canon lift (core func $i "two")))
                (func (export "enum-fn") (param "x" $color) (result u32) (canon lift (core func $i "tag")))
            )"#,
        );
        let dispatcher = WasmComponentDispatcher::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("component loads")
            .with_tape_mode(TapeMode::FullCassette);
        let field = |name: &str, x: u32| (name.to_owned(), ComponentVal::U32(x));
        let groups: [(&str, Vec<ComponentVal>); 3] = [
            (
                "num",
                vec![
                    ComponentVal::U32(5),
                    ComponentVal::S64(5),
                    ComponentVal::U8(5),
                    ComponentVal::String("05".to_owned()),
                    ComponentVal::String("+5".to_owned()),
                ],
            ),
            (
                "rec-fn",
                vec![
                    ComponentVal::Record(vec![field("a", 1), field("b-c", 2)]),
                    ComponentVal::Record(vec![field("b-c", 2), field("a", 1)]),
                    ComponentVal::Record(vec![field("b_c", 2), field("a", 1)]),
                ],
            ),
            (
                "enum-fn",
                vec![
                    ComponentVal::Enum("blue".to_owned()),
                    ComponentVal::Variant("blue".to_owned(), None),
                ],
            ),
        ];
        for (name, spellings) in groups {
            for arg in &spellings {
                dispatcher
                    .invoke_typed(None, name, std::slice::from_ref(arg))
                    .expect("runs");
            }
            let snapshot = dispatcher.hook_tape().take_snapshot().expect("taped");
            assert_eq!(snapshot.entries.len(), spellings.len());
            for entry in &snapshot.entries {
                assert_eq!(entry.args_hash, hash_component_args(&spellings[..1]), "{name}");
            }
        }
    }

    #[test]
    fn memory_cap_covers_all_memories_of_a_call() {
        let component = |modules: usize, grow: u32| {
            let instances: Vec<String> = (0..modules)
                .map(|n| format!("(core instance $i{n} (instantiate $m))"))
                .collect();
            let instances = instances.concat();
            encode_wat(&format!(
                r#"(component
                    (core module $m
                        (memory 1)
                        (func (export "grow") (result i32) (memory.grow (i32.const {grow})))
                    )
                    {instances}
                    (func (export "grow") (result u32) (canon lift (core func $i0 "grow")))
                )"#
            ))
        };
        let config = GuestPoolConfig {
            max_instances: 0,
            max_memory_bytes: 4 * 65_536,
            fallback_to_ondemand: true,
            ..GuestPoolConfig::default()
        };
        let run = |modules, grow| {
            WasmComponentDispatcher::from_wasm_bytes(&component(modules, grow), config)
                .expect("component loads")
                .invoke_typed(None, "grow", &[])
        };
        assert_eq!(run(1, 3), Ok(ComponentVal::U32(1)));
        assert_eq!(run(4, 0), Ok(ComponentVal::U32(1)));
        assert_eq!(run(3, 1), Ok(ComponentVal::U32(1)));
        for (modules, grow) in [(5, 0), (3, 2), (1, 4)] {
            assert!(
                matches!(run(modules, grow), Err(HookError::GuestResourceExhausted(_))),
                "{modules} memories growing by {grow}"
            );
        }
    }

    #[test]
    fn linked_provider_memory_counts_against_the_caller() {
        let provider = encode_wat(
            r#"(component
                (core module $m
                    (memory 2)
                    (func (export "calc") (param i32) (result i32) (local.get 0))
                )
                (core instance $i (instantiate $m))
                (func $calc (param "x" u32) (result u32) (canon lift (core func $i "calc")))
                (instance $math (export "calc" (func $calc)))
                (export "foo:a/math@0.1.0" (instance $math))
            )"#,
        );
        let consumer = encode_wat(
            r#"(component
                (import "foo:a/math@0.1.0" (instance $math
                    (export "calc" (func (param "x" u32) (result u32)))
                ))
                (core func $calc (canon lower (func $math "calc")))
                (core module $m
                    (import "env" "calc" (func $c (param i32) (result i32)))
                    (memory 2)
                    (func (export "run") (param i32) (result i32) (call $c (local.get 0)))
                )
                (core instance $env (export "calc" (func $calc)))
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "run") (param "x" u32) (result u32) (canon lift (core func $i "run")))
            )"#,
        );
        let run = |pages: usize| {
            let config = GuestPoolConfig {
                max_instances: 0,
                max_memory_bytes: pages * 65_536,
                fallback_to_ondemand: true,
                ..GuestPoolConfig::default()
            };
            let provider = std::sync::Arc::new(
                WasmComponentDispatcher::from_wasm_bytes(&provider, config).expect("provider"),
            );
            WasmComponentDispatcher::from_linked_components(&consumer, &[provider], config)
                .expect("links")
                .invoke_typed(None, "run", &[ComponentVal::U32(5)])
        };
        assert_eq!(run(4), Ok(ComponentVal::U32(5)));
        assert!(matches!(run(3), Err(HookError::GuestResourceExhausted(_))));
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

    #[test]
    fn explicit_interface_lookup_fails_closed() {
        let component = encode_wat(
            r#"(component
                (core module $m
                    (func (export "one") (result i32) (i32.const 1))
                    (func (export "two") (result i32) (i32.const 2))
                )
                (core instance $i (instantiate $m))
                (func (export "f") (result u32) (canon lift (core func $i "one")))
                (func $g (result u32) (canon lift (core func $i "two")))
                (instance $a (export "g" (func $g)))
                (export "kayo:t/a@0.1.0" (instance $a))
            )"#,
        );
        let dispatcher = WasmComponentDispatcher::from_wasm_bytes(&component, GuestPoolConfig::default())
            .expect("component compiles");
        let call = |iface: Option<&str>, name: &str| dispatcher.invoke_typed(iface, name, &[]);

        assert_eq!(call(None, "f").expect("top-level"), ComponentVal::U32(1));
        assert_eq!(call(None, "g").expect("unique interface export"), ComponentVal::U32(2));
        assert_eq!(call(Some("kayo:t/a@0.1.0"), "g").expect("qualified"), ComponentVal::U32(2));
        assert_eq!(call(Some("a"), "g").expect("short name"), ComponentVal::U32(2));

        for (iface, name) in [
            (Some("missing"), "f"),
            (Some("missing"), "g"),
            (Some("kayo:t/b@0.1.0"), "g"),
            (Some("kayo:t/a@0.2.0"), "g"),
            (Some("kayo:t/a@0.1.0"), "f"),
            (Some("a"), "f"),
            (None, "h"),
        ] {
            let result = call(iface, name);
            assert!(
                matches!(result, Err(HookError::UnknownHook(_))),
                "{iface:?}::{name} must be refused, got {result:?}"
            );
        }
        assert!(matches!(
            dispatcher.invoke_raw_with_fuel(
                Some("missing"),
                "f",
                &[],
                &mut [],
                1_000,
                dispatcher.new_call_account(),
                dispatcher.pool_config().per_instance_memory_bytes(),
            ),
            Err(HookError::UnknownHook(_))
        ));
    }

    const TYPED_ECHO_COMPONENT: &str = r#"(component
        (core module $m
            (memory (export "mem") 1)
            (global $bump (mut i32) (i32.const 1024))
            (func (export "alloc") (param i32 i32 i32 i32) (result i32)
                (local $p i32)
                (local.set $p
                    (i32.and
                        (i32.add (global.get $bump) (i32.sub (local.get 2) (i32.const 1)))
                        (i32.sub (i32.const 0) (local.get 2))))
                (global.set $bump (i32.add (local.get $p) (local.get 3)))
                (local.get $p))
            (func (export "echo_pair") (param i32 i32) (result i32)
                (i32.store (i32.const 0) (local.get 0))
                (i32.store (i32.const 4) (local.get 1))
                (i32.const 0))
            (func (export "echo_result") (param i32 i32 i32) (result i32)
                (i32.store8 (i32.const 16) (local.get 0))
                (i32.store (i32.const 20) (local.get 1))
                (i32.store (i32.const 24) (local.get 2))
                (i32.const 16))
            (func (export "echo_i32") (param i32) (result i32) (local.get 0))
            (func (export "echo_f32") (param f32) (result f32) (local.get 0))
            (func (export "echo_f64") (param f64) (result f64) (local.get 0))
            (func (export "nan32") (result f32) (f32.reinterpret_i32 (i32.const 0xffa12345)))
            (func (export "nan64") (result f64) (f64.reinterpret_i64 (i64.const 0x7ff0000000000001)))
        )
        (core instance $i (instantiate $m))
        (func (export "echo-bytes") (param "v" (list u8)) (result (list u8))
            (canon lift (core func $i "echo_pair")
                (memory (core memory $i "mem")) (realloc (core func $i "alloc"))))
        (func (export "echo-result") (param "v" (result (error string))) (result (result (error string)))
            (canon lift (core func $i "echo_result")
                (memory (core memory $i "mem")) (realloc (core func $i "alloc"))))
        (func (export "echo-s8") (param "v" s8) (result s8) (canon lift (core func $i "echo_i32")))
        (func (export "echo-s16") (param "v" s16) (result s16) (canon lift (core func $i "echo_i32")))
        (func (export "echo-s32") (param "v" s32) (result s32) (canon lift (core func $i "echo_i32")))
        (func (export "echo-char") (param "v" char) (result char) (canon lift (core func $i "echo_i32")))
        (func (export "echo-f32") (param "v" f32) (result f32) (canon lift (core func $i "echo_f32")))
        (func (export "echo-f64") (param "v" f64) (result f64) (canon lift (core func $i "echo_f64")))
        (func (export "nan32") (result f32) (canon lift (core func $i "nan32")))
        (func (export "nan64") (result f64) (canon lift (core func $i "nan64")))
    )"#;

    #[test]
    fn wit_typed_values_round_trip_through_component_exports() {
        let echo = WasmComponentDispatcher::from_wasm_bytes(
            &encode_wat(TYPED_ECHO_COMPONENT),
            GuestPoolConfig::default(),
        )
        .expect("echo component compiles");
        let call = |name: &str, v: ComponentVal| echo.invoke_typed(None, name, &[v]);
        let refused = |name: &str, v: ComponentVal| {
            let result = call(name, v);
            assert!(
                matches!(result, Err(HookError::DomainError(_))),
                "{name} must refuse the argument, got {result:?}"
            );
        };

        for v in [ComponentVal::Bytes(Vec::new()), ComponentVal::Bytes(vec![0, 7, 255])] {
            assert_eq!(call("echo-bytes", v.clone()).expect("list<u8>"), v);
        }
        for v in [
            ComponentVal::Result(Ok(Box::new(ComponentVal::Unit))),
            ComponentVal::Result(Err(Box::new(ComponentVal::String("bad".to_owned())))),
        ] {
            assert_eq!(call("echo-result", v.clone()).expect("result<_, string>"), v);
        }
        refused(
            "echo-result",
            ComponentVal::Result(Ok(Box::new(ComponentVal::U32(1)))),
        );

        for (name, lo, hi) in [
            ("echo-s8", i64::from(i8::MIN), i64::from(i8::MAX)),
            ("echo-s16", i64::from(i16::MIN), i64::from(i16::MAX)),
            ("echo-s32", i64::from(i32::MIN), i64::from(i32::MAX)),
        ] {
            for n in [lo, -1, 0, 1, hi] {
                assert_eq!(call(name, ComponentVal::S64(n)).expect(name), ComponentVal::S64(n));
            }
            refused(name, ComponentVal::S64(lo - 1));
            refused(name, ComponentVal::S64(hi + 1));
        }
        assert_eq!(
            call("echo-s32", ComponentVal::String("-7".to_owned())).expect("decimal s32"),
            ComponentVal::S64(-7)
        );

        for c in ["a", "\u{e9}", "\u{1f980}"] {
            let v = ComponentVal::String(c.to_owned());
            assert_eq!(call("echo-char", v.clone()).expect("char"), v);
        }
        refused("echo-char", ComponentVal::String("ab".to_owned()));
        refused("echo-char", ComponentVal::String(String::new()));

        for bits in [0, 0x8000_0000, 1.5f32.to_bits(), f32::INFINITY.to_bits()] {
            assert_eq!(call("echo-f32", ComponentVal::F32(bits)).expect("f32"), ComponentVal::F32(bits));
        }
        for bits in [0, 0x8000_0000_0000_0000, (-2.25f64).to_bits(), f64::NEG_INFINITY.to_bits()] {
            assert_eq!(call("echo-f64", ComponentVal::F64(bits)).expect("f64"), ComponentVal::F64(bits));
        }
        assert_eq!(
            call("echo-f32", ComponentVal::F32(0x7fc1_2345)).expect("f32 NaN"),
            ComponentVal::F32(CANONICAL_NAN32_BITS)
        );
        assert_eq!(
            call("echo-f64", ComponentVal::F64(0xfff8_0000_0000_0001)).expect("f64 NaN"),
            ComponentVal::F64(CANONICAL_NAN64_BITS)
        );
        assert_eq!(
            echo.invoke_typed(None, "nan32", &[]).expect("guest f32 NaN"),
            ComponentVal::F32(CANONICAL_NAN32_BITS)
        );
        assert_eq!(
            echo.invoke_typed(None, "nan64", &[]).expect("guest f64 NaN"),
            ComponentVal::F64(CANONICAL_NAN64_BITS)
        );

        refused("echo-f32", ComponentVal::U32(0));
        refused("echo-f64", ComponentVal::F32(0));
        refused("echo-bytes", ComponentVal::String("x".to_owned()));
        let arity = echo.invoke_typed(None, "echo-s8", &[]);
        assert!(matches!(arity, Err(HookError::DomainError(_))), "{arity:?}");
    }

    #[test]
    fn ide_profile_supports_exceptions_and_folds_module_identity() {
        let with_try_table = encode_wat(
            r#"(component
                (core module $m
                    (tag $e)
                    (func (export "ok") (result i32)
                        (block $caught
                            (try_table (catch_all $caught)
                                (throw $e)
                            )
                        )
                        (i32.const 42)
                    )
                )
                (core instance $i (instantiate $m))
                (func $ok (result u32) (canon lift (core func $i "ok")))
                (instance $p (export "ok" (func $ok)))
                (export "kayo:ide-provider/test@0.1.0" (instance $p))
            )"#,
        );

        assert!(
            matches!(
                WasmComponentDispatcher::from_wasm_bytes(
                    &with_try_table,
                    GuestPoolConfig::default()
                ),
                Err(HookError::Host(_))
            ),
            "WasmProfile::COMPONENT must reject try_table exceptions"
        );

        let disp = WasmComponentDispatcher::from_wasm_bytes_with_profile(
            &with_try_table,
            crate::WasmProfile::IDE_COMPONENT,
            GuestPoolConfig::default(),
        )
        .expect("IDE_COMPONENT accepts try_table exceptions");
        assert_eq!(disp.profile(), crate::WasmProfile::IDE_COMPONENT);
        assert_eq!(
            disp.call_interface_func(
                "kayo:ide-provider/test@0.1.0",
                "ok",
                &[],
                100_000,
                4 * 1024 * 1024,
            )
            .expect("try_table catch_all returns 42"),
            ComponentVal::U32(42)
        );

        let plain = encode_wat(
            r#"(component
                (core module $m (func (export "f") (result i32) (i32.const 1)))
                (core instance $i (instantiate $m))
                (func (export "f") (result u32) (canon lift (core func $i "f")))
            )"#,
        );
        let d_comp = WasmComponentDispatcher::from_wasm_bytes_with_profile(
            &plain,
            crate::WasmProfile::COMPONENT,
            GuestPoolConfig::default(),
        )
        .expect("COMPONENT");
        let d_ide = WasmComponentDispatcher::from_wasm_bytes_with_profile(
            &plain,
            crate::WasmProfile::IDE_COMPONENT,
            GuestPoolConfig::default(),
        )
        .expect("IDE_COMPONENT");
        assert_ne!(
            d_comp.module_identity(),
            d_ide.module_identity(),
            "profile.describe() must fold into module_identity"
        );
    }

    #[test]
    fn ide_profile_epoch_interrupts_and_call_interface_func_enforces_fuel() {
        let spinner = encode_wat(
            r#"(component
                (core module $m
                    (func (export "spin") (result i32)
                        (loop $l (br $l))
                        (i32.const 0)
                    )
                )
                (core instance $i (instantiate $m))
                (func $spin (result u32) (canon lift (core func $i "spin")))
                (instance $p (export "spin" (func $spin)))
                (export "kayo:ide-provider/test@0.1.0" (instance $p))
            )"#,
        );
        let disp = WasmComponentDispatcher::from_wasm_bytes_with_profile(
            &spinner,
            crate::WasmProfile::IDE_COMPONENT,
            GuestPoolConfig {
                fuel_per_call: u64::MAX / 2,
                ..GuestPoolConfig::default()
            },
        )
        .expect("IDE_COMPONENT compiles");

        let epoch_handle = disp.epoch_handle();
        let done = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let done_bg = std::sync::Arc::clone(&done);
        let ticker = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(15));
            while !done_bg.load(std::sync::atomic::Ordering::Acquire) {
                epoch_handle.increment_epoch();
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
        });
        let err = disp
            .call_interface_func(
                "kayo:ide-provider/test@0.1.0",
                "spin",
                &[],
                u64::MAX / 2,
                4 * 1024 * 1024,
            )
            .expect_err("infinite loop must be interrupted by epoch");
        done.store(true, std::sync::atomic::Ordering::Release);
        ticker.join().expect("ticker thread");
        assert!(
            super::is_epoch_interrupted(&err),
            "expected epoch interrupt error, got: {err:?}"
        );

        let fuel_err = disp
            .call_interface_func(
                "kayo:ide-provider/test@0.1.0",
                "spin",
                &[],
                500,
                4 * 1024 * 1024,
            )
            .expect_err("tight fuel must exhaust");
        assert!(
            matches!(fuel_err, HookError::GuestResourceExhausted(_))
                && !super::is_epoch_interrupted(&fuel_err),
            "expected non-epoch GuestResourceExhausted, got: {fuel_err:?}"
        );
    }

    #[test]
    fn ide_profile_per_call_epoch_isolation_does_not_abort_sibling_call() {
        use std::sync::Arc;
        use std::sync::atomic::{AtomicBool, Ordering};

        let comp = encode_wat(
            r#"(component
                (core module $m
                    (func (export "spin") (result i32)
                        (loop $l (br $l))
                        (i32.const 0)
                    )
                    (func (export "work") (param $n i32) (result i32)
                        (local $i i32)
                        (local $acc i32)
                        (block $done
                            (loop $l
                                (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
                                (local.set $acc (i32.add (local.get $acc) (i32.const 1)))
                                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                                (br $l)
                            )
                        )
                        (local.get $acc)
                    )
                )
                (core instance $i (instantiate $m))
                (func $spin (result u32) (canon lift (core func $i "spin")))
                (func $work (param "n" u32) (result u32) (canon lift (core func $i "work")))
                (instance $p
                    (export "spin" (func $spin))
                    (export "work" (func $work))
                )
                (export "kayo:ide-provider/test@0.1.0" (instance $p))
            )"#,
        );
        let disp = Arc::new(
            WasmComponentDispatcher::from_wasm_bytes_with_profile(
                &comp,
                crate::WasmProfile::IDE_COMPONENT,
                GuestPoolConfig {
                    max_instances: 4,
                    fuel_per_call: u64::MAX / 2,
                    ..GuestPoolConfig::default()
                },
            )
            .expect("IDE_COMPONENT compiles"),
        );

        let cancel_a = Arc::new(AtomicBool::new(false));
        let cancel_b = Arc::new(AtomicBool::new(false));
        let disp_a = Arc::clone(&disp);
        let flag_a = Arc::clone(&cancel_a);
        let handle_a = std::thread::spawn(move || {
            disp_a.call_interface_func_cancellable(
                "kayo:ide-provider/test@0.1.0",
                "spin",
                &[],
                u64::MAX / 2,
                4 * 1024 * 1024,
                Some(flag_a),
            )
        });

        let disp_b = Arc::clone(&disp);
        let flag_b = Arc::clone(&cancel_b);
        let handle_b = std::thread::spawn(move || {
            disp_b.call_interface_func_cancellable(
                "kayo:ide-provider/test@0.1.0",
                "work",
                &[ComponentVal::U32(5_000_000)],
                u64::MAX / 2,
                4 * 1024 * 1024,
                Some(flag_b),
            )
        });

        std::thread::sleep(std::time::Duration::from_millis(5));
        cancel_a.store(true, Ordering::Release);
        let epoch_handle = disp.epoch_handle();
        for _ in 0..50 {
            epoch_handle.increment_epoch();
            std::thread::sleep(std::time::Duration::from_millis(1));
        }

        let res_a = handle_a.join().expect("thread A panicked");
        let res_b = handle_b.join().expect("thread B panicked");
        let err_a = res_a.expect_err("cancelled call A must abort");
        assert!(
            super::is_epoch_interrupted(&err_a),
            "expected epoch interrupt for call A, got: {err_a:?}"
        );
        assert_eq!(
            res_b.expect("uncancelled sibling call B must succeed"),
            ComponentVal::U32(5_000_000)
        );
    }

    #[test]
    fn component_pooling_allocator_status_and_memory_fallback_routing() {
        let comp = encode_wat(
            r#"(component
                (core module $m
                    (memory 1)
                    (func (export "small") (result i32) (i32.const 7))
                    (func (export "grow3") (result i32)
                        (memory.grow (i32.const 2))
                    )
                )
                (core instance $i (instantiate $m))
                (func $small (result u32) (canon lift (core func $i "small")))
                (func $grow3 (result s32) (canon lift (core func $i "grow3")))
                (instance $p
                    (export "small" (func $small))
                    (export "grow3" (func $grow3))
                )
                (export "kayo:test/pool@0.1.0" (instance $p))
            )"#,
        );
        let page = crate::guest::WASM_PAGE_BYTES;
        let config = GuestPoolConfig {
            max_instances: 2,
            max_memory_bytes: 4 * page,
            fallback_to_ondemand: true,
            ..GuestPoolConfig::default()
        };
        assert_eq!(config.per_instance_memory_bytes(), 2 * page);

        let disp = WasmComponentDispatcher::from_wasm_bytes(&comp, config).expect("compiles");
        assert_eq!(disp.uses_pooling_allocator(), crate::POOLING_ALLOCATOR_ENABLED);
        assert!(!disp.on_demand_tier_compiled(), "fallback tier must be lazy");

        assert_eq!(
            disp.call_interface_func("kayo:test/pool@0.1.0", "small", &[], 100_000, 2 * page)
                .expect("small pooled call succeeds"),
            ComponentVal::U32(7)
        );
        assert!(!disp.on_demand_tier_compiled());

        // Requesting more than per_instance_memory_bytes (3 pages > 2 pages, still <= 4-page pool)
        // routes to the lazy on-demand fallback engine and succeeds.
        assert_eq!(
            disp.call_interface_func("kayo:test/pool@0.1.0", "grow3", &[], 100_000, 3 * page)
                .expect("fallback tier accommodates 3-page request"),
            ComponentVal::S64(1)
        );
        assert_eq!(disp.on_demand_tier_compiled(), disp.uses_pooling_allocator());
        assert_eq!(disp.pool_memory_in_use(), 0);

        // On-demand-only config never builds a pooling allocator.
        let on_demand_only = WasmComponentDispatcher::from_wasm_bytes(
            &comp,
            GuestPoolConfig {
                max_instances: 0,
                max_memory_bytes: 4 * page,
                fallback_to_ondemand: true,
                ..GuestPoolConfig::default()
            },
        )
        .expect("on-demand only compiles");
        assert!(!on_demand_only.uses_pooling_allocator());
        assert!(!on_demand_only.on_demand_tier_compiled());
        assert_eq!(
            on_demand_only
                .call_interface_func("kayo:test/pool@0.1.0", "grow3", &[], 100_000, 3 * page)
                .expect("on-demand primary handles 3-page request"),
            ComponentVal::S64(1)
        );
        assert!(!on_demand_only.on_demand_tier_compiled());
    }

    #[test]
    fn pooled_memory_overflow_fails_closed_when_fallback_disabled() {
        let comp = encode_wat(
            r#"(component
                (core module $m
                    (memory 1)
                    (func (export "small") (result i32) (i32.const 9))
                    (func (export "grow3") (result i32)
                        (memory.grow (i32.const 2))
                    )
                )
                (core instance $i (instantiate $m))
                (func $small (result u32) (canon lift (core func $i "small")))
                (func $grow3 (result s32) (canon lift (core func $i "grow3")))
                (instance $p
                    (export "small" (func $small))
                    (export "grow3" (func $grow3))
                )
                (export "kayo:test/pool@0.1.0" (instance $p))
            )"#,
        );
        let page = crate::guest::WASM_PAGE_BYTES;
        let config = GuestPoolConfig {
            max_instances: 2,
            max_memory_bytes: 4 * page,
            fallback_to_ondemand: false,
            ..GuestPoolConfig::default()
        };
        assert_eq!(config.per_instance_memory_bytes(), 2 * page);

        let disp = WasmComponentDispatcher::from_wasm_bytes(&comp, config).expect("compiles");
        assert_eq!(disp.uses_pooling_allocator(), crate::POOLING_ALLOCATOR_ENABLED);
        assert_eq!(
            disp.call_interface_func("kayo:test/pool@0.1.0", "small", &[], 100_000, 2 * page)
                .expect("within per-instance limit succeeds"),
            ComponentVal::U32(9)
        );
        assert!(!disp.on_demand_tier_compiled());

        let result =
            disp.call_interface_func("kayo:test/pool@0.1.0", "grow3", &[], 100_000, 3 * page);
        if disp.uses_pooling_allocator() {
            assert!(
                matches!(result, Err(HookError::GuestResourceExhausted(_))),
                "pooled dispatcher with fallback_to_ondemand=false must fail closed, got: {result:?}"
            );
        } else {
            assert_eq!(result.expect("non-pooled primary runs on-demand"), ComponentVal::S64(1));
        }
        assert!(
            !disp.on_demand_tier_compiled(),
            "fallback engine must never compile when fallback_to_ondemand=false"
        );
        assert_eq!(disp.pool_memory_in_use(), 0);
    }

    #[test]
    fn linked_component_fallback_tier_preserves_providers() {
        let provider = std::sync::Arc::new(
            WasmComponentDispatcher::from_wasm_bytes(
                &encode_wat(
                    r#"(component
                        (core module $m
                            (func (export "add1") (param i32) (result i32)
                                (i32.add (local.get 0) (i32.const 1))
                            )
                        )
                        (core instance $i (instantiate $m))
                        (func $add1 (param "x" u32) (result u32) (canon lift (core func $i "add1")))
                        (instance $p (export "add1" (func $add1)))
                        (export "kayo:test/p@0.1.0" (instance $p))
                    )"#,
                ),
                GuestPoolConfig::default(),
            )
            .expect("provider compiles"),
        );
        let consumer = encode_wat(
            r#"(component
                (import "kayo:test/p@0.1.0" (instance $p
                    (export "add1" (func (param "x" u32) (result u32)))
                ))
                (core func $add1 (canon lower (func $p "add1")))
                (core module $m
                    (import "env" "add1" (func $f (param i32) (result i32)))
                    (func (export "run") (param i32) (result i32) (call $f (local.get 0)))
                )
                (core instance $env (export "add1" (func $add1)))
                (core instance $i (instantiate $m (with "env" (instance $env))))
                (func (export "run") (param "x" u32) (result u32)
                    (canon lift (core func $i "run"))
                )
            )"#,
        );
        let config = GuestPoolConfig {
            max_instances: 1,
            fallback_to_ondemand: true,
            ..GuestPoolConfig::default()
        };
        let linked = WasmComponentDispatcher::from_linked_components(&consumer, &[provider], config)
            .expect("linked compiles");
        assert_eq!(linked.uses_pooling_allocator(), crate::POOLING_ALLOCATOR_ENABLED);
        assert!(!linked.on_demand_tier_compiled());

        // Saturate pooled slots to force fallback tier compilation with stored providers.
        linked
            .active_calls
            .store(config.max_instances, std::sync::atomic::Ordering::SeqCst);
        let out = linked
            .invoke_typed(None, "run", &[ComponentVal::U32(41)])
            .expect("linked fallback tier runs");
        linked.active_calls.store(0, std::sync::atomic::Ordering::SeqCst);

        assert_eq!(out, ComponentVal::U32(42));
        assert_eq!(linked.on_demand_tier_compiled(), linked.uses_pooling_allocator());
    }

    #[test]
    fn epoch_handle_interrupts_lazily_initialized_fallback_engine() {
        let spinner = encode_wat(
            r#"(component
                (core module $m
                    (func (export "spin") (result i32)
                        (loop $l (br $l))
                        (i32.const 0)
                    )
                )
                (core instance $i (instantiate $m))
                (func $spin (result u32) (canon lift (core func $i "spin")))
                (instance $p (export "spin" (func $spin)))
                (export "kayo:ide-provider/test@0.1.0" (instance $p))
            )"#,
        );
        let page = crate::guest::WASM_PAGE_BYTES;
        let config = GuestPoolConfig {
            max_instances: 2,
            max_memory_bytes: 4 * page,
            fallback_to_ondemand: true,
            fuel_per_call: u64::MAX / 2,
        };
        let disp = WasmComponentDispatcher::from_wasm_bytes_with_profile(
            &spinner,
            crate::WasmProfile::IDE_COMPONENT,
            config,
        )
        .expect("IDE_COMPONENT compiles");

        // Obtain the epoch handle BEFORE the lazy fallback tier has been initialized.
        let epoch_handle = disp.epoch_handle();
        assert!(!disp.on_demand_tier_compiled());

        let done = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let done_bg = std::sync::Arc::clone(&done);
        let ticker = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(15));
            while !done_bg.load(std::sync::atomic::Ordering::Acquire) {
                epoch_handle.increment_epoch();
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
        });

        // Request > per_instance_memory_bytes (3 pages > 2 pages) to force fallback engine.
        let err = disp
            .call_interface_func(
                "kayo:ide-provider/test@0.1.0",
                "spin",
                &[],
                u64::MAX / 2,
                3 * page,
            )
            .expect_err("fallback spin must be interrupted by epoch handle");
        done.store(true, std::sync::atomic::Ordering::Release);
        ticker.join().expect("ticker thread");

        assert!(
            super::is_epoch_interrupted(&err),
            "expected epoch interrupt error on fallback tier, got: {err:?}"
        );
        assert_eq!(disp.on_demand_tier_compiled(), disp.uses_pooling_allocator());
    }

    #[test]
    fn clone_with_hook_tape_shares_compiled_tiers_and_pool_limits_with_independent_tape() {
        let comp = encode_wat(
            r#"(component
                (core module $m
                    (func (export "inc") (param i32) (result i32)
                        (i32.add (local.get 0) (i32.const 1))
                    )
                )
                (core instance $i (instantiate $m))
                (func $inc (param "x" u32) (result u32) (canon lift (core func $i "inc")))
                (instance $p (export "inc" (func $inc)))
                (export "kayo:test/math@0.1.0" (instance $p))
            )"#,
        );
        let config = GuestPoolConfig {
            max_instances: 1,
            fallback_to_ondemand: false,
            ..GuestPoolConfig::default()
        };
        let orig = WasmComponentDispatcher::from_wasm_bytes(&comp, config)
            .expect("compiles")
            .with_tape_mode(TapeMode::FullCassette);

        assert_eq!(
            orig.invoke_typed(Some("kayo:test/math@0.1.0"), "inc", &[ComponentVal::U32(41)])
                .expect("orig call"),
            ComponentVal::U32(42)
        );
        let cassette = orig.hook_tape().cassette().expect("recorded cassette");
        assert_eq!(cassette.calls.len(), 1);

        let replayer = orig.clone_with_hook_tape(SharedHookTape::replaying(cassette));
        assert!(std::sync::Arc::ptr_eq(&orig.primary, &replayer.primary));
        assert!(std::sync::Arc::ptr_eq(&orig.on_demand, &replayer.on_demand));
        assert!(std::sync::Arc::ptr_eq(&orig.on_demand_engine, &replayer.on_demand_engine));
        assert!(std::sync::Arc::ptr_eq(&orig.exports, &replayer.exports));
        assert!(std::sync::Arc::ptr_eq(&orig.wasm_bytes, &replayer.wasm_bytes));
        assert!(std::sync::Arc::ptr_eq(&orig.memory_pool, &replayer.memory_pool));
        assert!(std::sync::Arc::ptr_eq(&orig.active_calls, &replayer.active_calls));
        assert_eq!(orig.module_identity(), replayer.module_identity());
        assert_eq!(orig.runtime_digest(), replayer.runtime_digest());

        assert_eq!(
            replayer
                .invoke_typed(Some("kayo:test/math@0.1.0"), "inc", &[ComponentVal::U32(41)])
                .expect("replayed call"),
            ComponentVal::U32(42)
        );
        assert_eq!(replayer.hook_tape().finish_replay(), Ok(()));
        assert_eq!(replayer.invocation_count(), 0, "replay bypasses guest execution");

        // Recording on a clone does not affect the original's tape.
        let recorder = orig.clone_with_hook_tape(SharedHookTape::new(TapeMode::FullCassette));
        assert_eq!(
            recorder
                .invoke_typed(Some("kayo:test/math@0.1.0"), "inc", &[ComponentVal::U32(9)])
                .expect("recorder call"),
            ComponentVal::U32(10)
        );
        assert_eq!(recorder.hook_tape().snapshot().map(|s| s.total_calls), Some(1));
        assert_eq!(orig.hook_tape().snapshot().map(|s| s.total_calls), Some(1));

        // Pool max_instances ceiling is shared across clones.
        orig.active_calls
            .store(config.max_instances, std::sync::atomic::Ordering::SeqCst);
        let err = recorder
            .invoke_typed(Some("kayo:test/math@0.1.0"), "inc", &[ComponentVal::U32(1)])
            .expect_err("shared max_instances ceiling must apply to clones");
        assert!(matches!(err, HookError::GuestResourceExhausted(_)), "{err:?}");
        orig.active_calls.store(0, std::sync::atomic::Ordering::SeqCst);

        // WasmHookRuntime::clone_with_hook_tape delegates to Component without recompiling.
        let rt = WasmHookRuntime::from_wasm_bytes(&comp, config)
            .expect("loads")
            .with_tape_mode(TapeMode::FullCassette);
        let WasmHookRuntime::Component(ref disp) = rt else {
            panic!("expected component runtime");
        };
        assert_eq!(
            disp.invoke_typed(Some("kayo:test/math@0.1.0"), "inc", &[ComponentVal::U32(6)])
                .expect("rt call"),
            ComponentVal::U32(7)
        );
        let rt_cassette = rt.hook_tape().and_then(SharedHookTape::cassette).expect("cassette");
        let rt_replay = rt.clone_with_hook_tape(SharedHookTape::replaying(rt_cassette));
        let WasmHookRuntime::Component(ref replay_disp) = rt_replay else {
            panic!("expected component runtime");
        };
        assert!(std::sync::Arc::ptr_eq(&disp.primary, &replay_disp.primary));
        assert_eq!(
            replay_disp
                .invoke_typed(Some("kayo:test/math@0.1.0"), "inc", &[ComponentVal::U32(6)])
                .expect("rt replay call"),
            ComponentVal::U32(7)
        );
        assert_eq!(rt_replay.finish_replay(), Ok(()));
        assert_eq!(rt.tape_snapshot().map(|s| s.total_calls), Some(1));
    }
}
