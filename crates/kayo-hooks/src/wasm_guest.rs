//! Deterministic WebAssembly Core ABI v1 guest hook dispatcher powered by `wasmtime`.
//!
//! # Guest Plugin ABI (v1)
//!
//! A compiled `.wasm` hook plugin module must be self-contained (zero host imports) and export:
//!
//! - `memory`: linear memory used to exchange request/response buffers with the host.
//! - `kayo_alloc(len: i32) -> i32`: allocates `len` bytes in linear memory and returns the
//!   non-negative byte offset (`< 0` signals allocation failure).
//! - `kayo_hook_call(entry_index: i32, req_ptr: i32, req_len: i32) -> i64`: executes hook entry
//!   `entry_index` on the ABI-encoded request slice `[req_ptr .. req_ptr + req_len]` and returns:
//!   - `0`: unreduced / `None` (the host synthesizes the canonical ABI v1 `None` response `[1, 0]`).
//!   - `< 0`: guest-reported error code (mapped to [`HookError::GuestTrap`]).
//!   - `> 0`: packed `((resp_ptr as u64) << 32) | (resp_len as u64)` pointing to the ABI v1
//!     encoded response payload inside linear memory.
//!
//! Every call executes inside a fresh isolated [`wasmtime::Store`] bounded by
//! [`GuestPoolConfig::fuel_per_call`], by [`GuestPoolConfig::per_instance_memory_bytes`] summed
//! over all of its memories, and by the dispatcher-wide [`GuestPoolConfig::max_memory_bytes`]
//! budget shared by concurrent calls on every allocation tier,
//! preventing any cross-call mutable state leakage (with `pulley32` fallback on `wasm32`).
//!
//! Compilation is cached as a [`wasmtime::InstancePre`] per allocation tier. With the
//! `pooling-allocator` feature (non-`wasm` targets) the pooled tier runs on a Wasmtime pooling
//! allocator sized from [`GuestPoolConfig`], and the on-demand fallback tier is compiled lazily
//! on first use. Modules are only ever compiled from source bytes, never deserialized.

use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use wasmtime::{Engine, ExternType, InstancePre, Linker, Memory, Module, Store, ValType};

use crate::guest::{
    CORE_ENGINE_PROFILE, EntryIndex, GUEST_ENGINE_ID, GuestAllocationStrategy, GuestCallResponse,
    GuestHookDispatch, GuestPoolConfig, guest_module_identity, guest_runtime_digest,
};
use crate::tape::{CallOutcome, HookOp, SharedHookTape, TapeCall, TapeMode};
use crate::wasm_limits::{ByteBudget, CallAccount, GuestLimits, classify_wasmtime_error};
use crate::wasm_profile::WasmProfile;
use crate::{ComponentVal, HookError};

/// Required linear memory export name for guest hook modules.
pub const GUEST_MEMORY_EXPORT: &str = "memory";

/// Required guest allocator export name (`(i32) -> i32`).
pub const GUEST_ALLOC_EXPORT: &str = "kayo_alloc";

/// Required guest hook entry point export name (`(i32, i32, i32) -> i64`).
pub const GUEST_HOOK_CALL_EXPORT: &str = "kayo_hook_call";

const ABI_V1_NONE_RESPONSE: [u8; 2] = [1, 0];

struct GuestStoreState {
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

/// One compiled allocation tier: an engine and the module pre-instantiated against it.
struct CoreTier {
    engine: Engine,
    instance_pre: InstancePre<GuestStoreState>,
}

impl CoreTier {
    fn compile(engine: Engine, wasm_bytes: &[u8]) -> Result<Self, HookError> {
        let module = Module::new(&engine, wasm_bytes)
            .map_err(|err| HookError::Host(format!("invalid wasm guest module: {err}")))?;
        validate_guest_abi(&module)?;
        let instance_pre = Linker::<GuestStoreState>::new(&engine)
            .instantiate_pre(&module)
            .map_err(|err| classify_wasmtime_error(&err))?;
        Ok(Self {
            engine,
            instance_pre,
        })
    }
}

/// Deterministic `wasmtime` Core ABI v1 implementation of [`GuestHookDispatch`].
///
/// Compiles a `.wasm` binary once at construction time with `consume_fuel(true)` and
/// `cranelift_nan_canonicalization(true)` (and `pulley32` on `wasm32`), and services each
/// [`GuestHookDispatch::invoke`] call inside a fresh, fuel-metered, memory-limited
/// [`wasmtime::Store`] instantiated from a cached [`InstancePre`].
pub struct WasmGuestDispatcher {
    primary: Arc<CoreTier>,
    primary_is_pooled: bool,
    on_demand: Arc<OnceLock<Result<CoreTier, HookError>>>,
    config: GuestPoolConfig,
    wasm_bytes: Arc<[u8]>,
    module_identity: [u8; 32],
    runtime_digest: [u8; 32],
    supported_entries: Option<BTreeSet<EntryIndex>>,
    memory_pool: Arc<ByteBudget>,
    active_calls: Arc<AtomicU32>,
    invocations: AtomicU64,
    tape: SharedHookTape,
}

impl fmt::Debug for WasmGuestDispatcher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasmGuestDispatcher")
            .field("config", &self.config)
            .field("primary_is_pooled", &self.primary_is_pooled)
            .field("on_demand_compiled", &self.on_demand.get().is_some())
            .field("supported_entries", &self.supported_entries)
            .field("active_calls", &self.active_calls.load(Ordering::Relaxed))
            .field("invocations", &self.invocations.load(Ordering::Relaxed))
            .field("tape_mode", &self.tape.mode())
            .finish_non_exhaustive()
    }
}

impl WasmGuestDispatcher {
    /// Compiles and validates a WebAssembly hook plugin from raw `.wasm` bytes.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] if `config` is invalid, or [`HookError::Host`] if
    /// `wasm_bytes` is not a valid WebAssembly binary, requires host imports, or does not export
    /// the required Guest Plugin ABI (`memory`, `kayo_alloc`, `kayo_hook_call`).
    pub fn from_wasm_bytes(wasm_bytes: &[u8], config: GuestPoolConfig) -> Result<Self, HookError> {
        config.validate()?;

        let (primary, primary_is_pooled) = compile_primary_tier(wasm_bytes, &config)?;
        let module_identity =
            guest_module_identity(GUEST_ENGINE_ID, CORE_ENGINE_PROFILE, &[wasm_bytes]);

        Ok(Self {
            primary: Arc::new(primary),
            primary_is_pooled,
            on_demand: Arc::new(OnceLock::new()),
            config,
            wasm_bytes: Arc::from(wasm_bytes),
            module_identity,
            runtime_digest: guest_runtime_digest(module_identity, &config, &[]),
            supported_entries: None,
            memory_pool: Arc::new(ByteBudget::new(config.max_memory_bytes)),
            active_calls: Arc::new(AtomicU32::new(0)),
            invocations: AtomicU64::new(0),
            tape: SharedHookTape::default(),
        })
    }

    /// Returns the [`crate::guest_runtime_digest`] of this dispatcher.
    #[must_use]
    pub const fn runtime_digest(&self) -> [u8; 32] {
        self.runtime_digest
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

    fn tier(&self, strategy: GuestAllocationStrategy) -> Result<&CoreTier, HookError> {
        if !self.primary_is_pooled || strategy == GuestAllocationStrategy::Pooled {
            return Ok(&self.primary);
        }
        self.on_demand
            .get_or_init(|| CoreTier::compile(WasmProfile::CORE.engine()?, &self.wasm_bytes))
            .as_ref()
            .map_err(Clone::clone)
    }

    /// Returns the raw `.wasm` module bytes.
    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        &self.wasm_bytes
    }

    /// Returns the cache identity of this module (bytes, engine id and profile, Wasmtime
    /// version); see [`crate::guest_module_identity`].
    #[must_use]
    pub const fn module_identity(&self) -> [u8; 32] {
        self.module_identity
    }

    /// Reads, compiles, and validates a WebAssembly hook plugin from a `.wasm` file on disk.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::Host`] if reading the file fails or module validation fails, or
    /// [`HookError::DomainError`] if `config` is invalid.
    pub fn from_wasm_file(path: &Path, config: GuestPoolConfig) -> Result<Self, HookError> {
        let bytes = fs::read(path).map_err(|err| {
            HookError::Host(format!(
                "failed to read wasm guest module `{}`: {err}",
                path.display()
            ))
        })?;
        Self::from_wasm_bytes(&bytes, config)
    }

    /// Restricts [`GuestHookDispatch::supports_entry`] to the specified set of [`EntryIndex`] values.
    #[must_use]
    pub fn with_supported_entries(
        mut self,
        entries: impl IntoIterator<Item = EntryIndex>,
    ) -> Self {
        self.supported_entries = Some(entries.into_iter().collect());
        self
    }

    /// Returns the total number of guest hook calls attempted on this dispatcher.
    #[must_use]
    pub fn invocation_count(&self) -> u64 {
        self.invocations.load(Ordering::Relaxed)
    }

    /// Replaces the hook tape with an empty recorder for `mode`.
    pub fn set_tape_mode(&mut self, mode: TapeMode) {
        self.tape = SharedHookTape::new(mode);
    }

    /// Returns this dispatcher recording every [`GuestHookDispatch::invoke`] call of a
    /// supported entry, including one that fails, under `mode`.
    #[must_use]
    pub fn with_tape_mode(mut self, mode: TapeMode) -> Self {
        self.set_tape_mode(mode);
        self
    }

    /// Replaces the hook tape.
    pub fn set_hook_tape(&mut self, tape: SharedHookTape) {
        self.tape = tape;
    }

    /// Returns a lightweight clone sharing the compiled tiers, module bytes, and pool limits
    /// with `self`, but bound to `tape`.
    #[must_use]
    pub fn clone_with_hook_tape(&self, tape: SharedHookTape) -> Self {
        Self {
            primary: Arc::clone(&self.primary),
            primary_is_pooled: self.primary_is_pooled,
            on_demand: Arc::clone(&self.on_demand),
            config: self.config,
            wasm_bytes: Arc::clone(&self.wasm_bytes),
            module_identity: self.module_identity,
            runtime_digest: self.runtime_digest,
            supported_entries: self.supported_entries.clone(),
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

    /// Borrows the pool configuration governing this dispatcher.
    #[must_use]
    pub const fn pool_config_ref(&self) -> &GuestPoolConfig {
        &self.config
    }
}

impl GuestHookDispatch for WasmGuestDispatcher {
    fn pool_config(&self) -> &GuestPoolConfig {
        &self.config
    }

    fn engine_identity(&self) -> &'static str {
        GUEST_ENGINE_ID
    }

    fn module_identity(&self) -> Option<[u8; 32]> {
        Some(self.module_identity)
    }

    fn runtime_digest(&self) -> Option<[u8; 32]> {
        Some(self.runtime_digest)
    }

    fn supports_entry(&self, entry: EntryIndex) -> bool {
        if i32::try_from(entry.0).is_err() {
            return false;
        }
        self.supported_entries
            .as_ref()
            .is_none_or(|allowed| allowed.contains(&entry))
    }

    fn invoke(
        &self,
        entry: EntryIndex,
        request_payload: &[u8],
    ) -> Result<GuestCallResponse, HookError> {
        if !self.supports_entry(entry) {
            return Err(HookError::UnknownHook(format!("guest entry {}", entry.0)));
        }
        if !self.tape.is_recording() && !self.tape.is_replaying() {
            return self.run(entry, request_payload).0;
        }
        let op = HookOp::CoreEntry(entry);
        let args = vec![ComponentVal::Bytes(request_payload.to_vec())];
        if let Some(recorded) = self.tape.replay_next(self.module_identity, &op, &args) {
            return match recorded?.into_result()? {
                ComponentVal::Bytes(payload) => Ok(GuestCallResponse {
                    payload,
                    strategy_used: GuestAllocationStrategy::Pooled,
                }),
                other => Err(HookError::Host(format!(
                    "recorded result of guest entry {} is not a byte payload: {other:?}",
                    entry.0
                ))),
            };
        }
        let (result, fuel_used) = self.run(entry, request_payload);
        self.tape.record_call(TapeCall {
            module_digest: self.module_identity,
            op,
            args,
            outcome: call_outcome(result.clone()),
            fuel_used,
        })?;
        result
    }
}

fn call_outcome(result: Result<GuestCallResponse, HookError>) -> CallOutcome {
    result
        .map(|response| ComponentVal::Bytes(response.payload))
        .into()
}

impl WasmGuestDispatcher {
    /// Runs a recorded call in a fresh store without the hook tape.
    pub(crate) fn rerun(&self, call: &TapeCall) -> CallOutcome {
        match (&call.op, call.args.as_slice()) {
            (HookOp::CoreEntry(entry), [ComponentVal::Bytes(payload)])
                if self.supports_entry(*entry) =>
            {
                call_outcome(self.run(*entry, payload).0)
            }
            _ => CallOutcome::HostError(format!("`{}` is not a call of a core module", call.op)),
        }
    }

    /// Runs `entry` without the hook tape and returns its result and the fuel it used.
    fn run(
        &self,
        entry: EntryIndex,
        request_payload: &[u8],
    ) -> (Result<GuestCallResponse, HookError>, u64) {
        let mut fuel = self.config.fuel_per_call;
        let result = self.run_with_fuel(entry, request_payload, &mut fuel);
        (result, self.config.fuel_per_call.saturating_sub(fuel))
    }

    /// Runs `entry` in a fresh store with a budget of `fuel`, which is left at the unspent amount
    /// whether or not the call succeeds.
    fn run_with_fuel(
        &self,
        entry: EntryIndex,
        request_payload: &[u8],
        fuel: &mut u64,
    ) -> Result<GuestCallResponse, HookError> {
        let entry_i32 = i32::try_from(entry.0)
            .map_err(|_| HookError::UnknownHook(format!("guest entry {}", entry.0)))?;

        let prev_active = self.active_calls.fetch_add(1, Ordering::AcqRel);
        let _active_guard = ActiveCallGuard {
            counter: &self.active_calls,
        };
        let strategy_used = self.config.select_strategy(prev_active)?;

        let memory_limit = self.config.per_instance_memory_bytes();
        if request_payload.len() > memory_limit {
            return Err(HookError::GuestResourceExhausted(format!(
                "guest request payload ({} bytes) exceeds per-instance memory limit ({memory_limit} bytes)",
                request_payload.len()
            )));
        }
        let req_len_i32 = i32::try_from(request_payload.len()).map_err(|_| {
            HookError::GuestResourceExhausted("guest request payload exceeds i32::MAX".into())
        })?;

        let tier = self.tier(strategy_used)?;
        self.invocations.fetch_add(1, Ordering::Relaxed);

        let account = CallAccount::new(memory_limit, Arc::clone(&self.memory_pool));
        let limits = GuestLimits::single(account);
        let mut store = Store::try_new(&tier.engine, GuestStoreState { limits })
            .map_err(|e| classify_wasmtime_error(&e))?;
        store.limiter(|state| &mut state.limits);
        store
            .set_fuel(*fuel)
            .map_err(|err| classify_wasmtime_error(&err))?;

        let called = call_guest(&mut store, tier, (entry_i32, req_len_i32), request_payload, memory_limit);
        *fuel = store
            .get_fuel()
            .map_err(|err| classify_wasmtime_error(&err))?;
        Ok(GuestCallResponse {
            payload: called?,
            strategy_used,
        })
    }
}

fn call_guest(
    store: &mut Store<GuestStoreState>,
    tier: &CoreTier,
    (entry_i32, req_len_i32): (i32, i32),
    request_payload: &[u8],
    memory_limit: usize,
) -> Result<Vec<u8>, HookError> {
    let instance = tier
        .instance_pre
        .instantiate(&mut *store)
        .map_err(|err| classify_wasmtime_error(&err))?;

    let memory = instance
        .get_memory(&mut *store, GUEST_MEMORY_EXPORT)
        .ok_or_else(|| {
            HookError::Host(format!(
                "wasm guest module missing linear memory export `{GUEST_MEMORY_EXPORT}`"
            ))
        })?;
    let alloc_fn = instance
        .get_typed_func::<i32, i32>(&mut *store, GUEST_ALLOC_EXPORT)
        .map_err(|err| classify_wasmtime_error(&err))?;
    let call_fn = instance
        .get_typed_func::<(i32, i32, i32), i64>(&mut *store, GUEST_HOOK_CALL_EXPORT)
        .map_err(|err| classify_wasmtime_error(&err))?;

    let req_ptr_i32 = alloc_fn
        .call(&mut *store, req_len_i32)
        .map_err(|err| classify_wasmtime_error(&err))?;
    let req_ptr = usize::try_from(req_ptr_i32).map_err(|_| {
        HookError::GuestResourceExhausted(format!(
            "guest `{GUEST_ALLOC_EXPORT}({req_len_i32})` failed with code {req_ptr_i32}"
        ))
    })?;

    if !request_payload.is_empty() {
        memory
            .write(&mut *store, req_ptr, request_payload)
            .map_err(|err| {
                HookError::GuestTrap(format!(
                    "failed to write {req_len_i32}-byte request at guest offset {req_ptr}: {err}"
                ))
            })?;
    }

    let packed = call_fn
        .call(&mut *store, (entry_i32, req_ptr_i32, req_len_i32))
        .map_err(|err| classify_wasmtime_error(&err))?;

    read_packed_guest_response(store, memory, packed, memory_limit)
}

fn read_packed_guest_response(
    store: &Store<GuestStoreState>,
    memory: Memory,
    packed: i64,
    memory_limit: usize,
) -> Result<Vec<u8>, HookError> {
    if packed == 0 {
        return Ok(ABI_V1_NONE_RESPONSE.to_vec());
    }
    if packed < 0 {
        return Err(HookError::GuestTrap(format!(
            "guest `{GUEST_HOOK_CALL_EXPORT}` returned error code {packed}"
        )));
    }

    let packed_u64 = u64::try_from(packed).map_err(|_| {
        HookError::GuestTrap(format!("invalid negative packed guest return {packed}"))
    })?;
    let resp_ptr = usize::try_from(packed_u64 >> 32).map_err(|_| {
        HookError::GuestTrap("guest response pointer overflows host usize".into())
    })?;
    let resp_len = usize::try_from(packed_u64 & 0xFFFF_FFFF).map_err(|_| {
        HookError::GuestTrap("guest response length overflows host usize".into())
    })?;

    if resp_len > memory_limit {
        return Err(HookError::GuestResourceExhausted(format!(
            "guest response length ({resp_len} bytes) exceeds per-instance memory limit ({memory_limit} bytes)"
        )));
    }

    if resp_len == 0 {
        return Ok(Vec::new());
    }
    let bytes = resp_ptr
        .checked_add(resp_len)
        .and_then(|end| memory.data(store).get(resp_ptr..end))
        .ok_or_else(|| {
            HookError::GuestTrap(format!(
                "guest response [{resp_ptr}, +{resp_len}) lies outside linear memory ({} bytes)",
                memory.data_size(store)
            ))
        })?;
    Ok(bytes.to_vec())
}

fn validate_guest_abi(module: &Module) -> Result<(), HookError> {
    if let Some(import) = module.imports().next() {
        return Err(HookError::Host(format!(
            "wasm guest module must not require host imports (found `{}::{}`)",
            import.module(),
            import.name()
        )));
    }

    match module.get_export(GUEST_MEMORY_EXPORT) {
        Some(ExternType::Memory(_)) => {}
        Some(_) => {
            return Err(HookError::Host(format!(
                "wasm guest export `{GUEST_MEMORY_EXPORT}` must be a linear memory"
            )));
        }
        None => {
            return Err(HookError::Host(format!(
                "wasm guest module missing required export `{GUEST_MEMORY_EXPORT}`"
            )));
        }
    }

    match module.get_export(GUEST_ALLOC_EXPORT) {
        Some(ExternType::Func(func_ty))
            if matches!(func_ty.params().collect::<Vec<_>>().as_slice(), [ValType::I32])
                && matches!(
                    func_ty.results().collect::<Vec<_>>().as_slice(),
                    [ValType::I32]
                ) => {}
        Some(_) => {
            return Err(HookError::Host(format!(
                "wasm guest export `{GUEST_ALLOC_EXPORT}` must have signature (i32) -> i32"
            )));
        }
        None => {
            return Err(HookError::Host(format!(
                "wasm guest module missing required export `{GUEST_ALLOC_EXPORT}`"
            )));
        }
    }

    match module.get_export(GUEST_HOOK_CALL_EXPORT) {
        Some(ExternType::Func(func_ty))
            if matches!(
                func_ty.params().collect::<Vec<_>>().as_slice(),
                [ValType::I32, ValType::I32, ValType::I32]
            ) && matches!(
                func_ty.results().collect::<Vec<_>>().as_slice(),
                [ValType::I64]
            ) => {}
        Some(_) => {
            return Err(HookError::Host(format!(
                "wasm guest export `{GUEST_HOOK_CALL_EXPORT}` must have signature (i32, i32, i32) -> i64"
            )));
        }
        None => {
            return Err(HookError::Host(format!(
                "wasm guest module missing required export `{GUEST_HOOK_CALL_EXPORT}`"
            )));
        }
    }

    Ok(())
}

/// Pooling-allocator engine whose slots mirror the per-call [`GuestLimits`]: one memory of at
/// most [`GuestPoolConfig::per_instance_memory_bytes`] and the default table caps per instance.
#[cfg(all(feature = "pooling-allocator", not(target_family = "wasm")))]
fn build_pooling_core_engine(config: &GuestPoolConfig) -> Result<Engine, HookError> {
    use crate::guest::{DEFAULT_MAX_TABLE_ELEMENTS, DEFAULT_MAX_TABLES};

    let memory_bytes = config.per_instance_memory_bytes();
    let tables_per_instance = u32::try_from(DEFAULT_MAX_TABLES).unwrap_or(u32::MAX);
    let mut pool = wasmtime::PoolingAllocationConfig::default();
    pool.total_core_instances(config.max_instances)
        .total_memories(config.max_instances)
        .total_tables(config.max_instances.saturating_mul(tables_per_instance))
        .max_memories_per_module(1)
        .max_tables_per_module(tables_per_instance)
        .table_elements(DEFAULT_MAX_TABLE_ELEMENTS)
        .max_memory_size(memory_bytes);
    let mut cfg = WasmProfile::CORE.wasmtime_config()?;
    cfg.memory_reservation(u64::try_from(memory_bytes).unwrap_or(u64::MAX));
    cfg.allocation_strategy(pool);
    crate::wasm_profile::engine_from_config(&cfg)
}

fn compile_primary_tier(
    wasm_bytes: &[u8],
    config: &GuestPoolConfig,
) -> Result<(CoreTier, bool), HookError> {
    #[cfg(all(feature = "pooling-allocator", not(target_family = "wasm")))]
    if config.max_instances > 0 {
        return Ok((CoreTier::compile(build_pooling_core_engine(config)?, wasm_bytes)?, true));
    }
    let _ = config;
    Ok((CoreTier::compile(WasmProfile::CORE.engine()?, wasm_bytes)?, false))
}

#[cfg(test)]
mod tests {
    use super::{WasmGuestDispatcher, classify_wasmtime_error};
    use crate::tape::{
        CallOutcome, HookCallRepro, HookCassette, SharedHookTape, TapeCall, TapeEntry, TapeMode,
        TapeValue, empty_stream_digest, hash_args, hash_ret, verify_ackermann_congruence,
    };
    use crate::{HookError, HookPurity, WasmHookRuntime};
    use crate::guest::{EntryIndex, GuestAllocationStrategy, GuestHookDispatch, GuestPoolConfig, WASM_PAGE_BYTES};

    fn push_uleb128(buf: &mut Vec<u8>, mut value: u32) {
        loop {
            let mut byte = (value & 0x7F) as u8;
            value >>= 7;
            if value != 0 {
                byte |= 0x80;
            }
            buf.push(byte);
            if value == 0 {
                break;
            }
        }
    }

    fn push_sleb128_i64(buf: &mut Vec<u8>, mut value: i64) {
        loop {
            let byte = u8::try_from(value & 0x7F).expect("7-bit value fits in u8");
            value >>= 7;
            let done = (value == 0 && (byte & 0x40) == 0) || (value == -1 && (byte & 0x40) != 0);
            if done {
                buf.push(byte);
                break;
            }
            buf.push(byte | 0x80);
        }
    }

    fn push_section(wasm: &mut Vec<u8>, section_id: u8, payload: &[u8]) {
        wasm.push(section_id);
        let len = u32::try_from(payload.len()).expect("section fits in u32");
        push_uleb128(wasm, len);
        wasm.extend_from_slice(payload);
    }

    fn push_name(buf: &mut Vec<u8>, name: &str) {
        let len = u32::try_from(name.len()).expect("name fits in u32");
        push_uleb128(buf, len);
        buf.extend_from_slice(name.as_bytes());
    }

    fn push_func_body(code_sec: &mut Vec<u8>, locals: &[(u32, u8)], body: &[u8]) {
        let mut func = Vec::new();
        let local_groups = u32::try_from(locals.len()).expect("local groups fit in u32");
        push_uleb128(&mut func, local_groups);
        for &(count, val_ty) in locals {
            push_uleb128(&mut func, count);
            func.push(val_ty);
        }
        func.extend_from_slice(body);
        func.push(0x0B); // end
        let func_len = u32::try_from(func.len()).expect("func body fits in u32");
        push_uleb128(code_sec, func_len);
        code_sec.extend_from_slice(&func);
    }

    /// Assembles a valid WebAssembly 1.0 module with `memory` (1 page), bump allocator `kayo_alloc`,
    /// a custom `kayo_hook_call(entry: i32, req_ptr: i32, req_len: i32) -> i64` body, and an
    /// optional active data segment at offset 64.
    fn build_guest_wasm_module(call_locals: &[(u32, u8)], call_body: &[u8], data_at_64: &[u8]) -> Vec<u8> {
        let mut wasm = Vec::new();
        wasm.extend_from_slice(&[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]);

        // Type section:
        //   0: (i32) -> (i32)
        //   1: (i32, i32, i32) -> (i64)
        let type_sec = vec![
            0x02,
            0x60, 0x01, 0x7F, 0x01, 0x7F,
            0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x01, 0x7E,
        ];
        push_section(&mut wasm, 1, &type_sec);

        // Function section: func 0 -> type 0, func 1 -> type 1
        push_section(&mut wasm, 3, &[0x02, 0x00, 0x01]);

        // Memory section: 1 memory, min 1 page (no max)
        push_section(&mut wasm, 5, &[0x01, 0x00, 0x01]);

        // Global section: mutable i32 $heap = 1024
        push_section(&mut wasm, 6, &[0x01, 0x7F, 0x01, 0x41, 0x80, 0x08, 0x0B]);

        // Export section: memory, kayo_alloc, kayo_hook_call
        let mut export_sec = vec![0x03];
        push_name(&mut export_sec, "memory");
        export_sec.extend_from_slice(&[0x02, 0x00]);
        push_name(&mut export_sec, "kayo_alloc");
        export_sec.extend_from_slice(&[0x00, 0x00]);
        push_name(&mut export_sec, "kayo_hook_call");
        export_sec.extend_from_slice(&[0x00, 0x01]);
        push_section(&mut wasm, 7, &export_sec);

        // Code section:
        let mut code_sec = vec![0x02];
        // func 0: kayo_alloc(len: i32) -> i32 (bump allocator from global 0)
        let alloc_body = [
            0x23, 0x00, // global.get 0
            0x22, 0x01, // local.tee 1
            0x20, 0x00, // local.get 0
            0x6A, // i32.add
            0x24, 0x00, // global.set 0
            0x20, 0x01, // local.get 1
        ];
        push_func_body(&mut code_sec, &[(1, 0x7F)], &alloc_body);
        // func 1: kayo_hook_call
        push_func_body(&mut code_sec, call_locals, call_body);
        push_section(&mut wasm, 10, &code_sec);

        // Data section: optional active segment at offset 64
        if !data_at_64.is_empty() {
            let mut data_sec = vec![0x01, 0x00, 0x41, 0xC0, 0x00, 0x0B];
            let data_len = u32::try_from(data_at_64.len()).expect("data fits in u32");
            push_uleb128(&mut data_sec, data_len);
            data_sec.extend_from_slice(data_at_64);
            push_section(&mut wasm, 11, &data_sec);
        }

        wasm
    }

    /// Guest that:
    /// - entry 0: checks `req_len > 0 && memory[req_ptr] == 1`, then returns static ABI v1 `Int(42)`
    /// - entry 1: returns `0` (`None` / unreduced)
    /// - entry 2: returns `-7` (guest error)
    /// - entry 3: increments linear-memory counter at offset 0 and stores it in byte 0 of a 1-byte
    ///   response at offset 32 (proves fresh isolated Store per call -> always returns `[1]`)
    fn build_concrete_dispatch_wasm() -> Vec<u8> {
        // ABI v1 response: version=1, tag=1 (Some), val_tag=1 (Int), len=2u32_le, "42"
        let response_int_42: &[u8] = &[1, 1, 1, 2, 0, 0, 0, b'4', b'2'];
        let packed_42 = (64_i64 << 32) | i64::try_from(response_int_42.len()).expect("len");
        let packed_counter = (32_i64 << 32) | 1_i64;

        let mut body = Vec::new();
        // if entry == 1 { return 0; }
        body.extend_from_slice(&[
            0x20, 0x00, // local.get 0 (entry)
            0x41, 0x01, // i32.const 1
            0x46, // i32.eq
            0x04, 0x40, // if
            0x42, 0x00, // i64.const 0
            0x0F, // return
            0x0B, // end
        ]);
        // if entry == 2 { return -7; }
        body.extend_from_slice(&[
            0x20, 0x00, // local.get 0
            0x41, 0x02, // i32.const 2
            0x46, // i32.eq
            0x04, 0x40, // if
            0x42, 0x79, // i64.const -7 (0x79 = -7 in 7-bit sleb128)
            0x0F, // return
            0x0B, // end
        ]);
        // if entry == 3 { mem[0] += 1; mem[32] = mem[0]; return (32 << 32) | 1; }
        body.extend_from_slice(&[
            0x20, 0x00, // local.get 0
            0x41, 0x03, // i32.const 3
            0x46, // i32.eq
            0x04, 0x40, // if
            0x41, 0x00, // addr 0
            0x41, 0x00, // addr 0
            0x2D, 0x00, 0x00, // i32.load8_u align=0 offset=0
            0x41, 0x01, // i32.const 1
            0x6A, // i32.add
            0x3A, 0x00, 0x00, // i32.store8 align=0 offset=0
            0x41, 0x20, // addr 32
            0x41, 0x00, // addr 0
            0x2D, 0x00, 0x00, // i32.load8_u
            0x3A, 0x00, 0x00, // i32.store8
            0x42,
        ]);
        push_sleb128_i64(&mut body, packed_counter);
        body.extend_from_slice(&[
            0x0F, // return
            0x0B, // end
        ]);
        // Verify req_len > 0 && memory[req_ptr] == 1, else return -1
        body.extend_from_slice(&[
            0x20, 0x02, // local.get 2 (req_len)
            0x45, // i32.eqz
            0x04, 0x40, // if
            0x42, 0x7F, // i64.const -1
            0x0F, // return
            0x0B, // end
            0x20, 0x01, // local.get 1 (req_ptr)
            0x2D, 0x00, 0x00, // i32.load8_u
            0x41, 0x01, // i32.const 1
            0x47, // i32.ne
            0x04, 0x40, // if
            0x42, 0x7E, // i64.const -2
            0x0F, // return
            0x0B, // end
            0x42,
        ]);
        push_sleb128_i64(&mut body, packed_42);

        build_guest_wasm_module(&[], &body, response_int_42)
    }

    /// Pure echo guest: every entry returns its request bytes unchanged.
    fn build_echo_wasm() -> Vec<u8> {
        let body = [
            0x20, 0x01, // local.get 1 (req_ptr)
            0xAD, // i64.extend_i32_u
            0x42, 0x20, // i64.const 32
            0x86, // i64.shl
            0x20, 0x02, // local.get 2 (req_len)
            0xAD, // i64.extend_i32_u
            0x84, // i64.or
        ];
        build_guest_wasm_module(&[], &body, &[])
    }

    fn echo_runtime(mode: TapeMode) -> WasmHookRuntime {
        WasmHookRuntime::from_wasm_bytes(&build_echo_wasm(), GuestPoolConfig::default())
            .expect("echo guest loads")
            .with_tape_mode(mode)
    }

    fn call_echo(runtime: &WasmHookRuntime, entry: u32, request: &[u8]) -> Result<Vec<u8>, HookError> {
        let WasmHookRuntime::CoreModule(guest) = runtime else {
            panic!("echo guest is a core module");
        };
        guest.invoke(EntryIndex(entry), request).map(|resp| resp.payload)
    }

    /// Deterministic call sequence: 12 calls over 2 entries x 3 distinct requests.
    fn run_echo_workload(runtime: &WasmHookRuntime) {
        for i in 0_u8..12 {
            let request = [1, i % 3, 0xEE];
            let payload = call_echo(runtime, u32::from(i % 2), &request).expect("echo succeeds");
            assert_eq!(payload, request);
        }
    }

    #[test]
    fn runtime_tapes_real_pure_guest_calls_in_every_mode() {
        let untaped = echo_runtime(TapeMode::default());
        run_echo_workload(&untaped);
        assert_eq!(untaped.tape_mode(), TapeMode::Untaped);
        assert_eq!(untaped.hook_purity(), HookPurity::Pure);
        assert_eq!(untaped.tape_digest(), None);
        assert_eq!(untaped.take_tape_snapshot(), None);

        let ring = echo_runtime(TapeMode::RingStream { capacity: 4 });
        let dedup = echo_runtime(TapeMode::DedupTable);
        let full = echo_runtime(TapeMode::FullCassette);
        for runtime in [&ring, &dedup, &full] {
            run_echo_workload(runtime);
        }

        let cassette = full.tape_snapshot().expect("taped");
        assert_eq!(cassette.total_calls, 12);
        assert_eq!(cassette.entries.len(), 12);
        verify_ackermann_congruence(&cassette.entries).expect("echo guest is congruent");
        for (i, entry) in (0_u8..).zip(&cassette.entries) {
            let request = [1, i % 3, 0xEE];
            assert_eq!(entry.fn_id, u32::from(i % 2));
            assert_eq!(entry.args_hash, hash_args(&request));
            assert_eq!(entry.ret_hash, hash_ret(&request));
            assert!(entry.fuel_used > 0 && entry.fuel_used < GuestPoolConfig::default().fuel_per_call);
        }
        assert_eq!(
            cassette.entries.iter().map(|e| e.fuel_used).collect::<std::collections::BTreeSet<_>>().len(),
            1,
            "fuel is deterministic for equal-length requests"
        );
        let calls = full.hook_tape().and_then(SharedHookTape::cassette).expect("cassette");
        assert_eq!(calls.calls.iter().filter_map(TapeCall::entry).collect::<Vec<_>>(), cassette.entries);
        assert_eq!(HookCassette::decode(&calls.encode()), Ok(calls));

        let digest = full.tape_digest().expect("taped");
        assert_eq!(ring.tape_digest(), Some(digest));
        assert_eq!(dedup.tape_digest(), Some(digest));
        assert_eq!(echo_runtime(TapeMode::FullCassette).tape_digest(), Some(empty_stream_digest()));

        let ring_snapshot = ring.tape_snapshot().expect("taped");
        assert_eq!(ring_snapshot.entries, cassette.entries[8..]);
        assert_eq!(ring_snapshot.total_calls, 12);

        let dedup_snapshot = dedup.take_tape_snapshot().expect("taped");
        assert_eq!(dedup_snapshot.entries, cassette.entries[..6]);
        assert_eq!(dedup_snapshot.stream_digest, digest);
        assert_eq!(dedup.tape_mode(), TapeMode::DedupTable);
        assert_eq!(dedup.tape_digest(), Some(empty_stream_digest()));
        run_echo_workload(&dedup);
        assert_eq!(dedup.tape_digest(), Some(digest), "replay after take is bit-identical");
    }

    #[test]
    fn runtime_dedup_tape_rejects_incongruent_pure_call() {
        let runtime = echo_runtime(TapeMode::DedupTable);
        let request = [1, 2, 3];
        let tape = runtime.hook_tape().expect("core runtime has a tape");
        tape.record(
            HookPurity::Pure,
            TapeEntry {
                fn_id: 0,
                args_hash: hash_args(&request),
                ret_hash: hash_ret(b"forged"),
                fuel_used: 1,
            },
        )
        .expect("first entry");

        assert_eq!(call_echo(&runtime, 1, &request), Ok(request.to_vec()), "other fn_id is independent");
        let err = call_echo(&runtime, 0, &request).expect_err("conflicting result is rejected");
        let HookError::AckermannViolation(violation) = err else {
            panic!("expected AckermannViolation, got {err:?}");
        };
        assert_eq!(violation.fn_id, 0);
        assert_eq!(violation.first_index, 0);
        assert_eq!(violation.conflicting_index, 2);
        assert_eq!(violation.first_ret_hash, hash_ret(b"forged"));
        assert_eq!(violation.conflicting_ret_hash, hash_ret(&request));
        assert_eq!(runtime.tape_snapshot().map(|s| s.total_calls), Some(2));
    }

    #[test]
    fn core_guest_faults_are_recorded_replayed_and_rerun() {
        let load = |bytes: &[u8]| {
            WasmHookRuntime::from_wasm_bytes(bytes, GuestPoolConfig::default()).expect("loads")
        };
        let wasm = build_concrete_dispatch_wasm();
        let recorded = load(&wasm).with_tape_mode(TapeMode::FullCassette);
        let results = [0, 2, 3].map(|entry| call_echo(&recorded, entry, &[1]));
        assert!(results[0].is_ok() && results[2].is_ok());
        assert!(matches!(results[1], Err(HookError::GuestTrap(_))));
        let cassette = recorded.hook_tape().and_then(SharedHookTape::cassette).expect("cassette");
        assert!(matches!(cassette.calls[1].outcome, CallOutcome::Trap(_)));

        let mut replayed = load(&wasm);
        replayed.set_hook_tape(SharedHookTape::replaying(cassette.clone()));
        assert_eq!([0, 2, 3].map(|entry| call_echo(&replayed, entry, &[1])), results);
        assert_eq!(replayed.finish_replay(), Ok(()));

        let repros: Vec<HookCallRepro> = cassette.failures().collect();
        assert_eq!(repros.len(), 1);
        assert_eq!(load(&wasm).rerun_call(&repros[0]), Ok(()));
        let echo = load(&build_echo_wasm());
        let mismatch = echo.rerun_call(&repros[0]).expect_err("another module");
        assert_eq!(mismatch.index, 1);
        assert_eq!(mismatch.actual, TapeValue::ModuleDigest(echo.module_identity()));
    }

    #[test]
    fn concrete_wasm_guest_invocation_and_fresh_store_isolation() {
        let wasm = build_concrete_dispatch_wasm();
        let dispatcher = WasmGuestDispatcher::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("valid wasm guest module loads");

        let resp = dispatcher
            .invoke(EntryIndex(0), &[1, 0, 0, 0, 0])
            .expect("entry 0 succeeds");
        assert_eq!(resp.payload, vec![1, 1, 1, 2, 0, 0, 0, b'4', b'2']);
        assert_eq!(resp.strategy_used, GuestAllocationStrategy::Pooled);
        assert_eq!(dispatcher.invocation_count(), 1);

        let none_resp = dispatcher
            .invoke(EntryIndex(1), &[1, 0, 0, 0, 0])
            .expect("entry 1 returns None ABI payload");
        assert_eq!(none_resp.payload, vec![1, 0]);

        let err_resp = dispatcher.invoke(EntryIndex(2), &[1, 0, 0, 0, 0]);
        assert!(matches!(err_resp, Err(HookError::GuestTrap(msg)) if msg.contains("-7")));

        // Verify fresh isolated Store per call: counter in linear memory always resets to 0 -> 1.
        let c1 = dispatcher
            .invoke(EntryIndex(3), &[1])
            .expect("counter call 1 succeeds");
        let c2 = dispatcher
            .invoke(EntryIndex(3), &[1])
            .expect("counter call 2 succeeds");
        assert_eq!(c1.payload, vec![1]);
        assert_eq!(c2.payload, vec![1]);
    }

    #[test]
    fn infinite_loop_wasm_guest_hits_fuel_limit_cleanly() {
        let infinite_loop_body = [
            0x03, 0x40, // loop (void)
            0x0C, 0x00, // br 0
            0x0B, // end loop
            0x42, 0x00, // i64.const 0
        ];
        let wasm = build_guest_wasm_module(&[], &infinite_loop_body, &[]);
        let config = GuestPoolConfig {
            fuel_per_call: 500,
            ..GuestPoolConfig::default()
        };
        let dispatcher = WasmGuestDispatcher::from_wasm_bytes(&wasm, config)
            .expect("infinite loop module compiles");

        let err = dispatcher
            .invoke(EntryIndex(0), &[1])
            .expect_err("infinite loop must exhaust fuel");
        assert!(
            matches!(err, HookError::GuestResourceExhausted(_)),
            "expected GuestResourceExhausted, got {err:?}"
        );

        let taped = dispatcher.with_tape_mode(TapeMode::FullCassette);
        assert_eq!(taped.invoke(EntryIndex(0), &[1]).expect_err("exhausts again"), err);
        let cassette = taped.hook_tape().cassette().expect("cassette");
        assert!(matches!(cassette.calls[0].outcome, CallOutcome::Exhausted(_)));
        assert!(cassette.calls[0].fuel_used > 0);
        assert_eq!(taped.hook_tape().snapshot().map(|s| s.total_calls), Some(0));
    }

    #[test]
    fn memory_growth_beyond_limit_is_rejected_as_resource_exhausted() {
        let grow_bomb_body = [
            0x41, 0x90, 0x01, // i32.const 144 pages (9 MiB)
            0x40, 0x00, // memory.grow 0
            0x1A, // drop
            0x42, 0x00, // i64.const 0
        ];
        let wasm = build_guest_wasm_module(&[], &grow_bomb_body, &[]);
        let config = GuestPoolConfig {
            max_instances: 1,
            max_memory_bytes: 2 * WASM_PAGE_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: 100_000,
        };
        let dispatcher = WasmGuestDispatcher::from_wasm_bytes(&wasm, config)
            .expect("grow bomb module compiles");

        let err = dispatcher
            .invoke(EntryIndex(0), &[1])
            .expect_err("memory.grow above limit must trap");
        assert!(
            matches!(err, HookError::GuestResourceExhausted(_)),
            "expected GuestResourceExhausted, got {err:?}"
        );
    }

    #[test]
    fn corrupt_or_incomplete_wasm_modules_are_host_errors() {
        let corrupt = WasmGuestDispatcher::from_wasm_bytes(b"not-a-wasm-binary", GuestPoolConfig::default());
        assert!(matches!(corrupt, Err(HookError::Host(_))));

        // Empty valid wasm module (magic + version only, missing required exports)
        let empty_wasm = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        let missing_exports = WasmGuestDispatcher::from_wasm_bytes(&empty_wasm, GuestPoolConfig::default());
        assert!(matches!(missing_exports, Err(HookError::Host(_))));

        let generic = classify_wasmtime_error(&wasmtime::format_err!("synthetic"));
        assert!(matches!(generic, HookError::Host(_)));
    }

    #[test]
    fn fallback_calls_share_the_pool_wide_memory_budget() {
        let wasm = build_concrete_dispatch_wasm();
        let config = GuestPoolConfig {
            max_instances: 1,
            max_memory_bytes: WASM_PAGE_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: 100_000,
        };
        let dispatcher = WasmGuestDispatcher::from_wasm_bytes(&wasm, config).expect("loads");
        let held = super::CallAccount::new(WASM_PAGE_BYTES, std::sync::Arc::clone(&dispatcher.memory_pool));
        let mut holder = super::GuestLimits::single(held);
        assert!(
            wasmtime::ResourceLimiter::memory_growing(&mut holder, 0, WASM_PAGE_BYTES, None)
                .expect("reserve the whole pool")
        );
        dispatcher.active_calls.store(config.max_instances, std::sync::atomic::Ordering::SeqCst);
        let err = dispatcher
            .invoke(EntryIndex(3), &[1])
            .expect_err("a fallback call cannot exceed the pool ceiling");
        assert!(matches!(err, HookError::GuestResourceExhausted(_)), "{err:?}");
        dispatcher.active_calls.store(0, std::sync::atomic::Ordering::SeqCst);
        drop(holder);
        assert_eq!(dispatcher.memory_pool.used(), 0);
        dispatcher.invoke(EntryIndex(3), &[1]).expect("pool released");
        assert_eq!(dispatcher.memory_pool.used(), 0);
    }

    #[test]
    fn module_identity_differs_on_bytes() {
        let wasm_a = build_concrete_dispatch_wasm();
        let wasm_b = build_guest_wasm_module(&[], &[0x42, 0x00], &[]);
        let load = |bytes: &[u8]| {
            WasmGuestDispatcher::from_wasm_bytes(bytes, GuestPoolConfig::default()).expect("loads")
        };
        let a1 = load(&wasm_a);
        let a2 = load(&wasm_a);
        let b = load(&wasm_b);
        assert_eq!(a1.module_identity(), a2.module_identity());
        assert_ne!(a1.module_identity(), b.module_identity());
        assert_eq!(
            GuestHookDispatch::module_identity(&a1),
            Some(a1.module_identity()),
            "trait and inherent identities agree"
        );
        assert_eq!(
            a1.module_identity(),
            crate::guest_module_identity(
                crate::GUEST_ENGINE_ID,
                crate::CORE_ENGINE_PROFILE,
                &[&wasm_a]
            )
        );
    }

    fn constant_return_guest(packed: i64) -> Vec<u8> {
        let mut body = vec![0x42];
        push_sleb128_i64(&mut body, packed);
        build_guest_wasm_module(&[], &body, &[])
    }

    #[test]
    fn out_of_bounds_guest_response_is_a_trap_not_an_allocation() {
        let page = i64::try_from(WASM_PAGE_BYTES).expect("page fits i64");
        for packed in [
            (0x7FFF_0000_i64 << 32) | 0x03e8,
            ((page - 6) << 32) | 0x0064,
            (page << 32) | 1,
            ((page - 1) << 32) | 0xFFFF,
        ] {
            let dispatcher =
                WasmGuestDispatcher::from_wasm_bytes(&constant_return_guest(packed), GuestPoolConfig::default())
                    .expect("loads");
            let err = dispatcher
                .invoke(EntryIndex(0), &[1])
                .expect_err("response outside linear memory must be rejected");
            assert!(matches!(err, HookError::GuestTrap(ref m) if m.contains("outside linear memory")), "{err:?}");
        }

        let at_end = ((page - 4) << 32) | 4;
        let ok = WasmGuestDispatcher::from_wasm_bytes(&constant_return_guest(at_end), GuestPoolConfig::default())
            .expect("loads")
            .invoke(EntryIndex(0), &[1])
            .expect("response ending exactly at the memory bound is readable");
        assert_eq!(ok.payload.len(), 4);

        let empty = WasmGuestDispatcher::from_wasm_bytes(&constant_return_guest(page << 32), GuestPoolConfig::default())
            .expect("loads")
            .invoke(EntryIndex(1), &[1])
            .expect("zero-length response");
        assert!(empty.payload.is_empty());
    }

    #[test]
    fn oversized_guest_response_length_is_resource_exhausted() {
        let config = GuestPoolConfig {
            max_instances: 1,
            max_memory_bytes: WASM_PAGE_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: 100_000,
        };
        let packed = (64_i64 << 32) | (i64::try_from(WASM_PAGE_BYTES).expect("fits") + 1);
        let err = WasmGuestDispatcher::from_wasm_bytes(&constant_return_guest(packed), config)
            .expect("loads")
            .invoke(EntryIndex(0), &[1])
            .expect_err("length above the memory cap");
        assert!(matches!(err, HookError::GuestResourceExhausted(_)), "{err:?}");
    }

    #[test]
    fn pooled_and_on_demand_tiers_both_use_fresh_stores() {
        let wasm = build_concrete_dispatch_wasm();
        let config = GuestPoolConfig {
            max_instances: 2,
            ..GuestPoolConfig::default()
        };
        let dispatcher = WasmGuestDispatcher::from_wasm_bytes(&wasm, config).expect("loads");
        assert_eq!(dispatcher.uses_pooling_allocator(), crate::POOLING_ALLOCATOR_ENABLED);
        assert!(!dispatcher.on_demand_tier_compiled(), "fallback tier compiles lazily");

        for _ in 0..4 {
            let resp = dispatcher.invoke(EntryIndex(3), &[1]).expect("pooled call");
            assert_eq!(resp.payload, vec![1]);
            assert_eq!(resp.strategy_used, GuestAllocationStrategy::Pooled);
        }
        assert!(!dispatcher.on_demand_tier_compiled());

        dispatcher.active_calls.store(config.max_instances, std::sync::atomic::Ordering::SeqCst);
        for _ in 0..3 {
            let resp = dispatcher.invoke(EntryIndex(3), &[1]).expect("fallback call");
            assert_eq!(resp.payload, vec![1], "fallback tier never reuses a store");
            assert_eq!(resp.strategy_used, GuestAllocationStrategy::OnDemandFallback);
        }
        assert_eq!(dispatcher.on_demand_tier_compiled(), dispatcher.uses_pooling_allocator());
        assert_eq!(dispatcher.active_calls.load(std::sync::atomic::Ordering::SeqCst), config.max_instances);
        dispatcher.active_calls.store(0, std::sync::atomic::Ordering::SeqCst);

        let resp = dispatcher.invoke(EntryIndex(0), &[1, 0, 0, 0, 0]).expect("pooled again");
        assert_eq!(resp.payload, vec![1, 1, 1, 2, 0, 0, 0, b'4', b'2']);
    }

    #[test]
    fn on_demand_only_config_never_builds_a_pool() {
        let config = GuestPoolConfig {
            max_instances: 0,
            fallback_to_ondemand: true,
            ..GuestPoolConfig::default()
        };
        let dispatcher =
            WasmGuestDispatcher::from_wasm_bytes(&build_concrete_dispatch_wasm(), config).expect("loads");
        assert!(!dispatcher.uses_pooling_allocator());
        let resp = dispatcher.invoke(EntryIndex(3), &[1]).expect("call");
        assert_eq!(resp.payload, vec![1]);
        assert_eq!(resp.strategy_used, GuestAllocationStrategy::OnDemandFallback);
        assert!(!dispatcher.on_demand_tier_compiled(), "primary tier already is on-demand");
    }

    #[test]
    fn runtime_digest_tracks_pool_config_and_code() {
        let wasm = build_concrete_dispatch_wasm();
        let load = |bytes: &[u8], config| WasmGuestDispatcher::from_wasm_bytes(bytes, config).expect("loads");
        let base = load(&wasm, GuestPoolConfig::default());
        assert_eq!(base.runtime_digest(), load(&wasm, GuestPoolConfig::default()).runtime_digest());
        assert_eq!(GuestHookDispatch::runtime_digest(&base), Some(base.runtime_digest()));
        let more_fuel = GuestPoolConfig {
            fuel_per_call: 1,
            ..GuestPoolConfig::default()
        };
        assert_ne!(base.runtime_digest(), load(&wasm, more_fuel).runtime_digest());
        assert_eq!(base.module_identity(), load(&wasm, more_fuel).module_identity());
        let other = load(&constant_return_guest(0), GuestPoolConfig::default());
        assert_ne!(base.runtime_digest(), other.runtime_digest());
    }

    #[test]
    fn supported_entries_filter_rejects_unregistered_entry() {
        let wasm = build_concrete_dispatch_wasm();
        let dispatcher = WasmGuestDispatcher::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("loads")
            .with_supported_entries([EntryIndex(0)]);

        assert!(dispatcher.supports_entry(EntryIndex(0)));
        assert!(!dispatcher.supports_entry(EntryIndex(1)));
        assert!(matches!(
            dispatcher.invoke(EntryIndex(1), &[1]),
            Err(HookError::UnknownHook(_))
        ));
    }

    #[test]
    fn table_growth_bomb_fails_with_resource_exhausted() {
        // Minimal Guest Plugin ABI v1 module whose `kayo_hook_call` tries to grow a funcref table
        // by 200_000 elements, exceeding DEFAULT_MAX_TABLE_ELEMENTS (65_536).
        let mut wasm = Vec::new();
        wasm.extend_from_slice(&[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]);
        // Type section (2 types: (i32)->i32, (i32,i32,i32)->i64)
        let type_sec = [
            0x02,
            0x60, 0x01, 0x7F, 0x01, 0x7F,
            0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x01, 0x7E,
        ];
        push_section(&mut wasm, 1, &type_sec);
        // Function section (2 funcs: type 0, type 1)
        push_section(&mut wasm, 3, &[0x02, 0x00, 0x01]);
        // Table section (1 funcref table, min=1, no max)
        push_section(&mut wasm, 4, &[0x01, 0x70, 0x00, 0x01]);
        // Memory section (1 page)
        push_section(&mut wasm, 5, &[0x01, 0x00, 0x01]);
        // Export section: memory, kayo_alloc, kayo_hook_call
        let mut exp_sec = vec![0x03];
        push_name(&mut exp_sec, "memory");
        exp_sec.extend_from_slice(&[0x02, 0x00]);
        push_name(&mut exp_sec, "kayo_alloc");
        exp_sec.extend_from_slice(&[0x00, 0x00]);
        push_name(&mut exp_sec, "kayo_hook_call");
        exp_sec.extend_from_slice(&[0x00, 0x01]);
        push_section(&mut wasm, 7, &exp_sec);
        // Code section:
        // func 0 (kayo_alloc): return 64
        let alloc_body = [0x00, 0x41, 0x40, 0x0B];
        // func 1 (kayo_hook_call): ref.null func; i32.const 200000; table.grow 0; drop; i64.const 0
        // 200000 in signed LEB128 = 0xC0, 0x9A, 0x0C
        let hook_body = [
            0x00,
            0xD0, 0x70, // ref.null func
            0x41, 0xC0, 0x9A, 0x0C, // i32.const 200000
            0xFC, 0x0F, 0x00, // table.grow 0
            0x1A, // drop
            0x42, 0x00, // i64.const 0
            0x0B,
        ];
        let mut code_sec = vec![0x02];
        push_uleb128(
            &mut code_sec,
            u32::try_from(alloc_body.len()).expect("small body"),
        );
        code_sec.extend_from_slice(&alloc_body);
        push_uleb128(
            &mut code_sec,
            u32::try_from(hook_body.len()).expect("small body"),
        );
        code_sec.extend_from_slice(&hook_body);
        push_section(&mut wasm, 10, &code_sec);

        let dispatcher = WasmGuestDispatcher::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("table bomb module loads");
        let err = dispatcher
            .invoke(EntryIndex(0), &[1])
            .expect_err("table.grow above DEFAULT_MAX_TABLE_ELEMENTS must fail");
        assert!(
            matches!(err, HookError::GuestResourceExhausted(_)),
            "expected GuestResourceExhausted for wasmi table bomb, got: {err:?}"
        );
    }

    #[test]
    fn clone_with_hook_tape_shares_compiled_tiers_and_pool_limits_with_independent_tape() {
        let wasm = build_concrete_dispatch_wasm();
        let config = GuestPoolConfig {
            max_instances: 1,
            max_memory_bytes: WASM_PAGE_BYTES,
            fallback_to_ondemand: false,
            fuel_per_call: 100_000,
        };
        let orig = WasmGuestDispatcher::from_wasm_bytes(&wasm, config)
            .expect("loads")
            .with_supported_entries([EntryIndex(0), EntryIndex(3)])
            .with_tape_mode(TapeMode::FullCassette);

        let resp0 = orig.invoke(EntryIndex(0), &[1]).expect("orig entry 0");
        assert_eq!(resp0.payload, vec![1, 1, 1, 2, 0, 0, 0, b'4', b'2']);
        let cassette = orig.hook_tape().cassette().expect("recorded cassette");
        assert_eq!(cassette.calls.len(), 1);

        let replayer = orig.clone_with_hook_tape(SharedHookTape::replaying(cassette));
        assert!(std::sync::Arc::ptr_eq(&orig.primary, &replayer.primary));
        assert!(std::sync::Arc::ptr_eq(&orig.on_demand, &replayer.on_demand));
        assert!(std::sync::Arc::ptr_eq(&orig.wasm_bytes, &replayer.wasm_bytes));
        assert!(std::sync::Arc::ptr_eq(&orig.memory_pool, &replayer.memory_pool));
        assert!(std::sync::Arc::ptr_eq(&orig.active_calls, &replayer.active_calls));
        assert_eq!(orig.module_identity(), replayer.module_identity());
        assert_eq!(orig.runtime_digest(), replayer.runtime_digest());
        assert!(!replayer.supports_entry(EntryIndex(1)));

        assert_eq!(
            replayer
                .invoke(EntryIndex(0), &[1])
                .expect("replayed entry 0")
                .payload,
            resp0.payload
        );
        assert_eq!(replayer.hook_tape().finish_replay(), Ok(()));
        assert_eq!(replayer.invocation_count(), 0, "replay bypasses guest execution");

        // Recording on a second clone does not mutate the original's tape.
        let recorder = orig.clone_with_hook_tape(SharedHookTape::new(TapeMode::FullCassette));
        assert_eq!(
            recorder.invoke(EntryIndex(3), &[1]).expect("recorder call").payload,
            vec![1]
        );
        assert_eq!(recorder.hook_tape().snapshot().map(|s| s.total_calls), Some(1));
        assert_eq!(orig.hook_tape().snapshot().map(|s| s.total_calls), Some(1));

        // Pool active-call ceiling is enforced across clones.
        orig.active_calls
            .store(config.max_instances, std::sync::atomic::Ordering::SeqCst);
        let err = recorder
            .invoke(EntryIndex(3), &[1])
            .expect_err("shared max_instances ceiling must apply to clones");
        assert!(matches!(err, HookError::GuestResourceExhausted(_)), "{err:?}");
        orig.active_calls.store(0, std::sync::atomic::Ordering::SeqCst);

        // WasmHookRuntime::clone_with_hook_tape delegates to CoreModule without recompiling.
        let rt = echo_runtime(TapeMode::FullCassette);
        assert_eq!(call_echo(&rt, 0, &[1, 2, 3]), Ok(vec![1, 2, 3]));
        let rt_cassette = rt.hook_tape().and_then(SharedHookTape::cassette).expect("cassette");
        let rt_replay = rt.clone_with_hook_tape(SharedHookTape::replaying(rt_cassette));
        assert_eq!(call_echo(&rt_replay, 0, &[1, 2, 3]), Ok(vec![1, 2, 3]));
        assert_eq!(rt_replay.finish_replay(), Ok(()));
        assert_eq!(rt.tape_snapshot().map(|s| s.total_calls), Some(1));
    }
}
