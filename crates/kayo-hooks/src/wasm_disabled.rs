//! Lightweight stub WebAssembly hook types compiled when `wasm-hooks` / `wasm-components`
//! Cargo features are disabled, keeping default binaries free of `wasmtime` / `cranelift`.

use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use crate::HookError;
use crate::WasmProfile;
use crate::guest::{ComponentVal, GuestPoolConfig};
#[cfg(not(feature = "wasm-hooks"))]
use crate::guest::{EntryIndex, GuestCallResponse, GuestHookDispatch};

const DISABLED_MSG: &str =
    "WebAssembly guest hooks require building with `--features wasm-hooks`";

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

/// Stub epoch handle compiled when `wasm-components` is disabled.
#[derive(Clone, Debug, Default)]
pub struct WasmEpochHandle;

impl WasmEpochHandle {
    /// No-op when `wasm-components` is disabled.
    pub const fn increment_epoch(&self) {}
}

/// Required linear memory export name for guest hook modules.
pub const GUEST_MEMORY_EXPORT: &str = "memory";
/// Required guest allocator export name (`(i32) -> i32`).
pub const GUEST_ALLOC_EXPORT: &str = "kayo_alloc";
/// Required guest hook entry point export name (`(i32, i32, i32) -> i64`).
pub const GUEST_HOOK_CALL_EXPORT: &str = "kayo_hook_call";

/// Stub Core ABI v1 guest dispatcher when `wasm-hooks` is disabled.
#[cfg(not(feature = "wasm-hooks"))]
#[derive(Debug)]
pub struct WasmGuestDispatcher {
    config: GuestPoolConfig,
}

#[cfg(not(feature = "wasm-hooks"))]
impl WasmGuestDispatcher {
    /// Rejects loading when `wasm-hooks` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn from_wasm_bytes(_wasm_bytes: &[u8], _config: GuestPoolConfig) -> Result<Self, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Rejects loading when `wasm-hooks` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn from_wasm_file(_path: &Path, _config: GuestPoolConfig) -> Result<Self, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Returns empty slice for disabled stub.
    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        &[]
    }

    /// Returns the identity of the (unconstructible) disabled stub.
    #[must_use]
    pub const fn module_identity(&self) -> [u8; 32] {
        [0; 32]
    }

    /// Returns the runtime digest of the (unconstructible) disabled stub.
    #[must_use]
    pub const fn runtime_digest(&self) -> [u8; 32] {
        [0; 32]
    }

    /// Restricts supported entries (no-op on disabled stub).
    #[must_use]
    pub fn with_supported_entries(self, _entries: impl IntoIterator<Item = EntryIndex>) -> Self {
        self
    }

    /// Returns zero invocations on disabled stub.
    #[must_use]
    pub const fn invocation_count(&self) -> u64 {
        0
    }

    /// Returns `false` on the disabled stub.
    #[must_use]
    pub const fn uses_pooling_allocator(&self) -> bool {
        false
    }

    /// Returns `false` on the disabled stub.
    #[must_use]
    pub const fn on_demand_tier_compiled(&self) -> bool {
        false
    }

    /// Borrows the pool configuration.
    #[must_use]
    pub const fn pool_config_ref(&self) -> &GuestPoolConfig {
        &self.config
    }
}

#[cfg(not(feature = "wasm-hooks"))]
impl GuestHookDispatch for WasmGuestDispatcher {
    fn pool_config(&self) -> &GuestPoolConfig {
        &self.config
    }

    fn engine_identity(&self) -> &'static str {
        "wasm-disabled"
    }

    fn supports_entry(&self, _entry: EntryIndex) -> bool {
        false
    }

    fn invoke(
        &self,
        _entry: EntryIndex,
        _request_payload: &[u8],
    ) -> Result<GuestCallResponse, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }
}

/// Stub WebAssembly Component Model dispatcher when `wasm-components` is disabled.
#[derive(Debug)]
pub struct WasmComponentDispatcher {
    config: GuestPoolConfig,
    profile: WasmProfile,
}

impl WasmComponentDispatcher {
    /// Rejects loading when `wasm-components` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn from_wasm_bytes(_wasm_bytes: &[u8], _config: GuestPoolConfig) -> Result<Self, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Rejects loading when `wasm-components` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn from_wasm_bytes_with_profile(
        _bytes: &[u8],
        _profile: WasmProfile,
        _pool: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Returns the configured [`WasmProfile`] on the disabled stub.
    #[must_use]
    pub const fn profile(&self) -> WasmProfile {
        self.profile
    }

    /// No-op when `wasm-components` is disabled.
    pub const fn increment_epoch(&self) {}

    /// Returns a no-op [`WasmEpochHandle`] when `wasm-components` is disabled.
    #[must_use]
    pub const fn epoch_handle(&self) -> WasmEpochHandle {
        WasmEpochHandle
    }

    /// Rejects linking when `wasm-components` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn from_linked_components(
        _wasm_bytes: &[u8],
        _providers: &[Arc<Self>],
        _config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Rejects loading when `wasm-components` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn from_wasm_file(
        _path: impl AsRef<Path>,
        _config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Returns empty bytes on disabled stub.
    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        &[]
    }

    /// Returns the identity of the (unconstructible) disabled stub.
    #[must_use]
    pub const fn module_identity(&self) -> [u8; 32] {
        [0; 32]
    }

    /// Returns the runtime digest of the (unconstructible) disabled stub.
    #[must_use]
    pub const fn runtime_digest(&self) -> [u8; 32] {
        [0; 32]
    }

    /// Returns `false` on the disabled stub.
    #[must_use]
    pub const fn uses_pooling_allocator(&self) -> bool {
        false
    }

    /// Returns `false` on the disabled stub.
    #[must_use]
    pub const fn on_demand_tier_compiled(&self) -> bool {
        false
    }

    /// Borrows the pool configuration.
    #[must_use]
    pub const fn pool_config(&self) -> &GuestPoolConfig {
        &self.config
    }

    /// Returns zero invocations.
    #[must_use]
    pub const fn invocation_count(&self) -> u64 {
        0
    }

    /// Lists exported functions (always empty on disabled stub).
    #[must_use]
    pub fn exported_functions(&self) -> Vec<(Option<String>, String)> {
        Vec::new()
    }

    /// Rejects invocation when `wasm-components` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn invoke_typed(
        &self,
        _interface: Option<&str>,
        _func_name: &str,
        _args: &[ComponentVal],
    ) -> Result<ComponentVal, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Rejects interface invocation when `wasm-components` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn call_interface_func(
        &self,
        _iface: &str,
        _func: &str,
        _args: &[ComponentVal],
        _fuel: u64,
        _max_memory_bytes: usize,
    ) -> Result<ComponentVal, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Rejects cancellable interface invocation when `wasm-components` is disabled.
    ///
    /// # Errors
    /// Always returns [`HookError::Host`].
    pub fn call_interface_func_cancellable(
        &self,
        _iface: &str,
        _func: &str,
        _args: &[ComponentVal],
        _fuel: u64,
        _max_memory_bytes: usize,
        _cancel_flag: Option<Arc<AtomicBool>>,
    ) -> Result<ComponentVal, HookError> {
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }
}

/// Stub unified WebAssembly hook runtime when `wasm-components` is disabled.
#[derive(Debug)]
pub enum WasmHookRuntime {
    /// Disabled WebAssembly Component variant.
    Component(Box<WasmComponentDispatcher>),
    /// Core WebAssembly Guest Plugin ABI v1 module.
    #[cfg(feature = "wasm-hooks")]
    CoreModule(Box<crate::wasm_guest::WasmGuestDispatcher>),
    /// Disabled Core WebAssembly variant.
    #[cfg(not(feature = "wasm-hooks"))]
    CoreModule(WasmGuestDispatcher),
}

impl WasmHookRuntime {
    /// Returns raw `.wasm` binary bytes.
    #[must_use]
    pub fn wasm_bytes(&self) -> &[u8] {
        match self {
            Self::Component(c) => c.wasm_bytes(),
            Self::CoreModule(m) => m.wasm_bytes(),
        }
    }

    /// Returns stable engine identity tag.
    #[must_use]
    pub const fn engine_identity(&self) -> &'static str {
        match self {
            Self::Component(_) => "wasm-disabled",
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(_) => crate::guest::GUEST_ENGINE_ID,
            #[cfg(not(feature = "wasm-hooks"))]
            Self::CoreModule(_) => "wasm-disabled",
        }
    }

    /// Returns pool configuration governing this runtime.
    #[must_use]
    pub const fn pool_config(&self) -> &GuestPoolConfig {
        match self {
            Self::Component(c) => c.pool_config(),
            Self::CoreModule(m) => m.pool_config_ref(),
        }
    }

    /// Returns the cache identity of the loaded binary.
    #[must_use]
    pub const fn module_identity(&self) -> [u8; 32] {
        match self {
            Self::Component(c) => c.module_identity(),
            Self::CoreModule(m) => m.module_identity(),
        }
    }

    /// Returns the runtime digest of the loaded binary.
    #[must_use]
    pub const fn runtime_digest(&self) -> [u8; 32] {
        match self {
            Self::Component(c) => c.runtime_digest(),
            Self::CoreModule(m) => m.runtime_digest(),
        }
    }

    /// Loads a WebAssembly hook binary from raw bytes.
    ///
    /// # Errors
    /// Returns [`HookError::Host`] when the required WebAssembly feature is disabled.
    pub fn from_wasm_bytes(bytes: &[u8], config: GuestPoolConfig) -> Result<Self, HookError> {
        #[cfg(feature = "wasm-hooks")]
        if crate::guest::WasmBinaryKind::detect(bytes)
            == Some(crate::guest::WasmBinaryKind::CoreModule)
        {
            return Ok(Self::CoreModule(Box::new(
                crate::wasm_guest::WasmGuestDispatcher::from_wasm_bytes(bytes, config)?,
            )));
        }
        let _ = (bytes, config);
        Err(HookError::Host(DISABLED_MSG.to_owned()))
    }

    /// Loads a WebAssembly hook binary from disk.
    ///
    /// # Errors
    /// Returns [`HookError::Host`] when the required WebAssembly feature is disabled.
    pub fn from_wasm_file(
        path: impl AsRef<Path>,
        config: GuestPoolConfig,
    ) -> Result<Self, HookError> {
        #[cfg(feature = "wasm-hooks")]
        {
            let bytes = std::fs::read(path.as_ref()).map_err(|err| {
                HookError::Host(format!(
                    "failed to read wasm hook `{}`: {err}",
                    path.as_ref().display()
                ))
            })?;
            Self::from_wasm_bytes(&bytes, config)
        }
        #[cfg(not(feature = "wasm-hooks"))]
        {
            let _ = (path, config);
            Err(HookError::Host(DISABLED_MSG.to_owned()))
        }
    }

    /// Returns whether this runtime holds a WebAssembly Component Model binary.
    #[must_use]
    pub const fn is_component(&self) -> bool {
        matches!(self, Self::Component(_))
    }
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

/// Canonical value produced by the live Wasmtime `.wast` oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WastOracleVal {
    /// Core `i32`.
    I32(u32),
    /// Core `i64`.
    I64(u64),
    /// Core `f32` bits.
    F32(u32),
    /// Core `f64` bits.
    F64(u64),
    /// Core `funcref`.
    FuncRef(bool),
    /// Core `externref`.
    ExternRef(Option<u32>),
    /// Component `bool`.
    CBool(bool),
    /// Component `s8`.
    CS8(i8),
    /// Component `u8`.
    CU8(u8),
    /// Component `s16`.
    CS16(i16),
    /// Component `u16`.
    CU16(u16),
    /// Component `s32`.
    CS32(i32),
    /// Component `u32`.
    CU32(u32),
    /// Component `s64`.
    CS64(i64),
    /// Component `u64`.
    CU64(u64),
    /// Component `f32` bits.
    CF32(u32),
    /// Component `f64` bits.
    CF64(u64),
    /// Component `char`.
    CChar(u32),
    /// Component `string`.
    CString(String),
    /// Component `list<T>`.
    CList(Vec<Self>),
    /// Component `record`.
    CRecord(Vec<(String, Self)>),
    /// Component `tuple`.
    CTuple(Vec<Self>),
    /// Component `variant`.
    CVariant(String, Option<Box<Self>>),
    /// Component `enum`.
    CEnum(String),
    /// Component `option`.
    COption(Option<Box<Self>>),
    /// Component `result`.
    CResult(Result<Option<Box<Self>>, Option<Box<Self>>>),
    /// Component `flags`.
    CFlags(Vec<String>),
}

/// Outcome of a single executable `.wast` action.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WastActionOutcome {
    /// Action returned cleanly.
    Return(Vec<WastOracleVal>),
    /// Action trapped cleanly.
    Trap,
}

/// Rejects componentization when `wasm-components` is disabled.
///
/// # Errors
/// Always returns [`HookError::Host`].
pub fn componentize_core_module(_core_wasm: &[u8]) -> Result<Vec<u8>, HookError> {
    Err(HookError::Host(DISABLED_MSG.to_owned()))
}

/// Rejects core wasm oracle execution when `wasm-components` is disabled.
///
/// # Errors
/// Always returns [`HookError::Host`].
pub fn run_core_wasm_export(
    _wasm_bytes: &[u8],
    _export_name: &str,
    _args: &[CoreWasmVal],
    _fuel: u64,
) -> Result<Vec<CoreWasmVal>, HookError> {
    Err(HookError::Host(DISABLED_MSG.to_owned()))
}

/// Rejects core wasm sequence oracle execution when `wasm-components` is disabled.
///
/// # Errors
/// Always returns [`HookError::Host`].
pub fn run_core_wasm_sequence(
    _wasm_bytes: &[u8],
    _calls: &[(&str, &[CoreWasmVal])],
    _fuel: u64,
) -> Result<Vec<CoreWasmVal>, HookError> {
    Err(HookError::Host(DISABLED_MSG.to_owned()))
}

/// Rejects `.wast` script oracle execution when `wasm-components` is disabled.
///
/// # Errors
/// Always returns [`HookError::Host`].
pub fn run_wast_script_oracle(_source: &str) -> Result<Vec<WastActionOutcome>, HookError> {
    Err(HookError::Host(DISABLED_MSG.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disabled_runtime_failures_are_host_errors() {
        assert!(matches!(run_wast_script_oracle(""), Err(HookError::Host(_))));
        assert!(matches!(componentize_core_module(&[]), Err(HookError::Host(_))));
        assert!(matches!(
            WasmComponentDispatcher::from_wasm_bytes(&[], GuestPoolConfig::default()),
            Err(HookError::Host(_))
        ));
        let stub = WasmComponentDispatcher {
            config: GuestPoolConfig::default(),
            profile: WasmProfile::COMPONENT,
        };
        assert!(!stub.uses_pooling_allocator());
        assert!(!stub.on_demand_tier_compiled());
    }
}
