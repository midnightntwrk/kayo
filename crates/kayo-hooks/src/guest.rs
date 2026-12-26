//! Capped-pool WebAssembly guest hook runtime contract.
//!
//! Pure-Rust configuration and dispatch types are always available. The `wasmtime` Core ABI v1
//! and Component Model runtimes are gated behind the optional `wasm-hooks` / `wasm-components`
//! Cargo features (disabled by default so development and release binaries stay lean).

use serde::{Deserialize, Serialize};

use crate::HookError;

/// Default maximum number of pooled WebAssembly guest instances.
pub const DEFAULT_MAX_INSTANCES: u32 = 16;

/// Default total linear-memory cap for a guest pool (`64 MiB`), avoiding multi-GiB virtual
/// reservations.
pub const DEFAULT_MAX_MEMORY_BYTES: usize = 64 * 1024 * 1024;

/// Default deterministic fuel ceiling charged per guest hook invocation.
pub const DEFAULT_FUEL_PER_CALL: u64 = 10_000_000;

/// Default cap on table elements per guest store (prevents table-growth exhaustion).
pub const DEFAULT_MAX_TABLE_ELEMENTS: usize = 65_536;

/// Default cap on tables per guest store.
pub const DEFAULT_MAX_TABLES: usize = 16;

/// Default cap on linear memories per guest store.
pub const DEFAULT_MAX_MEMORIES: usize = 16;

/// Default cap on component sub-instances per guest store.
pub const DEFAULT_MAX_COMPONENT_INSTANCES: usize = 64;

/// Minimum WebAssembly linear memory size (one `64 KiB` Wasm page).
pub const WASM_PAGE_BYTES: usize = 64 * 1024;

const fn default_fuel_per_call() -> u64 {
    DEFAULT_FUEL_PER_CALL
}

/// Dense index identifying one exported hook entry inside a guest provider manifest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct EntryIndex(pub u32);

/// Configuration bounding a guest WebAssembly hook instance pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GuestPoolConfig {
    /// Maximum number of concurrently pooled guest instances.
    pub max_instances: u32,
    /// Total linear-memory ceiling in bytes across the pool.
    ///
    /// Every live store of a dispatcher, including on-demand fallback stores and the stores of
    /// linked providers called on its behalf, draws its linear memory from this one budget.
    pub max_memory_bytes: usize,
    /// Whether calls fall back to transient on-demand instantiation when the pool is full.
    ///
    /// Fallback calls remain bounded by the pool-wide `max_memory_bytes` budget.
    pub fallback_to_ondemand: bool,
    /// Deterministic fuel limit allocated per guest hook call.
    #[serde(default = "default_fuel_per_call")]
    pub fuel_per_call: u64,
}

impl Default for GuestPoolConfig {
    fn default() -> Self {
        Self {
            max_instances: DEFAULT_MAX_INSTANCES,
            max_memory_bytes: DEFAULT_MAX_MEMORY_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: DEFAULT_FUEL_PER_CALL,
        }
    }
}

impl GuestPoolConfig {
    /// Validates that the pool memory cap is at least one Wasm page, fuel per call is non-zero,
    /// and at least one allocation path (pooled or on-demand) is enabled.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::DomainError`] when `max_memory_bytes < WASM_PAGE_BYTES`,
    /// `fuel_per_call == 0`, or both pooling (`max_instances == 0`) and `fallback_to_ondemand`
    /// are disabled.
    pub fn validate(&self) -> Result<(), HookError> {
        if self.max_memory_bytes < WASM_PAGE_BYTES {
            return Err(HookError::DomainError(format!(
                "guest pool max_memory_bytes ({}) must be at least one Wasm page ({WASM_PAGE_BYTES})",
                self.max_memory_bytes
            )));
        }
        if self.fuel_per_call == 0 {
            return Err(HookError::DomainError(
                "guest pool fuel_per_call must be greater than zero".into(),
            ));
        }
        if self.max_instances == 0 && !self.fallback_to_ondemand {
            return Err(HookError::DomainError(
                "guest pool requires max_instances > 0 or fallback_to_ondemand = true".into(),
            ));
        }
        Ok(())
    }

    /// Selects the allocation strategy given the current number of checked-out pooled instances.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::GuestResourceExhausted`] when the pool is saturated and
    /// `fallback_to_ondemand` is `false`.
    pub fn select_strategy(
        &self,
        active_pooled_instances: u32,
    ) -> Result<GuestAllocationStrategy, HookError> {
        if active_pooled_instances < self.max_instances {
            Ok(GuestAllocationStrategy::Pooled)
        } else if self.fallback_to_ondemand {
            Ok(GuestAllocationStrategy::OnDemandFallback)
        } else {
            Err(HookError::GuestResourceExhausted(format!(
                "guest pool saturated at {} active instances with on-demand fallback disabled",
                self.max_instances
            )))
        }
    }

    /// Returns the per-call linear-memory ceiling in bytes derived from `max_memory_bytes`.
    ///
    /// The ceiling bounds the sum of every linear memory that one call allocates, across every
    /// memory of its store and the stores of linked providers it calls.
    #[must_use]
    pub const fn per_instance_memory_bytes(&self) -> usize {
        if self.max_instances == 0 {
            self.max_memory_bytes
        } else {
            let slots = self.max_instances as usize;
            let share = self.max_memory_bytes / slots;
            if share < WASM_PAGE_BYTES {
                WASM_PAGE_BYTES
            } else {
                share
            }
        }
    }
}

/// Strategy used to service a guest hook invocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum GuestAllocationStrategy {
    /// Reuse a pre-allocated slot from the capped guest instance pool.
    Pooled,
    /// Allocate a transient single-call guest instance outside the pool.
    OnDemandFallback,
}

/// Encoded response returned by a guest hook invocation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GuestCallResponse {
    /// ABI-encoded outcome payload returned by the guest module.
    pub payload: Vec<u8>,
    /// Allocation strategy that serviced the call.
    pub strategy_used: GuestAllocationStrategy,
}

/// Stable cache identity string for the Core ABI v1 Wasmtime guest engine & fuel model.
pub const GUEST_ENGINE_ID: &str = "wasmtime-core-v1";

/// Stable cache identity string for the Component Model Wasmtime hook engine & fuel model.
pub const COMPONENT_ENGINE_ID: &str = "wasmtime-component-v1";

/// Wasmtime release compiled into the guest engines (pinned to `Cargo.lock` by a unit test).
pub const WASMTIME_VERSION: &str = "51.0.0";

/// Description of [`crate::WasmProfile::CORE`], folded into Core ABI v1 guest identities.
pub const CORE_ENGINE_PROFILE: &str = if cfg!(target_arch = "wasm32") {
    "consume_fuel;nan_canonicalization;multi_value;bulk_memory;reference_types;simd;no_relaxed_simd;tail_call;multi_memory;extended_const;no_function_references;no_gc;no_memory64;no_exceptions;max_wasm_stack=524288;pulley32;no_signals_traps;guard0;reservation0;no_cow"
} else {
    "consume_fuel;nan_canonicalization;multi_value;bulk_memory;reference_types;simd;no_relaxed_simd;tail_call;multi_memory;extended_const;no_function_references;no_gc;no_memory64;no_exceptions;max_wasm_stack=524288"
};

/// Description of [`crate::WasmProfile::COMPONENT`] (Wasmtime configuration and the
/// `total_memory_cap` store-limit model), folded into component hook identities.
pub const COMPONENT_ENGINE_PROFILE: &str = if cfg!(target_arch = "wasm32") {
    "component_model;consume_fuel;total_memory_cap;nan_canonicalization;multi_value;bulk_memory;reference_types;simd;no_relaxed_simd;tail_call;multi_memory;extended_const;no_function_references;no_gc;no_memory64;no_exceptions;max_wasm_stack=524288;pulley32;no_signals_traps;guard0;reservation0;no_cow"
} else {
    "component_model;consume_fuel;total_memory_cap;nan_canonicalization;multi_value;bulk_memory;reference_types;simd;no_relaxed_simd;tail_call;multi_memory;extended_const;no_function_references;no_gc;no_memory64;no_exceptions;max_wasm_stack=524288"
};

/// Whether guest dispatchers serve their pooled tier from a Wasmtime pooling allocator
/// (`pooling-allocator` feature on non-`wasm` targets).
pub const POOLING_ALLOCATOR_ENABLED: bool =
    cfg!(all(feature = "pooling-allocator", not(target_family = "wasm")));

/// Runtime digest of a loaded guest: its [`guest_module_identity`], the compilation target,
/// whether the pooling allocator is active, every [`GuestPoolConfig`] field, and the sorted
/// runtime digests of linked providers.
///
/// Provider order does not affect the digest; any change in a provider's own digest does.
#[must_use]
pub fn guest_runtime_digest(
    module_identity: [u8; 32],
    config: &GuestPoolConfig,
    provider_digests: &[[u8; 32]],
) -> [u8; 32] {
    let mut sorted = provider_digests.to_vec();
    sorted.sort_unstable();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-hooks:v1:guest-runtime-digest\0");
    hasher.update(&module_identity);
    for part in [
        std::env::consts::ARCH,
        std::env::consts::OS,
        std::env::consts::FAMILY,
    ] {
        hasher.update(&(part.len() as u64).to_le_bytes());
        hasher.update(part.as_bytes());
    }
    hasher.update(&[u8::from(POOLING_ALLOCATOR_ENABLED)]);
    hasher.update(&config.max_instances.to_le_bytes());
    hasher.update(&(config.max_memory_bytes as u64).to_le_bytes());
    hasher.update(&[u8::from(config.fallback_to_ondemand)]);
    hasher.update(&config.fuel_per_call.to_le_bytes());
    hasher.update(&(sorted.len() as u64).to_le_bytes());
    for digest in &sorted {
        hasher.update(digest);
    }
    *hasher.finalize().as_bytes()
}

/// Content identity of a compiled guest: engine id, Wasmtime version, engine profile, host
/// architecture, and every length-prefixed `parts` entry (module bytes, linked providers, ...).
#[must_use]
pub fn guest_module_identity(engine_id: &str, engine_profile: &str, parts: &[&[u8]]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-hooks:v1:guest-module-identity\0");
    let header: [&[u8]; 4] = [
        engine_id.as_bytes(),
        WASMTIME_VERSION.as_bytes(),
        engine_profile.as_bytes(),
        std::env::consts::ARCH.as_bytes(),
    ];
    for part in header.iter().chain(parts) {
        hasher.update(&(part.len() as u64).to_le_bytes());
        hasher.update(part);
    }
    *hasher.finalize().as_bytes()
}

/// Host dispatch contract for invoking external WebAssembly guest hooks.
pub trait GuestHookDispatch: Send + Sync {
    /// Returns the pool and memory-cap configuration governing this dispatcher.
    fn pool_config(&self) -> &GuestPoolConfig;

    /// Returns a stable identifier for the backing WebAssembly engine & fuel accounting model,
    /// folded into content-addressed cache keys so engine/fuel changes never serve stale entries.
    fn engine_identity(&self) -> &'static str {
        "custom-guest-v1"
    }

    /// Returns the content identity of the loaded guest code (see [`guest_module_identity`]),
    /// or `None` when the dispatcher cannot name its code, which makes it unkeyable for
    /// persistent caches.
    fn module_identity(&self) -> Option<[u8; 32]> {
        None
    }

    /// Returns the [`guest_runtime_digest`] of the loaded guest (code, linked providers, target,
    /// and pool configuration), or `None` when the dispatcher cannot name its code.
    fn runtime_digest(&self) -> Option<[u8; 32]> {
        None
    }

    /// Returns whether `entry` is registered with this dispatcher.
    fn supports_entry(&self, entry: EntryIndex) -> bool;

    /// Invokes guest hook `entry` with an ABI-encoded `request_payload`.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::UnknownHook`] when `entry` is unregistered,
    /// [`HookError::GuestTrap`] if the guest traps or returns malformed ABI data, or
    /// [`HookError::GuestResourceExhausted`] when memory, fuel, or pool limits are exceeded.
    fn invoke(
        &self,
        entry: EntryIndex,
        request_payload: &[u8],
    ) -> Result<GuestCallResponse, HookError>;
}

/// Returns `true` when the optional `wasm-hooks` Cargo feature is compiled in.
#[must_use]
pub const fn wasm_hooks_enabled() -> bool {
    cfg!(feature = "wasm-hooks")
}

/// Returns `true` when the `wasm-components` runtime feature (`wasmtime` Component Model) is compiled in.
#[must_use]
pub const fn wasm_components_enabled() -> bool {
    cfg!(feature = "wasm-components")
}

/// Kind of WebAssembly binary detected from its 8-byte preamble (`\0asm` + version/layer).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum WasmBinaryKind {
    /// Core WebAssembly module (`\0asm\x01\x00\x00\x00`).
    CoreModule,
    /// WebAssembly Component Model binary (`\0asm\x0d\x00\x01\x00`).
    Component,
}

impl WasmBinaryKind {
    /// Detects whether `bytes` starts with a core WebAssembly module header or a Component Model header.
    #[must_use]
    pub fn detect(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 8 || &bytes[0..4] != b"\0asm" {
            return None;
        }
        match &bytes[4..8] {
            [0x01, 0x00, 0x00, 0x00] => Some(Self::CoreModule),
            // Component Model layer byte is `0x01` at index 6 (version 0x0d/0x0a..).
            [_, 0x00, 0x01, 0x00] => Some(Self::Component),
            _ => None,
        }
    }
}

/// Converts a `kayo-lang` CamelCase or `snake_case` identifier into canonical WIT kebab-case.
///
/// Examples:
/// - `EvmCrypto` -> `evm-crypto`
/// - `f32_add` -> `f32-add`
/// - `keccak256` -> `keccak256`
#[must_use]
pub fn to_wit_kebab(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 4);
    let chars: Vec<char> = name.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        if c == '_' {
            if !out.ends_with('-') && !out.is_empty() {
                out.push('-');
            }
        } else if c.is_ascii_uppercase() {
            let prev_is_lower_or_digit =
                i > 0 && (chars[i - 1].is_ascii_lowercase() || chars[i - 1].is_ascii_digit());
            let next_is_lower = i + 1 < chars.len() && chars[i + 1].is_ascii_lowercase();
            let prev_is_upper = i > 0 && chars[i - 1].is_ascii_uppercase();
            if (prev_is_lower_or_digit || (prev_is_upper && next_is_lower))
                && !out.ends_with('-')
                && !out.is_empty()
            {
                out.push('-');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

/// Runtime-neutral typed value exchanged across a WebAssembly Component Model hook boundary.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ComponentVal {
    /// Unit / void result.
    Unit,
    /// Boolean value (`bool`).
    Bool(bool),
    /// Unsigned 8-bit integer (`u8`).
    U8(u8),
    /// Unsigned 16-bit integer (`u16`).
    U16(u16),
    /// Unsigned 32-bit integer (`u32`).
    U32(u32),
    /// Unsigned 64-bit integer (`u64`).
    U64(u64),
    /// Signed 64-bit integer (`s64`).
    S64(i64),
    /// Exact 256-bit unsigned integer (`tuple<u64, u64, u64, u64>` in little-endian limb order).
    U256([u64; 4]),
    /// UTF-8 string (`string`) — also used for arbitrary-precision canonical base-10 `Int`.
    String(String),
    /// Raw byte buffer (`list<u8>`).
    Bytes(Vec<u8>),
    /// Homogeneous list (`list<T>`).
    List(Vec<Self>),
    /// Optional value (`option<T>`).
    Option(Option<Box<Self>>),
    /// Result value (`result<T, E>`).
    Result(Result<Box<Self>, Box<Self>>),
    /// Fixed-arity tuple (`tuple<...>`).
    Tuple(Vec<Self>),
    /// Named-field record (`record { ... }`).
    Record(Vec<(String, Self)>),
    /// Tagged union variant (`variant { ... }`).
    Variant(String, Option<Box<Self>>),
    /// Unit-only enumeration (`enum { ... }`).
    Enum(String),
    /// IEEE-754 binary32 bit pattern (`f32`); a NaN is always [`CANONICAL_NAN32_BITS`].
    F32(u32),
    /// IEEE-754 binary64 bit pattern (`f64`); a NaN is always [`CANONICAL_NAN64_BITS`].
    F64(u64),
}

/// Canonical `f32` NaN of the deterministic Component Model profile and of
/// `cranelift_nan_canonicalization`.
pub const CANONICAL_NAN32_BITS: u32 = 0x7fc0_0000;

/// Canonical `f64` NaN of the deterministic Component Model profile and of
/// `cranelift_nan_canonicalization`.
pub const CANONICAL_NAN64_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Replaces any `f32` NaN bit pattern with [`CANONICAL_NAN32_BITS`].
///
/// Every component-boundary `f32` (guest dispatcher, linked providers, and the `.wast` oracle)
/// passes through this function, so all three agree bit-for-bit on NaN results.
#[must_use]
pub const fn canonicalize_nan32(bits: u32) -> u32 {
    if (bits & 0x7f80_0000) == 0x7f80_0000 && (bits & 0x007f_ffff) != 0 {
        CANONICAL_NAN32_BITS
    } else {
        bits
    }
}

/// Replaces any `f64` NaN bit pattern with [`CANONICAL_NAN64_BITS`].
///
/// See [`canonicalize_nan32`].
#[must_use]
pub const fn canonicalize_nan64(bits: u64) -> u64 {
    if (bits & 0x7ff0_0000_0000_0000) == 0x7ff0_0000_0000_0000
        && (bits & 0x000f_ffff_ffff_ffff) != 0
    {
        CANONICAL_NAN64_BITS
    } else {
        bits
    }
}

#[cfg(test)]
mod tests {
    use super::{
        DEFAULT_FUEL_PER_CALL, DEFAULT_MAX_INSTANCES, DEFAULT_MAX_MEMORY_BYTES, EntryIndex,
        COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE, CORE_ENGINE_PROFILE, GUEST_ENGINE_ID,
        GuestAllocationStrategy, GuestCallResponse, GuestHookDispatch, GuestPoolConfig,
        WASM_PAGE_BYTES, WASMTIME_VERSION, guest_module_identity, guest_runtime_digest,
        wasm_hooks_enabled, CANONICAL_NAN32_BITS, CANONICAL_NAN64_BITS, canonicalize_nan32,
        canonicalize_nan64,
    };
    use crate::HookError;

    #[test]
    fn nan_canonicalization_rewrites_every_nan_and_nothing_else() {
        for bits in [0x7fc0_0001, 0xffc0_0000, 0x7f80_0001, 0xffa1_2345, CANONICAL_NAN32_BITS] {
            assert!(f32::from_bits(bits).is_nan());
            assert_eq!(canonicalize_nan32(bits), CANONICAL_NAN32_BITS);
        }
        for bits in [0, 0x8000_0000, 0x7f80_0000, 0xff80_0000, 1.5f32.to_bits(), 1] {
            assert_eq!(canonicalize_nan32(bits), bits);
        }
        for bits in [
            0x7ff8_0000_0000_0001,
            0xfff8_0000_0000_0000,
            0x7ff0_0000_0000_0001,
            CANONICAL_NAN64_BITS,
        ] {
            assert!(f64::from_bits(bits).is_nan());
            assert_eq!(canonicalize_nan64(bits), CANONICAL_NAN64_BITS);
        }
        for bits in [0, 0x8000_0000_0000_0000, 0x7ff0_0000_0000_0000, (-2.5f64).to_bits(), 1] {
            assert_eq!(canonicalize_nan64(bits), bits);
        }
    }

    #[test]
    fn runtime_digest_covers_providers_and_pool_config() {
        let id = guest_module_identity(COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE, &[b"consumer"]);
        let config = GuestPoolConfig::default();
        let p1 = [1_u8; 32];
        let p2 = [2_u8; 32];
        let base = guest_runtime_digest(id, &config, &[p1, p2]);
        assert_eq!(base, guest_runtime_digest(id, &config, &[p2, p1]), "provider order is irrelevant");
        assert_ne!(base, guest_runtime_digest(id, &config, &[p1]), "dropping a provider changes it");
        assert_ne!(base, guest_runtime_digest(id, &config, &[p1, [3; 32]]), "provider digest is folded");
        assert_ne!(base, guest_runtime_digest(id, &config, &[]));
        for changed in [
            GuestPoolConfig { fuel_per_call: config.fuel_per_call + 1, ..config },
            GuestPoolConfig { max_instances: config.max_instances + 1, ..config },
            GuestPoolConfig { max_memory_bytes: config.max_memory_bytes * 2, ..config },
            GuestPoolConfig { fallback_to_ondemand: !config.fallback_to_ondemand, ..config },
        ] {
            assert_ne!(base, guest_runtime_digest(id, &changed, &[p1, p2]), "{changed:?}");
        }
        let other = guest_module_identity(COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE, &[b"other"]);
        assert_ne!(base, guest_runtime_digest(other, &config, &[p1, p2]));
        let echo = EchoGuest { config };
        assert_eq!(echo.runtime_digest(), None);
    }

    #[test]
    fn engine_profiles_pin_disabled_proposals() {
        for profile in [CORE_ENGINE_PROFILE, COMPONENT_ENGINE_PROFILE] {
            for flag in ["no_gc", "no_memory64", "no_exceptions", "nan_canonicalization"] {
                assert!(profile.split(';').any(|p| p == flag), "{profile} lacks {flag}");
            }
        }
    }

    struct EchoGuest {
        config: GuestPoolConfig,
    }

    #[test]
    fn wasmtime_version_const_matches_cargo_lock() {
        let lock = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../Cargo.lock"))
            .expect("read workspace Cargo.lock");
        let mut lines = lock.lines();
        let mut versions = Vec::new();
        while let Some(line) = lines.next() {
            if line == "name = \"wasmtime\"" {
                let version = lines
                    .next()
                    .and_then(|v| v.strip_prefix("version = \""))
                    .and_then(|v| v.strip_suffix('"'))
                    .expect("version follows name");
                versions.push(version.to_owned());
            }
        }
        assert_eq!(versions, [WASMTIME_VERSION], "bump WASMTIME_VERSION with the lockfile");
    }

    #[test]
    fn guest_module_identity_covers_bytes_engine_and_profile() {
        let a = guest_module_identity(GUEST_ENGINE_ID, CORE_ENGINE_PROFILE, &[b"module-a"]);
        assert_eq!(a, guest_module_identity(GUEST_ENGINE_ID, CORE_ENGINE_PROFILE, &[b"module-a"]));
        assert_ne!(a, guest_module_identity(GUEST_ENGINE_ID, CORE_ENGINE_PROFILE, &[b"module-b"]));
        assert_ne!(
            a,
            guest_module_identity(COMPONENT_ENGINE_ID, CORE_ENGINE_PROFILE, &[b"module-a"])
        );
        assert_ne!(
            a,
            guest_module_identity(GUEST_ENGINE_ID, COMPONENT_ENGINE_PROFILE, &[b"module-a"])
        );
        assert_ne!(
            guest_module_identity(GUEST_ENGINE_ID, CORE_ENGINE_PROFILE, &[b"ab", b"c"]),
            guest_module_identity(GUEST_ENGINE_ID, CORE_ENGINE_PROFILE, &[b"a", b"bc"]),
            "parts are length-prefixed"
        );
        let echo = EchoGuest {
            config: GuestPoolConfig::default(),
        };
        assert_eq!(echo.module_identity(), None, "custom dispatchers are unkeyable by default");
    }

    impl GuestHookDispatch for EchoGuest {
        fn pool_config(&self) -> &GuestPoolConfig {
            &self.config
        }

        fn supports_entry(&self, entry: EntryIndex) -> bool {
            entry.0 == 0
        }

        fn invoke(
            &self,
            entry: EntryIndex,
            request_payload: &[u8],
        ) -> Result<GuestCallResponse, HookError> {
            if !self.supports_entry(entry) {
                return Err(HookError::UnknownHook(format!("guest entry {}", entry.0)));
            }
            let strategy_used = self.config.select_strategy(0)?;
            Ok(GuestCallResponse {
                payload: request_payload.to_vec(),
                strategy_used,
            })
        }
    }

    #[test]
    fn default_config_caps_memory_at_64_mib() {
        let config = GuestPoolConfig::default();
        assert_eq!(config.max_instances, DEFAULT_MAX_INSTANCES);
        assert_eq!(config.max_memory_bytes, DEFAULT_MAX_MEMORY_BYTES);
        assert_eq!(config.max_memory_bytes, 64 * 1024 * 1024);
        assert_eq!(config.fuel_per_call, DEFAULT_FUEL_PER_CALL);
        assert!(config.fallback_to_ondemand);
        assert!(config.validate().is_ok());
        assert_eq!(config.per_instance_memory_bytes(), 4 * 1024 * 1024);
    }

    #[test]
    fn strategy_selection_respects_pool_cap_and_fallback() {
        let fallback_on = GuestPoolConfig {
            max_instances: 2,
            max_memory_bytes: 2 * WASM_PAGE_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: DEFAULT_FUEL_PER_CALL,
        };
        assert_eq!(
            fallback_on.select_strategy(0),
            Ok(GuestAllocationStrategy::Pooled)
        );
        assert_eq!(
            fallback_on.select_strategy(1),
            Ok(GuestAllocationStrategy::Pooled)
        );
        assert_eq!(
            fallback_on.select_strategy(2),
            Ok(GuestAllocationStrategy::OnDemandFallback)
        );

        let fallback_off = GuestPoolConfig {
            fallback_to_ondemand: false,
            ..fallback_on
        };
        assert!(matches!(
            fallback_off.select_strategy(2),
            Err(HookError::GuestResourceExhausted(_))
        ));
    }

    #[test]
    fn validation_rejects_under_one_page_or_unusable_pool() {
        let tiny_mem = GuestPoolConfig {
            max_instances: 1,
            max_memory_bytes: WASM_PAGE_BYTES - 1,
            fallback_to_ondemand: true,
            fuel_per_call: DEFAULT_FUEL_PER_CALL,
        };
        assert!(matches!(tiny_mem.validate(), Err(HookError::DomainError(_))));

        let zero_fuel = GuestPoolConfig {
            max_instances: 1,
            max_memory_bytes: WASM_PAGE_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: 0,
        };
        assert!(matches!(zero_fuel.validate(), Err(HookError::DomainError(_))));

        let zero_paths = GuestPoolConfig {
            max_instances: 0,
            max_memory_bytes: WASM_PAGE_BYTES,
            fallback_to_ondemand: false,
            fuel_per_call: DEFAULT_FUEL_PER_CALL,
        };
        assert!(matches!(
            zero_paths.validate(),
            Err(HookError::DomainError(_))
        ));
    }

    #[test]
    fn mock_guest_dispatch_invokes_supported_entries() {
        let guest = EchoGuest {
            config: GuestPoolConfig::default(),
        };
        let response = guest
            .invoke(EntryIndex(0), b"hello")
            .expect("entry 0 should succeed");
        assert_eq!(response.payload, b"hello");
        assert_eq!(response.strategy_used, GuestAllocationStrategy::Pooled);
        assert!(matches!(
            guest.invoke(EntryIndex(1), b""),
            Err(HookError::UnknownHook(_))
        ));
        assert_eq!(wasm_hooks_enabled(), cfg!(feature = "wasm-hooks"));
    }
}
