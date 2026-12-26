#![forbid(unsafe_code)]
//! Single-source builtin hook registry, domain value math, and guest-hook runtime contracts.

pub mod bytes_string;
pub mod float_exact;
pub mod float_format;
pub mod guest;
pub mod ide_wit;
pub mod mint;
pub mod registry;
pub mod small_int;
pub mod tape;
#[cfg(feature = "wasm-components")]
pub mod wasm_component;
#[cfg(not(feature = "wasm-components"))]
pub mod wasm_disabled;
#[cfg(feature = "wasm-components")]
pub mod wast_oracle;
#[cfg(feature = "wasm-hooks")]
pub mod wasm_guest;
#[cfg(feature = "wasm-hooks")]
mod wasm_limits;
mod wasm_tape;
pub mod wasm_profile;

use thiserror::Error;

#[cfg(feature = "wasm-hooks")]
pub use wasm_profile::engine_from_config;
pub use wasm_profile::{
    MAX_WASM_STACK, PROPOSALS, WasmProfile, WasmProposal, validate_core_module,
};

pub use bytes_string::{ByteEncoding, Endianness, Signedness};
pub use float_exact::{
    ExactFloat, ExactFloatError, ExactFloatKind, ExactResult, MAX_EXACT_EXPONENT_BITS,
    MAX_EXACT_PRECISION, MAX_PAYNE_HANEK_EXP, MAX_TRANSCENDENTAL_PRECISION, RationalRound,
};
pub use float_format::{
    FloatFormat, FloatLiteral, FloatValueKind, LN2_DECIMAL, PI_DECIMAL, RoundingMode,
};
pub use guest::{
    CANONICAL_NAN32_BITS, CANONICAL_NAN64_BITS, COMPONENT_ENGINE_ID, COMPONENT_ENGINE_PROFILE,
    CORE_ENGINE_PROFILE, ComponentVal, DEFAULT_FUEL_PER_CALL, DEFAULT_MAX_INSTANCES,
    DEFAULT_MAX_MEMORY_BYTES, EntryIndex, GUEST_ENGINE_ID, GuestAllocationStrategy,
    GuestCallResponse, GuestHookDispatch, GuestPoolConfig, POOLING_ALLOCATOR_ENABLED,
    WASM_PAGE_BYTES, WASMTIME_VERSION, WasmBinaryKind, canonicalize_nan32, canonicalize_nan64,
    guest_module_identity, guest_runtime_digest, to_wit_kebab, wasm_components_enabled,
    wasm_hooks_enabled,
};
pub use mint::{MAX_MINT_WIDTH, MIntValue};
pub use registry::{
    HOOK_REGISTRY, HookDescriptor, HookDomain, HookId, HookPurity, all_hooks, descriptor,
    lookup_hook,
};
pub use small_int::SmallInt;
pub use tape::{
    AckermannViolation, DEFAULT_RING_CAPACITY, HookTapeRecorder, SharedHookTape, TapeDecodeError,
    TapeEntry, TapeMode, TapeSnapshot, hash_args, hash_component_args, hash_component_ret,
    hash_ret, verify_ackermann_congruence,
};
#[cfg(feature = "wasm-components")]
pub use wasm_component::{
    CoreWasmVal, WasmComponentDispatcher, WasmHookRuntime, componentize_core_module,
    run_core_wasm_export, run_core_wasm_sequence,
};
#[cfg(feature = "wasm-components")]
pub use wast_oracle::{WastActionOutcome, WastOracleVal, run_wast_script_oracle};
#[cfg(not(feature = "wasm-components"))]
pub use wasm_disabled::{
    CoreWasmVal, WasmComponentDispatcher, WasmHookRuntime, WastActionOutcome, WastOracleVal,
    componentize_core_module, run_core_wasm_export, run_core_wasm_sequence,
    run_wast_script_oracle,
};

/// Validates a WIT document string with `wit-parser` (gated on `wit-validate`, independent of `wasm-hooks`).
///
/// # Errors
///
/// Returns [`HookError::InvalidEncoding`] if the WIT document fails parsing or type-checking.
#[cfg(feature = "wit-validate")]
pub fn validate_wit_document(wit_source: &str) -> Result<(), HookError> {
    let mut resolve = wit_parser::Resolve::new();
    let group = wit_parser::UnresolvedPackageGroup::parse("hooks.wit", wit_source)
        .map_err(|(_, err)| HookError::InvalidEncoding(format!("WIT parse error: {err}")))?;
    let _ = resolve
        .push_group(group)
        .map_err(|err| HookError::InvalidEncoding(format!("WIT resolve error: {err}")))?;
    Ok(())
}
#[cfg(feature = "wasm-hooks")]
pub use wasm_guest::{
    GUEST_ALLOC_EXPORT, GUEST_HOOK_CALL_EXPORT, GUEST_MEMORY_EXPORT, WasmGuestDispatcher,
};
#[cfg(not(feature = "wasm-hooks"))]
pub use wasm_disabled::{
    GUEST_ALLOC_EXPORT, GUEST_HOOK_CALL_EXPORT, GUEST_MEMORY_EXPORT, WasmGuestDispatcher,
};

/// Errors produced during hook resolution, domain math, or guest hook dispatch.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum HookError {
    /// Requested hook name is not present in the descriptor registry.
    #[error("unknown hook `{0}`")]
    UnknownHook(String),
    /// Argument count did not match the descriptor arity.
    #[error("hook `{name}` expected {expected} arguments, got {actual}")]
    ArityMismatch {
        /// Hook canonical name.
        name: &'static str,
        /// Expected argument count.
        expected: u8,
        /// Actual argument count.
        actual: usize,
    },
    /// Division or remainder with a zero divisor.
    #[error("division by zero")]
    DivisionByZero,
    /// Input falls outside the hook's mathematical domain.
    #[error("domain error: {0}")]
    DomainError(String),
    /// Byte encoding name is unknown or byte sequence is ill-formed for the encoding.
    #[error("invalid encoding: {0}")]
    InvalidEncoding(String),
    /// Computed result would exceed the configured size bound.
    #[error("result too large: {detail}")]
    ResultTooLarge {
        /// Description of the exceeded limit.
        detail: String,
    },
    /// Guest code trapped (a Wasmtime trap or a recognized canonical-ABI violation by the
    /// guest) or reported an error through its ABI.
    #[error("guest hook trap: {0}")]
    GuestTrap(String),
    /// The host refused or failed the operation before or around guest execution: engine
    /// configuration, compilation, unsupported or mismatched types, linking, or an argument that
    /// does not match the callee signature.
    #[error("guest hook host error: {0}")]
    Host(String),
    /// Guest hook exhausted memory, fuel, or pool capacity.
    #[error("guest hook resource exhausted: {0}")]
    GuestResourceExhausted(String),
    /// A pure hook returned different results for the same arguments on the hook tape.
    #[error("pure hook tape Ackermann violation: {0}")]
    AckermannViolation(#[source] Box<AckermannViolation>),
}

#[cfg(test)]
mod error_source_tests {
    use super::*;
    use std::error::Error as _;

    #[test]
    fn ackermann_violation_exposes_error_source() {
        let inner = AckermannViolation {
            fn_id: 1,
            args_hash: [0u8; 32],
            first_ret_hash: [1u8; 32],
            conflicting_ret_hash: [2u8; 32],
            first_index: 0,
            conflicting_index: 1,
        };
        let err = HookError::AckermannViolation(Box::new(inner));
        assert!(err.source().is_some(), "HookError::AckermannViolation must expose Error::source");
    }
}
