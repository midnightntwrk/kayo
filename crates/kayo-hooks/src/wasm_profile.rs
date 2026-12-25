//! The single WebAssembly feature profile shared by every Wasmtime engine and every
//! `wasmparser` validator in Kayo.
//!
//! Every engine (Core ABI guests, Component Model hooks, IDE provider components, the core
//! reference oracle, and the `.wast` oracle) is configured by [`WasmProfile::wasmtime_config`],
//! and every independent decoder validates with [`WasmProfile::wasm_features`]. Both read the
//! same [`PROPOSALS`] table, so the oracle and the driver always judge the same language.
//! Profiles may additionally enable the Component Model, exception handling, and epoch
//! interruption; resource limiters are wired per store.

use wasmparser::WasmFeatures;

#[cfg(feature = "wasm-hooks")]
use crate::HookError;

/// Maximum native stack, in bytes, that guest WebAssembly code may consume.
pub const MAX_WASM_STACK: usize = 512 * 1024;

/// One WebAssembly proposal whose enablement the profile pins explicitly.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmProposal {
    /// Multiple results and block parameters.
    MultiValue,
    /// Bulk memory and table instructions.
    BulkMemory,
    /// `funcref`/`externref` values and multiple tables.
    ReferenceTypes,
    /// Fixed-width 128-bit SIMD.
    Simd,
    /// Relaxed (non-deterministic) SIMD.
    RelaxedSimd,
    /// `return_call` and `return_call_indirect`.
    TailCall,
    /// Multiple linear memories per module.
    MultiMemory,
    /// Extended constant expressions.
    ExtendedConst,
    /// Typed function references.
    FunctionReferences,
    /// Garbage-collected struct and array types.
    Gc,
    /// 64-bit linear memories and tables.
    Memory64,
    /// Exception handling.
    Exceptions,
}

/// Explicit enablement of every pinned proposal, shared by Wasmtime and `wasmparser`.
pub const PROPOSALS: &[(WasmProposal, bool)] = &[
    (WasmProposal::MultiValue, true),
    (WasmProposal::BulkMemory, true),
    (WasmProposal::ReferenceTypes, true),
    (WasmProposal::Simd, true),
    (WasmProposal::RelaxedSimd, false),
    (WasmProposal::TailCall, true),
    (WasmProposal::MultiMemory, true),
    (WasmProposal::ExtendedConst, true),
    (WasmProposal::FunctionReferences, false),
    (WasmProposal::Gc, false),
    (WasmProposal::Memory64, false),
    (WasmProposal::Exceptions, false),
];

impl WasmProposal {
    /// Returns the profile token naming this proposal.
    #[must_use]
    pub const fn token(self) -> &'static str {
        match self {
            Self::MultiValue => "multi_value",
            Self::BulkMemory => "bulk_memory",
            Self::ReferenceTypes => "reference_types",
            Self::Simd => "simd",
            Self::RelaxedSimd => "relaxed_simd",
            Self::TailCall => "tail_call",
            Self::MultiMemory => "multi_memory",
            Self::ExtendedConst => "extended_const",
            Self::FunctionReferences => "function_references",
            Self::Gc => "gc",
            Self::Memory64 => "memory64",
            Self::Exceptions => "exceptions",
        }
    }

    /// Returns the `wasmparser` feature flag of this proposal.
    #[must_use]
    pub const fn feature(self) -> WasmFeatures {
        match self {
            Self::MultiValue => WasmFeatures::MULTI_VALUE,
            Self::BulkMemory => WasmFeatures::BULK_MEMORY,
            Self::ReferenceTypes => WasmFeatures::REFERENCE_TYPES,
            Self::Simd => WasmFeatures::SIMD,
            Self::RelaxedSimd => WasmFeatures::RELAXED_SIMD,
            Self::TailCall => WasmFeatures::TAIL_CALL,
            Self::MultiMemory => WasmFeatures::MULTI_MEMORY,
            Self::ExtendedConst => WasmFeatures::EXTENDED_CONST,
            Self::FunctionReferences => WasmFeatures::FUNCTION_REFERENCES,
            Self::Gc => WasmFeatures::GC,
            Self::Memory64 => WasmFeatures::MEMORY64,
            Self::Exceptions => WasmFeatures::EXCEPTIONS,
        }
    }

    #[cfg(feature = "wasm-hooks")]
    fn apply(self, cfg: &mut wasmtime::Config, enabled: bool) {
        match self {
            Self::MultiValue => cfg.wasm_multi_value(enabled),
            Self::BulkMemory => cfg.wasm_bulk_memory(enabled),
            Self::ReferenceTypes => cfg.wasm_reference_types(enabled),
            Self::Simd => cfg.wasm_simd(enabled),
            Self::RelaxedSimd => cfg.wasm_relaxed_simd(enabled),
            Self::TailCall => cfg.wasm_tail_call(enabled),
            Self::MultiMemory => cfg.wasm_multi_memory(enabled),
            Self::ExtendedConst => cfg.wasm_extended_const(enabled),
            Self::FunctionReferences => cfg.wasm_function_references(enabled),
            Self::Gc => cfg.wasm_gc(enabled),
            Self::Memory64 => cfg.wasm_memory64(enabled),
            Self::Exceptions => cfg.wasm_exceptions(enabled),
        };
    }
}

/// Features every Wasm 1.0 engine supports without a configuration switch.
const BASELINE_FEATURES: WasmFeatures = WasmFeatures::FLOATS
    .union(WasmFeatures::GC_TYPES)
    .union(WasmFeatures::MUTABLE_GLOBAL)
    .union(WasmFeatures::SATURATING_FLOAT_TO_INT)
    .union(WasmFeatures::SIGN_EXTENSION);

/// The Kayo WebAssembly engine profile.
///
/// Profiles share [`PROPOSALS`] and may additionally enable the Component Model, WebAssembly
/// exception handling, and epoch interruption.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WasmProfile {
    component_model: bool,
    /// Whether Wasm 3.0 exception handling (`try_table`, `throw`, tags) is enabled.
    pub exceptions: bool,
    /// Whether Wasmtime epoch-based interruption is enabled on engines built from this profile.
    pub epoch_interruption: bool,
}

impl WasmProfile {
    /// Profile of core-only engines (Core ABI v1 guests and the core reference oracle).
    pub const CORE: Self = Self {
        component_model: false,
        exceptions: false,
        epoch_interruption: false,
    };

    /// Profile of Component Model engines (component hooks and the `.wast` oracle).
    pub const COMPONENT: Self = Self {
        component_model: true,
        exceptions: false,
        epoch_interruption: false,
    };

    /// Profile of IDE provider Component Model engines (with exceptions and epoch interruption).
    pub const IDE_COMPONENT: Self = Self {
        component_model: true,
        exceptions: true,
        epoch_interruption: true,
    };

    /// Returns whether this profile enables the Component Model.
    #[must_use]
    pub const fn component_model(self) -> bool {
        self.component_model
    }

    /// Returns the `wasmparser` features that accept exactly the modules this profile's
    /// Wasmtime engines accept.
    #[must_use]
    pub fn wasm_features(self) -> WasmFeatures {
        let mut features = BASELINE_FEATURES;
        for &(proposal, enabled) in PROPOSALS {
            features.set(proposal.feature(), enabled);
        }
        features.set(WasmFeatures::COMPONENT_MODEL, self.component_model);
        if self.exceptions {
            features.set(WasmFeatures::EXCEPTIONS, true);
        }
        features
    }

    /// Returns the canonical `;`-separated description folded into guest cache identities.
    #[must_use]
    pub fn describe(self) -> String {
        let mut parts: Vec<String> = Vec::new();
        if self.component_model {
            parts.push("component_model".to_owned());
        }
        parts.push("consume_fuel".to_owned());
        if self.component_model {
            parts.push("total_memory_cap".to_owned());
        }
        parts.push("nan_canonicalization".to_owned());
        for &(proposal, enabled) in PROPOSALS {
            let prefix = if enabled { "" } else { "no_" };
            parts.push(format!("{prefix}{}", proposal.token()));
        }
        parts.push(format!("max_wasm_stack={MAX_WASM_STACK}"));
        if cfg!(target_arch = "wasm32") {
            for token in [
                "pulley32",
                "no_signals_traps",
                "guard0",
                "reservation0",
                "no_cow",
            ] {
                parts.push(token.to_owned());
            }
        }
        if self.exceptions {
            parts.push("+exceptions".to_owned());
        }
        if self.epoch_interruption {
            parts.push("+epoch".to_owned());
        }
        parts.join(";")
    }

    /// Builds the Wasmtime configuration of this profile.
    ///
    /// Callers may add an allocation strategy; they must not change any Wasm feature.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::Host`] if the `pulley32` target cannot be configured on `wasm32`.
    #[cfg(feature = "wasm-hooks")]
    pub fn wasmtime_config(self) -> Result<wasmtime::Config, HookError> {
        let mut cfg = wasmtime::Config::new();
        cfg.consume_fuel(true)
            .cranelift_nan_canonicalization(true)
            .max_wasm_stack(MAX_WASM_STACK)
            .wasm_component_model(self.component_model);
        for &(proposal, enabled) in PROPOSALS {
            proposal.apply(&mut cfg, enabled);
        }
        cfg.wasm_exceptions(self.exceptions)
            .epoch_interruption(self.epoch_interruption);
        #[cfg(target_arch = "wasm32")]
        {
            cfg.target("pulley32").map_err(|err| {
                HookError::Host(format!("failed to configure pulley32 target: {err}"))
            })?;
            cfg.signals_based_traps(false)
                .memory_guard_size(0)
                .memory_reservation(0)
                .memory_init_cow(false);
        }
        Ok(cfg)
    }

    /// Builds a Wasmtime engine from [`Self::wasmtime_config`].
    ///
    /// # Errors
    ///
    /// Returns [`HookError::Host`] if the configuration is rejected by Wasmtime.
    #[cfg(feature = "wasm-hooks")]
    pub fn engine(self) -> Result<wasmtime::Engine, HookError> {
        engine_from_config(&self.wasmtime_config()?)
    }
}

/// Builds a Wasmtime engine from a configuration derived from [`WasmProfile::wasmtime_config`].
///
/// # Errors
///
/// Returns [`HookError::Host`] if the configuration is rejected by Wasmtime.
#[cfg(feature = "wasm-hooks")]
pub fn engine_from_config(cfg: &wasmtime::Config) -> Result<wasmtime::Engine, HookError> {
    wasmtime::Engine::new(cfg)
        .map_err(|err| HookError::Host(format!("failed to initialize wasmtime engine: {err:#}")))
}

/// Validates a core WebAssembly module against [`WasmProfile::CORE`].
///
/// # Errors
///
/// Returns the validator's message when `bytes` is malformed, ill-typed, or uses a proposal the
/// profile disables.
pub fn validate_core_module(bytes: &[u8]) -> Result<(), String> {
    wasmparser::Validator::new_with_features(WasmProfile::CORE.wasm_features())
        .validate_all(bytes)
        .map(|_| ())
        .map_err(|err| format!("invalid core module: {err}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::guest::{COMPONENT_ENGINE_PROFILE, CORE_ENGINE_PROFILE};

    #[test]
    fn engine_profile_constants_describe_the_profile() {
        assert_eq!(WasmProfile::CORE.describe(), CORE_ENGINE_PROFILE);
        assert_eq!(WasmProfile::COMPONENT.describe(), COMPONENT_ENGINE_PROFILE);
    }

    #[test]
    fn profiles_differ_only_in_the_component_model() {
        let core = WasmProfile::CORE.wasm_features();
        let component = WasmProfile::COMPONENT.wasm_features();
        assert_eq!(
            core.symmetric_difference(component),
            WasmFeatures::COMPONENT_MODEL
        );
        for flag in [
            WasmFeatures::GC,
            WasmFeatures::MEMORY64,
            WasmFeatures::EXCEPTIONS,
            WasmFeatures::RELAXED_SIMD,
            WasmFeatures::THREADS,
        ] {
            assert!(!core.contains(flag), "{flag:?} must be disabled");
        }
        for flag in [
            WasmFeatures::TAIL_CALL,
            WasmFeatures::MULTI_VALUE,
            WasmFeatures::BULK_MEMORY,
            WasmFeatures::REFERENCE_TYPES,
        ] {
            assert!(core.contains(flag), "{flag:?} must be enabled");
        }
    }

    const PROBES: &[(&str, &str)] = &[
        (
            "tail_call",
            "(module (func $f (return_call $f)))",
        ),
        (
            "multi_value",
            "(module (func (result i32 i32) i32.const 1 i32.const 2))",
        ),
        (
            "bulk_memory",
            "(module (memory 1) (func (memory.fill (i32.const 0) (i32.const 0) (i32.const 0))))",
        ),
        ("multi_memory", "(module (memory 0) (memory 0))"),
        ("memory64", "(module (memory i64 1))"),
        ("shared_memory", "(module (memory 1 1 shared))"),
        ("gc", "(module (type (struct (field i32))))"),
        ("exceptions", "(module (tag $e) (func (try_table (catch_all 0))))"),
        ("ill_typed", "(module (func (result i32) i64.const 0))"),
    ];

    fn encode(src: &str) -> Vec<u8> {
        let buf = wast::parser::ParseBuffer::new(src).expect("lex");
        let mut wat = wast::parser::parse::<wast::Wat<'_>>(&buf).expect("parse");
        wat.encode().expect("encode")
    }

    #[test]
    fn validator_rejects_disabled_proposals() {
        for (name, src) in PROBES {
            let accepted = validate_core_module(&encode(src)).is_ok();
            let expected = matches!(*name, "tail_call" | "multi_value" | "bulk_memory" | "multi_memory");
            assert_eq!(accepted, expected, "{name}");
        }
    }

    #[test]
    fn ide_component_differs_from_component_in_exceptions_and_describe() {
        const {
            assert!(!WasmProfile::CORE.exceptions);
            assert!(!WasmProfile::CORE.epoch_interruption);
            assert!(!WasmProfile::COMPONENT.exceptions);
            assert!(!WasmProfile::COMPONENT.epoch_interruption);
            assert!(WasmProfile::IDE_COMPONENT.component_model());
            assert!(WasmProfile::IDE_COMPONENT.exceptions);
            assert!(WasmProfile::IDE_COMPONENT.epoch_interruption);
        }

        let component = WasmProfile::COMPONENT.wasm_features();
        let ide = WasmProfile::IDE_COMPONENT.wasm_features();
        assert_eq!(component.symmetric_difference(ide), WasmFeatures::EXCEPTIONS);
        assert!(ide.contains(WasmFeatures::EXCEPTIONS));

        let component_desc = WasmProfile::COMPONENT.describe();
        let ide_desc = WasmProfile::IDE_COMPONENT.describe();
        assert_ne!(component_desc, ide_desc);
        assert_eq!(ide_desc, format!("{component_desc};+exceptions;+epoch"));
    }

    #[test]
    fn ide_component_validates_try_table_while_component_rejects_it() {
        let bytes = encode("(module (tag $e) (func (try_table (catch_all 0))))");
        assert!(
            wasmparser::Validator::new_with_features(WasmProfile::COMPONENT.wasm_features())
                .validate_all(&bytes)
                .is_err(),
            "COMPONENT must reject try_table exceptions"
        );
        assert!(
            wasmparser::Validator::new_with_features(WasmProfile::IDE_COMPONENT.wasm_features())
                .validate_all(&bytes)
                .is_ok(),
            "IDE_COMPONENT must accept try_table exceptions"
        );
    }

    #[cfg(feature = "wasm-components")]
    #[test]
    fn ide_component_builds_valid_wasmtime_engine() {
        let engine = WasmProfile::IDE_COMPONENT
            .engine()
            .expect("IDE_COMPONENT must construct a valid wasmtime::Engine");
        let bytes = encode("(module (tag $e) (func (try_table (catch_all 0))))");
        wasmtime::Module::new(&engine, &bytes)
            .expect("IDE_COMPONENT engine must accept try_table exceptions");
    }

    #[cfg(feature = "wasm-components")]
    #[test]
    fn validator_and_every_engine_accept_the_same_probes() {
        for profile in [
            WasmProfile::CORE,
            WasmProfile::COMPONENT,
            WasmProfile::IDE_COMPONENT,
        ] {
            let engine = profile.engine().expect("engine");
            for (name, src) in PROBES {
                let bytes = encode(src);
                let by_validator = wasmparser::Validator::new_with_features(profile.wasm_features())
                    .validate_all(&bytes)
                    .is_ok();
                let by_engine = wasmtime::Module::new(&engine, &bytes).is_ok();
                assert_eq!(by_validator, by_engine, "{name} under {profile:?}");
            }
        }
    }
}
