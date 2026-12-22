//! Hook tape configuration of [`WasmHookRuntime`].
//!
//! Every Wasm hook runs without host imports in a fresh fuel-metered store, so each call is
//! [`HookPurity::Pure`] and a taped runtime records every successful call.
//! A rejected call surfaces as [`crate::HookError::AckermannViolation`].

use crate::tape::{SharedHookTape, TapeMode, TapeSnapshot};
use crate::{HookPurity, WasmHookRuntime};

impl WasmHookRuntime {
    /// Returns the hook tape of the loaded binary, or `None` when its runtime is compiled out.
    #[must_use]
    pub const fn hook_tape(&self) -> Option<&SharedHookTape> {
        match self {
            #[cfg(feature = "wasm-components")]
            Self::Component(c) => Some(c.hook_tape()),
            #[cfg(not(feature = "wasm-components"))]
            Self::Component(_) => None,
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => Some(m.hook_tape()),
            #[cfg(not(feature = "wasm-hooks"))]
            Self::CoreModule(_) => None,
        }
    }

    /// Returns the purity of every hook served by this runtime.
    #[must_use]
    pub const fn hook_purity(&self) -> HookPurity {
        HookPurity::Pure
    }

    /// Replaces the hook tape with an empty recorder for `mode`.
    pub fn set_tape_mode(&mut self, mode: TapeMode) {
        match self {
            #[cfg(feature = "wasm-components")]
            Self::Component(c) => c.set_tape_mode(mode),
            #[cfg(not(feature = "wasm-components"))]
            Self::Component(_) => {}
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => m.set_tape_mode(mode),
            #[cfg(not(feature = "wasm-hooks"))]
            Self::CoreModule(_) => {}
        }
        let _ = mode;
    }

    /// Returns this runtime recording pure hook calls under `mode`
    /// (default [`TapeMode::Untaped`]).
    #[must_use]
    pub fn with_tape_mode(mut self, mode: TapeMode) -> Self {
        self.set_tape_mode(mode);
        self
    }

    /// Returns the recording mode of the hook tape.
    #[must_use]
    pub fn tape_mode(&self) -> TapeMode {
        self.hook_tape()
            .map_or(TapeMode::Untaped, SharedHookTape::mode)
    }

    /// Returns the streaming BLAKE3 tape digest, or `None` when untaped.
    #[must_use]
    pub fn tape_digest(&self) -> Option<[u8; 32]> {
        self.hook_tape().and_then(SharedHookTape::digest)
    }

    /// Returns a snapshot of the hook tape, or `None` when untaped.
    #[must_use]
    pub fn tape_snapshot(&self) -> Option<TapeSnapshot> {
        self.hook_tape().and_then(SharedHookTape::snapshot)
    }

    /// Returns a snapshot of the hook tape and resets it to an empty recorder of the same mode,
    /// or `None` when untaped.
    #[must_use]
    pub fn take_tape_snapshot(&self) -> Option<TapeSnapshot> {
        self.hook_tape().and_then(SharedHookTape::take_snapshot)
    }
}
