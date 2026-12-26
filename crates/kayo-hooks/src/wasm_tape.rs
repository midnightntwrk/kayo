//! Hook tape configuration of [`WasmHookRuntime`].
//!
//! Every Wasm hook runs without host imports in a fresh fuel-metered store, so each call is
//! [`HookPurity::Pure`] and a taped runtime records every call that reaches the guest, including
//! one that fails.
//! A rejected call surfaces as [`crate::HookError::AckermannViolation`].

use crate::tape::{
    HookCallRepro, SharedHookTape, TapeMismatch, TapeMode, TapeSnapshot,
};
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
        self.set_hook_tape(SharedHookTape::new(mode));
    }

    /// Replaces the hook tape, for example with a [`SharedHookTape::replaying`] cassette.
    pub fn set_hook_tape(&mut self, tape: SharedHookTape) {
        match self {
            #[cfg(feature = "wasm-components")]
            Self::Component(c) => c.set_hook_tape(tape),
            #[cfg(not(feature = "wasm-components"))]
            Self::Component(_) => drop(tape),
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => m.set_hook_tape(tape),
            #[cfg(not(feature = "wasm-hooks"))]
            Self::CoreModule(_) => drop(tape),
        }
    }

    /// Returns a lightweight clone sharing compiled WebAssembly artifacts and pool budgets with
    /// `self`, but bound to `tape`.
    #[must_use]
    pub fn clone_with_hook_tape(&self, tape: SharedHookTape) -> Self {
        match self {
            Self::Component(c) => Self::Component(Box::new(c.clone_with_hook_tape(tape))),
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => Self::CoreModule(Box::new(m.clone_with_hook_tape(tape))),
            #[cfg(not(feature = "wasm-hooks"))]
            Self::CoreModule(m) => Self::CoreModule(m.clone_with_hook_tape(tape)),
        }
    }

    /// Checks that a replay matched every recorded call (see [`SharedHookTape::finish_replay`]).
    ///
    /// # Errors
    ///
    /// Returns the [`TapeMismatch`] of the first call that differs from the tape.
    pub fn finish_replay(&self) -> Result<(), Box<TapeMismatch>> {
        self.hook_tape().map_or(Ok(()), SharedHookTape::finish_replay)
    }

    /// Runs the call of `repro` in a fresh store, bypassing the hook tape, and compares its
    /// outcome with the recorded one.
    ///
    /// # Errors
    ///
    /// Returns a [`TapeMismatch`] when this runtime holds another module or the outcome differs.
    pub fn rerun_call(&self, repro: &HookCallRepro) -> Result<(), Box<TapeMismatch>> {
        repro.check(self.module_identity(), |call| match self {
            #[cfg(feature = "wasm-components")]
            Self::Component(c) => c.rerun(call),
            #[cfg(not(feature = "wasm-components"))]
            Self::Component(_) => disabled(call),
            #[cfg(feature = "wasm-hooks")]
            Self::CoreModule(m) => m.rerun(call),
            #[cfg(not(feature = "wasm-hooks"))]
            Self::CoreModule(_) => disabled(call),
        })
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

#[cfg(not(all(feature = "wasm-hooks", feature = "wasm-components")))]
fn disabled(call: &crate::tape::TapeCall) -> crate::tape::CallOutcome {
    crate::tape::CallOutcome::HostError(format!("the runtime of `{}` is compiled out", call.op))
}
