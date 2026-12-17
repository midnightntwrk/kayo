#![forbid(unsafe_code)]
//! Sibling code-generation backends consuming [`crate::lang::core_ir::CoreProgram`].

pub mod lean;
pub mod native;
pub mod symbolic;
pub mod tooling;

use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;

/// Relative file path + UTF-8 source contents emitted by a backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedFile {
    /// Relative path inside the backend's output directory.
    pub path: String,
    /// Emitted source contents.
    pub contents: String,
}

/// Collection of files emitted by a single backend.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BackendOutput {
    /// Generated files in deterministic order.
    pub files: Vec<EmittedFile>,
}

/// Uniform interface implemented by all 4 sibling backends (`SymbolicLayer`, `NativeLayer`,
/// `LeanLayer`, `ToolingLayer`).
pub trait Backend {
    /// Emit files for a sealed [`CoreProgram`].
    ///
    /// # Errors
    ///
    /// Returns [`LangError::Backend`] if emission fails.
    fn emit(&self, core: &CoreProgram) -> Result<BackendOutput, LangError>;
}
