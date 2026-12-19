#![forbid(unsafe_code)]
//! Multi-file `kayo.toml` project loader & Wasm guest hook runtime attachment.

pub use crate::lang::manifest::{HookLinkSpec, KayoManifest};

use crate::lang::ast::Program;
use crate::lang::core_eval::{EvalOutcome, eval_program_with_wasm_hooks};
use crate::lang::core_ir::CoreProgram;
use crate::lang::load_and_elaborate_with_overrides;
use crate::lang::span::LangError;
use kayo_hooks::{GuestPoolConfig, WasmHookRuntime};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Loaded multi-file `kayo-lang` project (manifest + merged surface program + sealed Core-IR).
#[derive(Debug, Clone)]
pub struct LoadedProject {
    /// Parsed `kayo.toml` manifest.
    pub manifest: KayoManifest,
    /// Merged surface AST across the entry module and all transitive `import`s.
    pub program: Program,
    /// Sealed canonical Core-IR program.
    pub core: CoreProgram,
}

/// Load a `kayo.toml` project directory (or path to `kayo.toml`), recursively merge all
/// `import`ed `.kayo` files, and elaborate into a sealed [`CoreProgram`].
///
/// # Errors
///
/// Returns [`LangError`] on manifest, I/O, parse, or static validation failure.
pub fn load_project(path: &Path) -> Result<LoadedProject, LangError> {
    load_project_with_overrides(path, &BTreeMap::new())
}

/// Same as [`load_project`], applying in-memory source overrides (e.g. from `MUTATIONS.toml`).
///
/// # Errors
///
/// Returns [`LangError`] on manifest, I/O, parse, or static validation failure.
pub fn load_project_with_overrides(
    path: &Path,
    overrides: &BTreeMap<PathBuf, String>,
) -> Result<LoadedProject, LangError> {
    let manifest = KayoManifest::load(path)?;
    let entry_path = manifest.entry_path();
    let (program, core) = load_and_elaborate_with_overrides(&entry_path, overrides)?;
    Ok(LoadedProject {
        manifest,
        program,
        core,
    })
}

impl LoadedProject {
    /// Load any existing compiled `.wasm` guest hook binaries declared in `[hooks.<Name>]` of
    /// `kayo.toml`.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if a declared `.wasm` file exists on disk but fails validation.
    pub fn load_wasm_hooks(&self) -> Result<BTreeMap<String, Arc<WasmHookRuntime>>, LangError> {
        let mut out = BTreeMap::new();
        for (hook_name, link) in &self.manifest.hooks {
            if let Some(wasm_path) = &link.wasm
                && wasm_path.is_file()
            {
                let disp = WasmHookRuntime::from_wasm_file(wasm_path, GuestPoolConfig::default())
                    .map_err(|e| LangError::Io {
                        context: wasm_path.display().to_string(),
                        detail: e.to_string(),
                    })?;
                out.insert(hook_name.clone(), Arc::new(disp));
            }
        }
        Ok(out)
    }

    /// Evaluate the project's test(s) with any compiled `.wasm` guest hooks attached.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if loading a declared `.wasm` guest hook fails.
    pub fn eval_with_wasm_hooks(&self) -> Result<EvalOutcome, LangError> {
        let hooks = self.load_wasm_hooks()?;
        Ok(eval_program_with_wasm_hooks(&self.core, &hooks))
    }
}
