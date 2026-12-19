#![forbid(unsafe_code)]
//! Multi-file `kayo.toml` project manifest loader & hook binding metadata.

use crate::lang::ast::Program;
use crate::lang::core_eval::{EvalOutcome, eval_program_with_wasm_hooks};
use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;
use crate::lang::load_and_elaborate_with_overrides;
use kayo_hooks::{GuestPoolConfig, WasmHookRuntime};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawKayoManifest {
    package: RawKayoPackage,
    #[serde(default)]
    hooks: BTreeMap<String, RawHookLinkSpec>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawKayoPackage {
    #[serde(default)]
    name: String,
    #[serde(default = "default_pkg_version")]
    version: String,
    #[expect(dead_code, reason = "validated as known kayo.toml package field")]
    #[serde(default)]
    edition: Option<String>,
    entry: PathBuf,
}

fn default_pkg_version() -> String {
    "0.1.0".to_owned()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawHookLinkSpec {
    #[serde(default)]
    wasm: Option<PathBuf>,
    #[serde(default, rename = "crate")]
    crate_dir: Option<PathBuf>,
}

/// Hook implementation linkage declared under `[hooks.<Name>]` in `kayo.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HookLinkSpec {
    /// Optional compiled WASM guest module path (relative to `kayo.toml`).
    pub wasm: Option<PathBuf>,
    /// Optional Rust guest crate directory (relative to `kayo.toml`).
    pub crate_dir: Option<PathBuf>,
}

/// Parsed `kayo.toml` package manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KayoManifest {
    /// Package name (`[package] name`).
    pub name: String,
    /// Package version (`[package] version`).
    pub version: String,
    /// Entry `.kayo` file path relative to the manifest directory.
    pub entry: PathBuf,
    /// Directory containing `kayo.toml`.
    pub root_dir: PathBuf,
    /// External hook bindings (`[hooks.<Name>]`).
    pub hooks: BTreeMap<String, HookLinkSpec>,
}

impl KayoManifest {
    /// Parse a `kayo.toml` file from disk.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] on I/O failure or malformed manifest.
    pub fn load(path: &Path) -> Result<Self, LangError> {
        let manifest_path = if path.is_dir() {
            path.join("kayo.toml")
        } else {
            path.to_path_buf()
        };
        let root_dir = manifest_path
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let raw = std::fs::read_to_string(&manifest_path).map_err(|e| LangError::Io {
            context: manifest_path.display().to_string(),
            detail: e.to_string(),
        })?;
        Self::parse(&raw, root_dir)
    }

    /// Parse `kayo.toml` text given its root directory (rejecting unknown sections/fields).
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if TOML parsing fails, unknown fields exist, or `[package] entry` is missing.
    pub fn parse(src: &str, root_dir: PathBuf) -> Result<Self, LangError> {
        let context = root_dir.join("kayo.toml").display().to_string();
        let raw: RawKayoManifest = toml::from_str(src).map_err(|e| LangError::Io {
            context,
            detail: format!("kayo.toml parse error: {e}"),
        })?;
        let hooks = raw
            .hooks
            .into_iter()
            .map(|(k, v)| {
                (
                    k,
                    HookLinkSpec {
                        wasm: v.wasm.map(|p| root_dir.join(p)),
                        crate_dir: v.crate_dir.map(|p| root_dir.join(p)),
                    },
                )
            })
            .collect();
        Ok(Self {
            name: raw.package.name,
            version: raw.package.version,
            entry: raw.package.entry,
            root_dir,
            hooks,
        })
    }

    /// Absolute/resolved path to the entry `.kayo` file.
    #[must_use]
    pub fn entry_path(&self) -> PathBuf {
        self.root_dir.join(&self.entry)
    }
}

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
    /// Load any existing compiled `.wasm` guest hook binaries (WebAssembly Components or legacy
    /// Core Wasm ABI v1 modules, auto-detected from header) declared in `[hooks.<Name>]` of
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
                let disp =
                    WasmHookRuntime::from_wasm_file(wasm_path, GuestPoolConfig::default())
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
