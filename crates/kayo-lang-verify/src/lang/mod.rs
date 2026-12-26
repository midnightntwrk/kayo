#![forbid(unsafe_code)]
//! Verification, sibling backend codegen, Z3 proving, comparison, and mutation layer built atop
//! [`kayo_lang_core`] and [`kayo_lang_eval`].

pub use kayo_lang_core::lang::*;
pub use kayo_lang_eval::lang::{core_eval, eval_spec, ide, ide_contract, ide_provider, project, tool_registry};
pub use kayo_lang_fmt as fmt;
pub use kayo_smt_ir as smt_ir;

pub mod adapter_proto;
pub mod adequacy;
pub mod backend;
pub mod cache;
pub mod campaign;
pub mod compare;
pub mod depset;
pub mod funnel_v2;
pub mod hillclimb;
pub mod ide_native;
pub mod ide_verify;
pub mod ide_wasm;
pub mod itf_export;
pub mod itf_replay;
pub mod kayotrc;
mod native_runner;
pub use native_runner::{NativeJsonOutcome, NativeJsonSession};
pub mod prove;
pub mod selftest_frontend;
pub mod selftest_prims;
pub mod slicing;
pub mod step_driver_wasm;
pub mod tool_judges;
pub mod tool_provider;
pub mod tool_verify;
pub mod trace_engine;
pub mod v2_store;

use backend::lean::LeanBackend;
use backend::native::NativeBackend;
use backend::symbolic::SymbolicBackend;
use backend::tooling::ToolingBackend;
use backend::{Backend, BackendOutput};
use core_ir::CoreProgram;
use std::path::Path;

/// Complete compilation result across the sealed Core-IR and all four sibling backends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledSpec {
    /// Sealed canonical Core-IR program.
    pub core: CoreProgram,
    /// `NativeLayer` zero-interpreter Rust/WASM output.
    pub native: BackendOutput,
    /// `SymbolicLayer` standard KORE output.
    pub symbolic: BackendOutput,
    /// `LeanLayer` deterministic zero-`sorry` Lean 4 output.
    pub lean: BackendOutput,
    /// `ToolingLayer` `TextMate` / Tree-sitter / `unparse` output.
    pub tooling: BackendOutput,
}

/// Compile a `.kayo` source string into sealed [`CoreProgram`] and all four sibling backends.
///
/// # Errors
///
/// Returns [`LangError`] on parse, validation, or backend emission failure.
pub fn compile_spec(source: &str) -> Result<CompiledSpec, LangError> {
    let core = elaborate_spec(source)?;
    compile_core(core)
}

/// Compile a multi-file `.kayo` entry file (resolving `import mod::{...};` from sibling files)
/// into a [`CompiledSpec`].
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, validation, or backend failure.
pub fn compile_path(entry: &Path) -> Result<CompiledSpec, LangError> {
    let (_, core) = load_and_elaborate_with_overrides(entry, &std::collections::BTreeMap::new())?;
    compile_core(core)
}

fn compile_core(core: CoreProgram) -> Result<CompiledSpec, LangError> {
    let native = NativeBackend.emit(&core)?;
    let symbolic = SymbolicBackend.emit(&core)?;
    let lean = LeanBackend::emit_compiled(&core)?;
    let tooling = ToolingBackend.emit(&core)?;
    Ok(CompiledSpec {
        core,
        native,
        symbolic,
        lean,
        tooling,
    })
}

/// Summary report produced by [`emit_spec_path_to_dir`] for `kayo-cli`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct EmitReport {
    /// World-1 BLAKE3 hex content digest of the sealed Core-IR program.
    pub digest: String,
    /// Number of declared types (`struct` + `enum`).
    pub type_count: usize,
    /// Number of pure/partial helper functions.
    pub function_count: usize,
    /// Number of sealed machines.
    pub machine_count: usize,
    /// Total number of rules across all machines.
    pub rule_count: usize,
    /// Number of auxiliary spec items (`queries` + `laws` + `mappings` + `grammars`).
    pub spec_item_count: usize,
    /// Relative paths emitted by `NativeLayer`.
    pub native_files: Vec<String>,
    /// Relative paths emitted by `SymbolicLayer`.
    pub symbolic_files: Vec<String>,
    /// Relative paths emitted by `LeanLayer`.
    pub lean_files: Vec<String>,
    /// Relative paths emitted by `ToolingLayer`.
    pub tooling_files: Vec<String>,
    /// Total unresolved overlapping rule pairs.
    pub unresolved_overlap_count: usize,
    /// Human-readable descriptions of unresolved overlapping rule pairs.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unresolved_overlaps: Vec<String>,
    /// Total rule pairs statically proven disjoint.
    pub proven_disjoint_count: usize,
    /// Number of mutants requested/generated.
    pub mutant_count: usize,
}

/// Compile a `.kayo` file, `kayo.toml` manifest, or project directory across all sibling backends
/// and optionally write emitted artifacts under `out_dir/{native,symbolic,lean,tooling}`.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, static validation, or backend emission failure.
pub fn emit_spec_path_to_dir(
    input: &Path,
    out_dir: Option<&Path>,
    max_mutants: usize,
) -> Result<EmitReport, LangError> {
    let compiled = compile_project_or_path(input)?;
    finalize_emit_report(&compiled, out_dir, max_mutants)
}

/// Load a `.kayo` file, `kayo.toml` manifest, or project directory and compile all sibling backends.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, static validation, or backend failure.
pub fn compile_project_or_path(input: &Path) -> Result<CompiledSpec, LangError> {
    if (input.is_dir() && input.join("kayo.toml").is_file())
        || input.file_name().is_some_and(|n| n == "kayo.toml")
    {
        let proj = project::load_project(input)?;
        return compile_core(proj.core);
    }
    let entry = if input.is_dir() {
        input.join("main.kayo")
    } else {
        input.to_path_buf()
    };
    compile_path(&entry)
}

/// Generate the deterministic `.wit` document for a `.kayo` file, `kayo.toml`, or project directory.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, or static validation failure.
pub fn emit_wit_for_path(input: &Path) -> Result<Option<String>, LangError> {
    if (input.is_dir() && input.join("kayo.toml").is_file())
        || input.file_name().is_some_and(|n| n == "kayo.toml")
    {
        let proj = project::load_project(input)?;
        let pkg = if proj.manifest.name.is_empty() {
            None
        } else {
            Some(proj.manifest.name.as_str())
        };
        backend::check_generic_effects(&proj.core, "tooling")?;
        return Ok(backend::tooling::emit_wit_package(&proj.core, pkg));
    }
    let entry = if input.is_dir() {
        input.join("main.kayo")
    } else {
        input.to_path_buf()
    };
    let (_, core) = load_and_elaborate_with_overrides(&entry, &std::collections::BTreeMap::new())?;
    backend::check_generic_effects(&core, "tooling")?;
    let stem = entry.file_stem().and_then(|s| s.to_str());
    Ok(backend::tooling::emit_wit_package(&core, stem))
}

/// Generate generic editor extension bundles (VS Code + Neovim Tree-sitter, plus thin LSP 3.17
/// launcher glue for VS Code, Neovim 0.11+, Zed, and Helix when `[ide]` is configured in
/// `kayo.toml`, including LSP-only bundles for grammarless specs with `[ide] extensions`) for
/// `input`, writing them under `out_dir`.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, validation, missing grammars/extensions, or filesystem
/// failure.
pub fn emit_editor_bundles_for_path(
    input: &Path,
    out_dir: &Path,
    file_ext: Option<&str>,
) -> Result<Vec<String>, LangError> {
    if (input.is_dir() && input.join("kayo.toml").is_file())
        || input.file_name().is_some_and(|n| n == "kayo.toml")
    {
        let proj = project::load_project(input)?;
        let manifest_path = if input.is_dir() {
            input.join("kayo.toml")
        } else {
            input.to_path_buf()
        };
        let ide_cfg = proj.manifest.ide.as_ref().map(|ide| {
            let spec_path = std::fs::canonicalize(&manifest_path).unwrap_or(manifest_path);
            backend::tooling::IdeBundleConfig {
                spec_arg: Some(spec_path.display().to_string()),
                grammar_name: ide.grammar.clone(),
                extensions: ide.extensions.clone(),
                package_name: (!proj.manifest.name.is_empty()).then(|| proj.manifest.name.clone()),
            }
        });
        let bundle = backend::tooling::emit_editor_bundles_with_ide(
            &proj.core,
            file_ext,
            ide_cfg.as_ref(),
        )?;
        write_backend_files(out_dir, &bundle)?;
        return Ok(bundle.files.into_iter().map(|f| f.path).collect());
    }
    let core = elaborate_project_or_path(input)?;
    let bundle = backend::tooling::emit_editor_bundles(&core, file_ext)?;
    write_backend_files(out_dir, &bundle)?;
    Ok(bundle.files.into_iter().map(|f| f.path).collect())
}

/// Compile a `.kayo` source string across all sibling backends and optionally write emitted files.
///
/// # Errors
///
/// Returns [`LangError`] on parse, validation, backend, or filesystem failure.
pub fn emit_spec_source_to_dir(
    source: &str,
    out_dir: Option<&Path>,
    max_mutants: usize,
) -> Result<EmitReport, LangError> {
    let compiled = compile_spec(source)?;
    finalize_emit_report(&compiled, out_dir, max_mutants)
}

/// Compile a `.kayo` spec or `kayo.toml` project into a composable WebAssembly Component binary
/// (importing its declared `extern hook` WIT interfaces and exporting `kayo:<pkg>/runner@0.1.0`).
///
/// # Errors
///
/// Returns [`LangError`] on parse, validation, `cargo build --target wasm32-unknown-unknown`, or
/// `wit-component` encoding failure.
pub fn build_spec_component_bytes(
    core: &CoreProgram,
    package_name: Option<&str>,
    test_name: Option<&str>,
    strip_inline_mocks: bool,
) -> Result<Vec<u8>, LangError> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (core, package_name, test_name, strip_inline_mocks);
        Err(LangError::Backend {
            backend: "native-component",
            detail: "building WebAssembly components is unsupported on wasm32".to_owned(),
        })
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut tests = if let Some(tname) = test_name {
            let chosen = core
                .tests
                .iter()
                .find(|t| t.name == tname)
                .cloned()
                .ok_or_else(|| LangError::Backend {
                    backend: "native-component",
                    detail: format!("test `{tname}` not found"),
                })?;
            vec![chosen]
        } else {
            core.tests.clone()
        };
        if strip_inline_mocks {
            for t in &mut tests {
                t.hook_binds.clear();
            }
        }
        let target_core = core.with_tests(tests)?;

        let pkg_slug = component_package_slug(package_name)?;
        let crate_out = backend::native::emit_component_crate(&target_core, Some(&pkg_slug))?;

        let build_root = kayo_cas_core::fs::CacheRoot::user_default().ok_or_else(|| {
            LangError::Backend {
                backend: "native-component",
                detail: "no per-user cache directory (set KAYO_CACHE_DIR, XDG_CACHE_HOME, or HOME)"
                    .to_owned(),
            }
        })?;
        let build_dir = build_root
            .private_build_dir("comp-build")
            .map_err(|e| LangError::Io {
                context: build_root.build().display().to_string(),
                detail: e.to_string(),
            })?;
        let tmp_dir = build_dir.path();
        write_backend_files(tmp_dir, &crate_out)?;

        let status = kayo_process::run(
            &kayo_process::ProcessSpec::new("cargo")
                .current_dir(tmp_dir)
                .env("RUSTC_WRAPPER", "")
                .args([
                    "build",
                    "--offline",
                    "--target",
                    "wasm32-unknown-unknown",
                    "--release",
                    "--manifest-path",
                ])
                .arg(tmp_dir.join("Cargo.toml"))
                .timeout(std::time::Duration::from_secs(300)),
        )
        .map_err(|e| LangError::Backend {
            backend: "native-component",
            detail: format!("failed to invoke cargo for wasm32-unknown-unknown: {e}"),
        })?;

        if !status.success() {
            let stderr = status.stderr_lossy();
            return Err(LangError::Backend {
                backend: "native-component",
                detail: format!("cargo wasm32 build failed:\n{stderr}"),
            });
        }

        let crate_ident = format!("kayo_component_{}", pkg_slug.replace('-', "_"));
        let core_wasm_path = tmp_dir
            .join("target/wasm32-unknown-unknown/release")
            .join(format!("{crate_ident}.wasm"));
        let core_bytes = std::fs::read(&core_wasm_path).map_err(|e| LangError::Io {
            context: core_wasm_path.display().to_string(),
            detail: e.to_string(),
        })?;
        drop(build_dir);

        kayo_hooks::componentize_core_module(&core_bytes).map_err(|e| LangError::Backend {
            backend: "native-component",
            detail: e.to_string(),
        })
    }
}

/// WIT package slug of a component built for `package_name`.
///
/// `package_name` must be a valid [`kayo_cas_core::fs::PackageName`]; the slug is used only in
/// identifiers, never in a filesystem path.
#[cfg(not(target_arch = "wasm32"))]
fn component_package_slug(package_name: Option<&str>) -> Result<String, LangError> {
    let Some(raw) = package_name else {
        return Ok("spec".to_owned());
    };
    let name = kayo_cas_core::fs::PackageName::parse(raw).map_err(|e| LangError::Backend {
        backend: "native-component",
        detail: format!("invalid [package] name: {e}"),
    })?;
    Ok(kayo_hooks::to_wit_kebab(name.as_str()))
}

fn finalize_emit_report(
    compiled: &CompiledSpec,
    out_dir: Option<&Path>,
    max_mutants: usize,
) -> Result<EmitReport, LangError> {
    if let Some(root) = out_dir {
        write_backend_files(&root.join("native"), &compiled.native)?;
        write_backend_files(&root.join("symbolic"), &compiled.symbolic)?;
        write_backend_files(&root.join("lean"), &compiled.lean)?;
        write_backend_files(&root.join("tooling"), &compiled.tooling)?;
    }

    let core = &compiled.core;
    Ok(EmitReport {
        digest: core.semantic_digest.clone(),
        type_count: core.structs.len() + core.enums.len(),
        function_count: core.fns.len(),
        machine_count: core.machines.len(),
        rule_count: core.machines.iter().map(|m| m.rules.len()).sum(),
        spec_item_count: core.queries.len()
            + core.laws.len()
            + core.mappings.len()
            + core.grammars.len(),
        native_files: compiled
            .native
            .files
            .iter()
            .map(|f| f.path.clone())
            .collect(),
        symbolic_files: compiled
            .symbolic
            .files
            .iter()
            .map(|f| f.path.clone())
            .collect(),
        lean_files: compiled.lean.files.iter().map(|f| f.path.clone()).collect(),
        tooling_files: compiled
            .tooling
            .files
            .iter()
            .map(|f| f.path.clone())
            .collect(),
        unresolved_overlap_count: core.overlaps.unresolved.len(),
        unresolved_overlaps: core.overlaps.unresolved.clone(),
        proven_disjoint_count: core.overlaps.proven_disjoint,
        mutant_count: if max_mutants == 0 {
            0
        } else {
            hillclimb::generate_core_mutants(core, max_mutants, &std::collections::BTreeSet::new()).len()
        },
    })
}

fn write_if_changed(full: &Path, bytes: &[u8]) -> Result<bool, LangError> {
    if std::fs::read(full).is_ok_and(|existing| existing == bytes) {
        return Ok(false);
    }
    if let Some(parent) = full.parent() {
        std::fs::create_dir_all(parent).map_err(|e| LangError::Io {
            context: parent.display().to_string(),
            detail: e.to_string(),
        })?;
    }
    std::fs::write(full, bytes).map_err(|e| LangError::Io {
        context: full.display().to_string(),
        detail: e.to_string(),
    })?;
    Ok(true)
}

/// Write backend output files to `dir`, preserving mtimes for unchanged files.
#[doc(hidden)]
pub fn write_backend_files(dir: &Path, out: &BackendOutput) -> Result<usize, LangError> {
    let mut written = 0_usize;
    for f in &out.files {
        if write_if_changed(&dir.join(&f.path), f.contents.as_bytes())? {
            written += 1;
        }
    }
    Ok(written)
}

#[cfg(test)]
mod component_package_tests {
    use super::component_package_slug;

    #[test]
    fn package_name_must_be_a_single_safe_component() {
        assert_eq!(component_package_slug(None).ok().as_deref(), Some("spec"));
        assert_eq!(
            component_package_slug(Some("MyPkg_2")).ok().as_deref(),
            Some("my-pkg-2")
        );
        for bad in ["../../etc", "a/b", "..", "", "x y", "/abs", "a\0b"] {
            assert!(component_package_slug(Some(bad)).is_err(), "{bad:?}");
        }
    }
}
