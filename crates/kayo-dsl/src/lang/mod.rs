#![forbid(unsafe_code)]
//! Standalone `kayo-lang` compiler: parser, static checker, sealed Core-IR, reference evaluator,
//! and sibling `SymbolicLayer` / `NativeLayer` / `LeanLayer` / `ToolingLayer` backends.

pub mod analyze;
pub mod ast;
pub mod audit;
pub mod backend;
pub mod check;
pub mod compare;
pub mod compose;
pub mod core_eval;
pub mod core_ir;
pub mod cst;
pub mod diagnostics;
pub mod flow;
pub mod grammar_lr;
pub mod hillclimb;
pub mod parser;
pub mod project;
pub mod prove;
pub mod span;
pub mod token;
pub mod u256;
pub mod usefulness;

use ast::{DeclKey, DeclModules, DeclNamespace as Ns, ModuleInfo, Program, TopItem};
use backend::lean::LeanBackend;
use backend::native::NativeBackend;
use backend::symbolic::SymbolicBackend;
use backend::tooling::ToolingBackend;
use backend::{Backend, BackendOutput};
use check::check_and_elaborate;
use core_eval::{EvalOutcome, eval_program};
use core_ir::CoreProgram;
use parser::parse_program;
pub use diagnostics::{
    DIAGNOSTIC_CATALOG, DiagnosticCategory, DiagnosticDoc, DiagnosticPhase, StructuredDiagnostic,
    all_diagnostics, lookup_diagnostic, render_lang_error, static_refusal_codes,
    suggest_similar_codes,
};
pub use span::{DiagnosticContext, DiagnosticLabel, LangError, Span};
use std::collections::BTreeSet;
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

/// Parse, statically validate, and elaborate a `.kayo` source string into a sealed [`CoreProgram`].
///
/// # Errors
///
/// Returns [`LangError`] on parse or static validation failure.
pub fn elaborate_spec(source: &str) -> Result<CoreProgram, LangError> {
    let program = parse_program(source).map_err(|e| e.with_source_text(source))?;
    check_and_elaborate(&program).map_err(|e| e.with_source_text(source))
}

/// Parse, validate, elaborate, and evaluate a `.kayo` source string using [`core_eval`].
///
/// # Errors
///
/// Returns [`LangError`] on parse or static refusal.
pub fn eval_spec(source: &str) -> Result<EvalOutcome, LangError> {
    let core = elaborate_spec(source)?;
    Ok(eval_program(&core))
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

/// Load a `.kayo` entry file with imports and elaborate it into a [`CoreProgram`], attaching
/// exact source paths and snippets to any parse or static refusal [`LangError`].
///
/// # Errors
///
/// Returns [`LangError`] on filesystem, parse, or static validation failure.
pub fn load_and_elaborate_with_overrides(
    entry: &Path,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
) -> Result<(Program, CoreProgram), LangError> {
    let (program, loaded_sources) = load_program_and_sources(entry, overrides)?;
    let core = check_and_elaborate(&program)
        .map_err(|err| attach_matching_source(err, &loaded_sources))?;
    Ok((program, core))
}

fn attach_matching_source(err: LangError, loaded_sources: &[(String, String)]) -> LangError {
    if loaded_sources.is_empty() {
        return err;
    }
    if loaded_sources.len() == 1 {
        let (path, text) = &loaded_sources[0];
        return err.with_source(path.clone(), text.clone());
    }
    if let Some(span) = err.span() {
        let mut matches = loaded_sources
            .iter()
            .filter(|(_, text)| diagnostics::span_matches_source(text, span));
        if let Some((path, text)) = matches.next()
            && matches.next().is_none()
        {
            return err.with_source(path.clone(), text.clone());
        }
    }
    err
}

fn compile_core(core: CoreProgram) -> Result<CompiledSpec, LangError> {
    let native = NativeBackend.emit(&core)?;
    let symbolic = SymbolicBackend.emit(&core)?;
    let lean = LeanBackend.emit(&core)?;
    let tooling = ToolingBackend.emit(&core)?;
    Ok(CompiledSpec {
        core,
        native,
        symbolic,
        lean,
        tooling,
    })
}

/// Load a `.kayo` file and recursively merge any `import mod::{...};` sibling `.kayo` files
/// (ignoring `test` blocks in imported modules per World-2 isolation!).
///
/// # Errors
///
/// Returns [`LangError`] on filesystem or parse failure.
pub fn load_program_with_imports(entry: &Path) -> Result<Program, LangError> {
    load_program_with_overrides(entry, &std::collections::BTreeMap::new())
}

/// Same as [`load_program_with_imports`], substituting in-memory source text for any path whose
/// canonical path or filename matches an entry in `overrides` (used by `MUTATIONS.toml` patching).
///
/// # Errors
///
/// Returns [`LangError`] on filesystem or parse failure.
pub fn load_program_with_overrides(
    entry: &Path,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
) -> Result<Program, LangError> {
    let (program, _) = load_program_and_sources(entry, overrides)?;
    Ok(program)
}

fn load_program_and_sources(
    entry: &Path,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
) -> Result<(Program, Vec<(String, String)>), LangError> {
    let mut visited = BTreeSet::new();
    let mut visiting = BTreeSet::new();
    let mut merged_items = Vec::new();
    let mut modules = Vec::new();
    let mut decl_modules = DeclModules::default();
    let mut pub_decls = BTreeSet::new();
    let mut mod_pub_decls: std::collections::BTreeMap<String, BTreeSet<String>> =
        std::collections::BTreeMap::new();
    let mut loaded_sources: Vec<(String, String)> = Vec::new();
    let base_dir = entry.parent().unwrap_or_else(|| Path::new("."));
    let src = read_kayo_with_overrides(entry, overrides)?;
    let entry_display = entry.display().to_string();
    let root = parse_program(&src).map_err(|e| e.with_source(entry_display.clone(), src.clone()))?;
    loaded_sources.push((entry_display.clone(), src.clone()));
    let root_canon = std::fs::canonicalize(entry).unwrap_or_else(|_| entry.to_path_buf());
    visiting.insert(root_canon.clone());
    let root_imports = collect_imports(
        &root,
        &entry_display,
        &src,
        base_dir,
        &mut visiting,
        &mut visited,
        &mut merged_items,
        &mut modules,
        &mut decl_modules,
        &mut pub_decls,
        &mut mod_pub_decls,
        &mut loaded_sources,
        overrides,
    )?;
    visiting.remove(&root_canon);
    visited.insert(root_canon);
    let root_id = entry
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("main")
        .to_owned();
    let root_rel = entry
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("main.kayo")
        .to_owned();
    pub_decls.extend(root.pub_decls);
    for item in root.items {
        if !matches!(item, TopItem::Import { .. }) {
            if let Some(name) = decl_key(&item) {
                decl_modules.insert(name, root_id.clone());
            }
            merged_items.push(item);
        }
    }
    modules.push(ModuleInfo {
        id: root_id,
        rel_path: root_rel,
        imports: root_imports,
    });
    Ok((
        Program {
            items: merged_items,
            tests: root.tests,
            modules,
            decl_modules,
            pub_decls,
        },
        loaded_sources,
    ))
}

fn private_items(program: &Program) -> std::collections::BTreeMap<DeclKey, &str> {
    let explicit: BTreeSet<_> = program
        .pub_decls
        .iter()
        .filter_map(|(ns, name)| program.decl_modules.get(*ns, name))
        .collect();
    let mut private = std::collections::BTreeMap::new();
    for key in program.items.iter().filter_map(decl_key) {
        let (ns, name) = &key;
        let Some(owner) = program.decl_modules.get(*ns, name) else {
            continue;
        };
        if !explicit.contains(owner) || program.pub_decls.contains(&key) {
            continue;
        }
        let suffixes: &[&str] = match ns {
            Ns::Grammar => &[
                "_parse",
                "_parse_str",
                "_parse_bytes",
                "_parse_cst",
                "_unparse",
                "_unparse_bytes",
                "_unparse_cst",
                "_lex",
                "_highlight",
            ],
            Ns::Mapping => &["_encode", "_decode"],
            _ => &[],
        };
        for suffix in suffixes {
            private.insert((Ns::Fn, format!("{name}{suffix}")), owner.as_str());
        }
        private.insert(key, owner.as_str());
    }
    private
}

fn decl_key(item: &TopItem) -> Option<DeclKey> {
    let (ns, name) = match item {
        TopItem::Import { .. } => return None,
        TopItem::Const { name, .. } => (Ns::Const, name),
        TopItem::TapesGroup { name, .. } => (Ns::Tapes, name),
        TopItem::TokensGroup { name, .. } => (Ns::Tokens, name),
        TopItem::Struct(s) => (Ns::Type, &s.name),
        TopItem::Enum(e) => (Ns::Type, &e.name),
        TopItem::Fn(f) => (Ns::Fn, &f.name),
        TopItem::Effect(h) => (Ns::Hook, &h.name),
        TopItem::Law(l) => (Ns::Law, &l.name),
        TopItem::Mapping(m) => (Ns::Mapping, &m.name),
        TopItem::Grammar(g) => (Ns::Grammar, &g.name),
        TopItem::Machine(m) => (Ns::Machine, &m.name),
        TopItem::Query(q) => (Ns::Query, &q.name),
    };
    Some((ns, name.clone()))
}

fn read_kayo_with_overrides(
    path: &Path,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
) -> Result<String, LangError> {
    if let Some(s) = overrides.get(path) {
        return Ok(s.clone());
    }
    if let Ok(canon) = std::fs::canonicalize(path)
        && let Some(s) = overrides.get(&canon)
    {
        return Ok(s.clone());
    }
    if let Some(fname) = path.file_name()
        && let Some(s) = overrides.get(Path::new(fname))
    {
        return Ok(s.clone());
    }
    std::fs::read_to_string(path).map_err(|e| LangError::Io {
        context: path.display().to_string(),
        detail: e.to_string(),
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive module loader tracks DAG traversal and provenance tables"
)]
fn collect_imports(
    program: &Program,
    current_path: &str,
    current_src: &str,
    base_dir: &Path,
    visiting: &mut BTreeSet<std::path::PathBuf>,
    visited: &mut BTreeSet<std::path::PathBuf>,
    out_items: &mut Vec<TopItem>,
    out_modules: &mut Vec<ModuleInfo>,
    decl_modules: &mut DeclModules,
    pub_decls: &mut BTreeSet<DeclKey>,
    mod_pub_decls: &mut std::collections::BTreeMap<String, BTreeSet<String>>,
    loaded_sources: &mut Vec<(String, String)>,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
) -> Result<Vec<String>, LangError> {
    let mut direct_imports = Vec::new();
    for item in &program.items {
        if let TopItem::Import { module, names, span } = item {
            if !direct_imports.contains(module) {
                direct_imports.push(module.clone());
            }
            let mod_path = base_dir.join(format!("{module}.kayo"));
            let canon = std::fs::canonicalize(&mod_path).unwrap_or_else(|_| mod_path.clone());
            if visiting.contains(&canon) {
                return Err(LangError::refusal(
                    "import-cycle",
                    *span,
                    format!("circular module import involving `{module}`"),
                )
                .with_source(current_path, current_src));
            }
            if !visited.contains(&canon) {
                visiting.insert(canon.clone());
                let src = read_kayo_with_overrides(&mod_path, overrides)?;
                let mod_display = mod_path.display().to_string();
                let sub = parse_program(&src)
                    .map_err(|e| e.with_source(mod_display.clone(), src.clone()))?;
                loaded_sources.push((mod_display.clone(), src.clone()));
                let sub_dir = mod_path.parent().unwrap_or(base_dir);
                let sub_imports = collect_imports(
                    &sub,
                    &mod_display,
                    &src,
                    sub_dir,
                    visiting,
                    visited,
                    out_items,
                    out_modules,
                    decl_modules,
                    pub_decls,
                    mod_pub_decls,
                    loaded_sources,
                    overrides,
                )?;
                visiting.remove(&canon);
                visited.insert(canon);
                pub_decls.extend(sub.pub_decls.iter().cloned());
                mod_pub_decls.insert(
                    module.clone(),
                    sub.pub_decls.into_iter().map(|(_, n)| n).collect(),
                );
                // World-2 isolation: `sub.tests` are intentionally ignored on import, while all
                // World-1 items (including module-private helpers and diamond-shared decls) are
                // merged once per canonical file.
                for sub_item in sub.items {
                    if !matches!(sub_item, TopItem::Import { .. }) {
                        if let Some(name) = decl_key(&sub_item) {
                            decl_modules.insert(name, module.clone());
                        }
                        out_items.push(sub_item);
                    }
                }
                out_modules.push(ModuleInfo {
                    id: module.clone(),
                    rel_path: format!("{module}.kayo"),
                    imports: sub_imports,
                });
            }
            // Enforce `pub` visibility when the target module explicitly uses `pub`.
            if let Some(target_pubs) = mod_pub_decls.get(module)
                && !target_pubs.is_empty()
            {
                for req in names {
                    if !target_pubs.contains(req) {
                        return Err(LangError::refusal(
                            "private-import",
                            *span,
                            format!("item `{req}` is private in module `{module}`"),
                        )
                        .with_source(current_path, current_src));
                    }
                }
            }
        }
    }
    Ok(direct_imports)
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
        return Ok(backend::tooling::emit_wit_package(&proj.core, pkg));
    }
    let entry = if input.is_dir() {
        input.join("main.kayo")
    } else {
        input.to_path_buf()
    };
    let (_, core) = load_and_elaborate_with_overrides(&entry, &std::collections::BTreeMap::new())?;
    let stem = entry.file_stem().and_then(|s| s.to_str());
    Ok(backend::tooling::emit_wit_package(&core, stem))
}

/// Elaborate a `.kayo` file, `kayo.toml`, or project directory into a sealed [`CoreProgram`]
/// without running all four backend emitters.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, or static validation failure.
pub fn elaborate_project_or_path(input: &Path) -> Result<CoreProgram, LangError> {
    if (input.is_dir() && input.join("kayo.toml").is_file())
        || input.file_name().is_some_and(|n| n == "kayo.toml")
    {
        return Ok(project::load_project(input)?.core);
    }
    let entry = if input.is_dir() {
        input.join("main.kayo")
    } else {
        input.to_path_buf()
    };
    let (_, core) = load_and_elaborate_with_overrides(&entry, &std::collections::BTreeMap::new())?;
    Ok(core)
}

/// Generate generic VS Code + Neovim Tree-sitter editor extension bundles for every `grammar`
/// declared in `input`, writing them under `out_dir`.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, validation, missing grammars, or filesystem failure.
pub fn emit_editor_bundles_for_path(
    input: &Path,
    out_dir: &Path,
    file_ext: Option<&str>,
) -> Result<Vec<String>, LangError> {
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
    let mut target_core = core.clone();
    if let Some(tname) = test_name {
        let chosen = core
            .tests
            .iter()
            .find(|t| t.name == tname)
            .cloned()
            .ok_or_else(|| LangError::Backend {
                backend: "native-component",
                detail: format!("test `{tname}` not found"),
            })?;
        target_core.tests = vec![chosen];
    }
    if strip_inline_mocks {
        for t in &mut target_core.tests {
            t.hook_binds.clear();
        }
    }

    let pkg_slug = package_name
        .map(kayo_hooks::to_wit_kebab)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "spec".to_owned());
    let crate_out = backend::native::emit_component_crate(&target_core, Some(&pkg_slug));

    let tmp_dir = std::env::temp_dir().join(format!(
        "kayo-comp-build-{}-{}",
        std::process::id(),
        pkg_slug
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    write_backend_files(&tmp_dir, &crate_out)?;

    let status = std::process::Command::new("cargo")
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
        .output()
        .map_err(|e| LangError::Backend {
            backend: "native-component",
            detail: format!("failed to invoke cargo for wasm32-unknown-unknown: {e}"),
        })?;

    if !status.status.success() {
        let stderr = String::from_utf8_lossy(&status.stderr);
        let _ = std::fs::remove_dir_all(&tmp_dir);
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
    let _ = std::fs::remove_dir_all(&tmp_dir);

    kayo_hooks::componentize_core_module(&core_bytes).map_err(|e| LangError::Backend {
        backend: "native-component",
        detail: e.to_string(),
    })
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
        native_files: compiled.native.files.iter().map(|f| f.path.clone()).collect(),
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
            hillclimb::generate_core_mutants(core, max_mutants).len()
        },
    })
}

fn write_backend_files(dir: &Path, out: &BackendOutput) -> Result<(), LangError> {
    for f in &out.files {
        let full = dir.join(&f.path);
        if let Some(parent) = full.parent() {
            std::fs::create_dir_all(parent).map_err(|e| LangError::Io {
                context: parent.display().to_string(),
                detail: e.to_string(),
            })?;
        }
        std::fs::write(&full, &f.contents).map_err(|e| LangError::Io {
            context: full.display().to_string(),
            detail: e.to_string(),
        })?;
    }
    Ok(())
}
