#![forbid(unsafe_code)]
//! Pure `kayo-lang` frontend, sealed Core-IR, CST/formatter, IDE engine, pure SMT plan,
//! and hook-free constant-evaluation kernel.

pub mod analyze;
pub mod ast;
pub mod backend_api;
pub mod boundary;
#[doc(hidden)]
pub mod builtin;
pub mod canonical;
pub mod check;
pub mod compose;
pub mod const_eval;
pub mod core_hash;
pub mod core_ir;
#[doc(hidden)]
pub mod core_nodes;
pub mod coverage;
pub mod cst;
#[doc(hidden)]
pub mod cst_runtime;
pub mod desugar;
pub mod diagnostics;
pub mod fmt;
pub mod grammar_gen;
pub mod grammar_lr;
mod grammar_obligations;
pub mod hash;
pub mod ide;
pub mod instantiate;
mod kinds;
pub mod lockfile;
#[doc(hidden)]
pub mod lower;
pub mod manifest;
pub mod module_sources;
pub mod parser;
mod qualify;
pub mod resolve;
pub mod slice;
#[doc(hidden)]
pub mod smt_ir;
pub mod span;
#[doc(hidden)]
pub mod stage;
#[doc(hidden)]
pub mod stdlib_pure;
pub mod syntax_tree;
pub mod token;
pub mod transform;
pub mod trivia;
pub mod typecheck;
pub mod typed_ir;
pub mod u256;
pub mod usefulness;
pub mod val;
pub mod variant_cover;

use ast::{ModuleInfo, PackageId, Program, TopItem};
use check::check_and_elaborate;
use core_ir::CoreProgram;
pub use diagnostics::{
    DIAGNOSTIC_CATALOG, DiagnosticCategory, DiagnosticDoc, DiagnosticPhase, StructuredDiagnostic,
    all_diagnostics, lookup_diagnostic, lookup_diagnostic_family, render_lang_error,
    static_refusal_codes, suggest_similar_codes,
};
use parser::parse_program;
pub use span::{DiagnosticContext, DiagnosticLabel, LangError, Span};
use std::collections::BTreeSet;
use std::path::Path;

/// Parse, statically validate, and elaborate a `.kayo` source string into a sealed [`CoreProgram`].
///
/// # Errors
///
/// Returns [`LangError`] on parse or static validation failure.
pub fn elaborate_spec(source: &str) -> Result<CoreProgram, LangError> {
    let program = parse_program(source).map_err(|e| e.with_source_text(source))?;
    check_and_elaborate(&program).map_err(|e| e.with_source_text(source))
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
    load_and_elaborate_with_options(entry, overrides, true)
}

fn load_and_elaborate_with_options(
    entry: &Path,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
    build_smt_plan: bool,
) -> Result<(Program, CoreProgram), LangError> {
    let (program, loaded_sources) = load_program_and_sources(entry, overrides)?;
    let core = check::check_and_elaborate_with_options(&program, build_smt_plan)
        .map_err(|err| attach_matching_source(err, &loaded_sources))
        .map_err(|err| {
            err.map_message(|text| {
                program
                    .decl_modules
                    .respell(text, |source, canonical| {
                        diagnostic_name(&program, source, canonical)
                    })
                    .into_owned()
            })
        })?;
    Ok((program, core))
}

/// `module::name` display form of an owner-qualified declaration.
fn diagnostic_name(program: &Program, source: &str, canonical: &str) -> String {
    program
        .modules
        .iter()
        .find(|m| m.exports.iter().any(|(_, n)| n == canonical) || {
            program
                .items
                .get(m.items.clone())
                .into_iter()
                .flatten()
                .filter_map(resolve::decl_key)
                .any(|(_, n)| n == canonical)
        })
        .map_or_else(|| source.to_owned(), |m| format!("{}::{source}", m.id))
}

/// Source text of one loaded module.
struct LoadedSource {
    module: String,
    file: std::path::PathBuf,
    path: String,
    text: String,
}

fn attach_matching_source(err: LangError, loaded_sources: &[LoadedSource]) -> LangError {
    if loaded_sources.is_empty() {
        return err;
    }
    if loaded_sources.len() == 1 {
        let only = &loaded_sources[0];
        return err.with_source(only.path.clone(), only.text.clone());
    }
    if let Some(span) = err.span() {
        let mut matches = loaded_sources
            .iter()
            .filter(|s| diagnostics::span_matches_source(&s.text, span));
        if let Some(found) = matches.next()
            && matches.next().is_none()
        {
            return err.with_source(found.path.clone(), found.text.clone());
        }
    }
    err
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

/// Parses the root module's direct imports in parallel, keyed by canonical path.
fn preparse_imports(
    root: &Program,
    base_dir: &Path,
    root_canon: &Path,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
) -> std::collections::HashMap<std::path::PathBuf, (String, Result<Program, LangError>)> {
    let mut preparsed: std::collections::HashMap<
        std::path::PathBuf,
        (String, Result<Program, LangError>),
    > = std::collections::HashMap::new();
    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut to_preparse: Vec<(std::path::PathBuf, std::path::PathBuf)> = Vec::new();
        let mut seen_pre = BTreeSet::new();
        for item in &root.items {
            if let TopItem::Import { package: None, module, .. } = item {
                let mod_path = base_dir.join(format!("{module}.kayo"));
                let canon = std::fs::canonicalize(&mod_path).unwrap_or_else(|_| mod_path.clone());
                if canon != *root_canon
                    && seen_pre.insert(canon.clone())
                    && (mod_path.is_file()
                        || overrides.contains_key(&mod_path)
                        || overrides.contains_key(&canon))
                {
                    to_preparse.push((canon, mod_path));
                }
            }
        }
        if to_preparse.len() >= 2 {
            let parsed_chunks = kayo_par::map_chunks(&to_preparse, 2, 4, |chunk| {
                chunk
                    .iter()
                    .filter_map(|(canon, mod_path)| {
                        let src = read_kayo_with_overrides(mod_path, overrides).ok()?;
                        let res = parse_program(&src);
                        Some((canon.clone(), src, res))
                    })
                    .collect::<Vec<_>>()
            });
            for (canon, src, res) in parsed_chunks.into_iter().flatten() {
                preparsed.insert(canon, (src, res));
            }
        }
    }
    preparsed
}

fn load_program_and_sources(
    entry: &Path,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
) -> Result<(Program, Vec<LoadedSource>), LangError> {
    let mut visited = BTreeSet::new();
    let mut visiting = BTreeSet::new();
    let mut merged_items = Vec::new();
    let mut modules = Vec::new();
    let mut loaded_sources: Vec<LoadedSource> = Vec::new();
    let base_dir = entry.parent().unwrap_or_else(|| Path::new("."));
    let src = read_kayo_with_overrides(entry, overrides)?;
    let entry_display = entry.display().to_string();
    let root = parse_program(&src).map_err(|e| e.with_source(entry_display.clone(), src.clone()))?;
    let root_id = entry.file_stem().and_then(|s| s.to_str()).unwrap_or("main").to_owned();
    loaded_sources.push(LoadedSource {
        module: root_id.clone(),
        file: entry.to_path_buf(),
        path: entry_display.clone(),
        text: src.clone(),
    });
    let root_canon = std::fs::canonicalize(entry).unwrap_or_else(|_| entry.to_path_buf());
    visiting.insert(root_canon.clone());
    let mut preparsed = preparse_imports(&root, base_dir, &root_canon, overrides);
    let mut packages = PackageLoader::new(entry);
    let root_imports = collect_imports(
        &root,
        &root_id,
        &entry_display,
        &src,
        base_dir,
        &mut visiting,
        &mut visited,
        &mut merged_items,
        &mut modules,
        &mut loaded_sources,
        overrides,
        &mut preparsed,
        &mut packages,
    )?;
    visiting.remove(&root_canon);
    visited.insert(root_canon);
    let root_rel = entry
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("main.kayo")
        .to_owned();
    let items = resolve::merge(root.items, &mut merged_items);
    modules.push(ModuleInfo {
        id: root_id,
        rel_path: root_rel,
        imports: root_imports,
        items,
        exports: root.pub_decls,
    });
    let mut tests = root.tests;
    let mut decl_modules = qualify::qualify(&mut merged_items, &mut tests, &mut modules)
        .map_err(|e| match loaded_sources.iter().find(|s| s.module == e.module) {
            Some(s) => e.error.with_source(s.path.clone(), s.text.clone()),
            None => e.error,
        })?;
    for (loader_id, id) in packages.identities(&modules) {
        decl_modules.set_package(loader_id, id);
    }
    let pub_decls = modules
        .iter()
        .flat_map(|m| m.exports.iter().cloned())
        .collect();
    Ok((
        Program {
            items: merged_items,
            tests,
            modules,
            decl_modules,
            pub_decls,
        },
        loaded_sources,
    ))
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
    current_id: &str,
    current_path: &str,
    current_src: &str,
    base_dir: &Path,
    visiting: &mut BTreeSet<std::path::PathBuf>,
    visited: &mut BTreeSet<std::path::PathBuf>,
    out_items: &mut Vec<TopItem>,
    out_modules: &mut Vec<ModuleInfo>,
    loaded_sources: &mut Vec<LoadedSource>,
    overrides: &std::collections::BTreeMap<std::path::PathBuf, String>,
    preparsed: &mut std::collections::HashMap<
        std::path::PathBuf,
        (String, Result<Program, LangError>),
    >,
    packages: &mut PackageLoader,
) -> Result<Vec<String>, LangError> {
    let mut direct_imports = Vec::new();
    for item in &program.items {
        // `use law_group [pkg::]mod::G@"v";` loads `mod` like an import but binds no names.
        let (package, module, names, span) = match item {
            TopItem::Import {
                package,
                module,
                names,
                span,
            } => (package, module, Some(names), span),
            TopItem::UseLawGroup(u) => (&u.package, &u.module, None, &u.span),
            _ => continue,
        };
        {
            let target_id = resolve::qualified_module_id(current_id, package.as_deref(), module);
            if !direct_imports.contains(&target_id) {
                direct_imports.push(target_id.clone());
            }
            let mod_path = match package {
                Some(pkg) => packages
                    .module_dir(current_id, pkg, *span)
                    .map_err(|e| e.with_source(current_path, current_src))?
                    .join(format!("{module}.kayo")),
                None => base_dir.join(format!("{module}.kayo")),
            };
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
                let mod_display = mod_path.display().to_string();
                let (src, sub) = if let Some((src, parsed)) = preparsed.remove(&canon) {
                    let sub = parsed.map_err(|e| e.with_source(mod_display.clone(), src.clone()))?;
                    (src, sub)
                } else {
                    let src = read_kayo_with_overrides(&mod_path, overrides)?;
                    let sub = parse_program(&src)
                        .map_err(|e| e.with_source(mod_display.clone(), src.clone()))?;
                    (src, sub)
                };
                loaded_sources.push(LoadedSource {
                    module: target_id.clone(),
                    file: mod_path.clone(),
                    path: mod_display.clone(),
                    text: src.clone(),
                });
                let sub_dir = mod_path.parent().unwrap_or(base_dir);
                let sub_imports = collect_imports(
                    &sub,
                    &target_id,
                    &mod_display,
                    &src,
                    sub_dir,
                    visiting,
                    visited,
                    out_items,
                    out_modules,
                    loaded_sources,
                    overrides,
                    preparsed,
                    packages,
                )?;
                visiting.remove(&canon);
                visited.insert(canon);
                let items = resolve::merge(sub.items, out_items);
                out_modules.push(ModuleInfo {
                    rel_path: format!("{}.kayo", target_id.replace("::", "/")),
                    id: target_id.clone(),
                    imports: sub_imports,
                    items,
                    exports: sub.pub_decls,
                });
            }
            if let Some(names) = names
                && let Some(target) = out_modules.iter().find(|m| m.id == target_id)
            {
                resolve::check_import(target, names, *span)
                    .map_err(|e| e.with_source(current_path, current_src))?;
            }
        }
    }
    Ok(direct_imports)
}

/// Lazily resolved package graph for `import pkg::mod::{..}` items, located from the entry file's
/// nearest enclosing `kayo.toml`.
struct PackageLoader {
    entry: std::path::PathBuf,
    workspace: Option<manifest::KayoWorkspace>,
}

impl PackageLoader {
    fn new(entry: &Path) -> Self {
        Self {
            entry: entry.to_path_buf(),
            workspace: None,
        }
    }

    fn workspace(&mut self, span: Span) -> Result<&manifest::KayoWorkspace, LangError> {
        if self.workspace.is_none() {
            let entry = std::fs::canonicalize(&self.entry).unwrap_or_else(|_| self.entry.clone());
            let manifest_dir = entry
                .ancestors()
                .skip(1)
                .find(|dir| dir.join("kayo.toml").is_file())
                .ok_or_else(|| LangError::Io {
                    context: self.entry.display().to_string(),
                    detail: "package imports require an enclosing kayo.toml with [dependencies]"
                        .to_owned(),
                })?;
            let root = manifest::KayoManifest::load(manifest_dir)?;
            let ws =
                manifest::KayoWorkspace::load(root).map_err(|e| e.into_lang_error(span))?;
            self.workspace = Some(ws);
        }
        self.workspace.as_ref().ok_or_else(|| LangError::Io {
            context: self.entry.display().to_string(),
            detail: "package workspace unavailable".to_owned(),
        })
    }

    /// Published identity of the compiled package (`""`) and of every dependency owning a loaded
    /// module. An entry file outside any package's module directory has no identity.
    fn identities(&self, modules: &[ModuleInfo]) -> Vec<(String, PackageId)> {
        let id = |m: &manifest::KayoManifest| PackageId {
            name: m.name.clone(),
            version: m.version.clone(),
        };
        let entry = std::fs::canonicalize(&self.entry).unwrap_or_else(|_| self.entry.clone());
        let root = entry
            .ancestors()
            .skip(1)
            .find(|dir| dir.join("kayo.toml").is_file())
            .and_then(|dir| manifest::KayoManifest::load(dir).ok())
            .filter(|m| {
                !m.name.is_empty()
                    && std::fs::canonicalize(m.module_dir()).ok().as_deref() == entry.parent()
            });
        let mut out: Vec<(String, PackageId)> = root
            .iter()
            .map(|m| (core_hash::QualKey::ROOT_PKG.to_owned(), id(m)))
            .collect();
        if let Some(ws) = &self.workspace {
            let used: BTreeSet<&str> = modules
                .iter()
                .map(|m| core_hash::QualKey::split_module_id(&m.id).0)
                .collect();
            out.extend(
                ws.packages
                    .iter()
                    .filter(|(name, _)| used.contains(name.as_str()))
                    .map(|(name, pkg)| (name.clone(), id(&pkg.manifest))),
            );
        }
        out
    }

    /// Module directory of dependency `pkg` as imported from loader module `importer`.
    fn module_dir(
        &mut self,
        importer: &str,
        pkg: &str,
        span: Span,
    ) -> Result<std::path::PathBuf, LangError> {
        let ws = self.workspace(span)?;
        let (importer_pkg, _) = core_hash::QualKey::split_module_id(importer);
        let importer_pkg = if importer_pkg.is_empty() {
            ws.root.as_str()
        } else {
            importer_pkg
        };
        ws.dependency_of(importer_pkg, pkg)
            .map(|dep| dep.manifest.module_dir())
            .ok_or_else(|| LangError::Io {
                context: format!("kayo.toml [dependencies] of `{importer_pkg}`"),
                detail: format!("package `{pkg}` is not a declared dependency"),
            })
    }
}

/// Elaborate a `.kayo` file, `kayo.toml`, or project directory into a sealed [`CoreProgram`]
/// without running any backend emitters.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, or static validation failure.
pub fn elaborate_project_or_path(input: &Path) -> Result<CoreProgram, LangError> {
    let entry = if (input.is_dir() && input.join("kayo.toml").is_file())
        || input.file_name().is_some_and(|n| n == "kayo.toml")
    {
        manifest::KayoManifest::load(input)?.entry_path()
    } else if input.is_dir() {
        input.join("main.kayo")
    } else {
        input.to_path_buf()
    };
    let (_, core) = load_and_elaborate_with_overrides(&entry, &std::collections::BTreeMap::new())?;
    Ok(core)
}

/// Elaborate a `.kayo` file, `kayo.toml`, or project directory for `dsl check`, skipping unused
/// Z3 law/bounds SMT-plan lowering while preserving all static checks, overlaps, constants, and
/// World-1 digests.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, parse, or static validation failure.
pub fn elaborate_project_or_path_for_check(input: &Path) -> Result<CoreProgram, LangError> {
    let entry = if (input.is_dir() && input.join("kayo.toml").is_file())
        || input.file_name().is_some_and(|n| n == "kayo.toml")
    {
        manifest::KayoManifest::load(input)?.entry_path()
    } else if input.is_dir() {
        input.join("main.kayo")
    } else {
        input.to_path_buf()
    };
    let (_, core) =
        load_and_elaborate_with_options(&entry, &std::collections::BTreeMap::new(), false)?;
    Ok(core)
}
