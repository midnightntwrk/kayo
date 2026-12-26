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
mod const_index;
pub mod core_hash;
pub mod core_ir;
#[doc(hidden)]
pub mod core_nodes;
pub mod corpus;
pub mod coverage;
pub mod cst;
#[doc(hidden)]
pub mod cst_runtime;
pub mod desugar;
pub mod diagnostics;
pub mod grammar_gen;
pub mod grammar_lr;
#[doc(hidden)]
pub mod grammar_obligations;
pub mod hash;
pub mod instantiate;
pub mod lockfile;
#[doc(hidden)]
pub mod lower;
pub mod manifest;
pub mod module_sources;
pub mod parser;
mod qualify;
pub mod resolve;
pub mod slice;
pub mod span;
#[doc(hidden)]
pub mod stage;
#[doc(hidden)]
pub mod stdlib_pure;
pub mod syntax_tree;
pub mod token;
pub mod tool_contract;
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

/// Static refusal code emitted when a manifest, entry, dependency, or import resolves outside a
/// configured `--workspace-root`.
pub const WORKSPACE_ROOT_ESCAPE_CODE: &str = "workspace-root-escape";

/// Static refusal code emitted when a module loaded in [`LoadMode::World1`] imports a package
/// declared only in `[dev-dependencies]`.
pub const DEV_DEP_IN_WORLD1_CODE: &str = "dev-dep-in-world1";

/// Isolation mode controlling whether `[dev-dependencies]` are visible to the root package.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LoadMode {
    /// Strict World-1 specification mode: loads only `[dependencies]` and refuses imports of
    /// `[dev-dependencies]`.
    #[default]
    World1,
    /// Tool mode (e.g. `[tools]` entries): loads both `[dependencies]` and `[dev-dependencies]`
    /// for the root package while keeping transitive dependencies strictly on `[dependencies]`.
    Tool,
}

/// Load a `.kayo` entry file with imports and elaborate it into a [`CoreProgram`] in
/// [`LoadMode::World1`].
///
/// # Errors
///
/// Returns [`LangError`] on filesystem, parse, or static validation failure.
pub fn load_and_elaborate(entry: &Path) -> Result<(Program, CoreProgram), LangError> {
    load_and_elaborate_with_overrides(entry, &std::collections::BTreeMap::new())
}

/// Load a `.kayo` entry file with imports and elaborate it into a [`CoreProgram`], attaching
/// exact source paths and snippets to any parse or static refusal [`LangError`].
///
/// # Errors
///
/// Returns [`LangError`] on filesystem, parse, or static validation failure.
pub fn load_and_elaborate_with_overrides(
    entry: &Path,
    overrides: &Overrides,
) -> Result<(Program, CoreProgram), LangError> {
    load_and_elaborate_with_options(entry, overrides, true, None, LoadMode::World1)
}

/// Same as [`load_and_elaborate_with_overrides`], selecting [`LoadMode::World1`] or
/// [`LoadMode::Tool`].
///
/// # Errors
///
/// Returns [`LangError`] on filesystem, parse, or static validation failure.
pub fn load_and_elaborate_with_mode(
    entry: &Path,
    overrides: &Overrides,
    mode: LoadMode,
) -> Result<(Program, CoreProgram), LangError> {
    load_and_elaborate_with_options(entry, overrides, true, None, mode)
}

/// Same as [`load_and_elaborate_with_overrides`], rejecting any entry, enclosing manifest,
/// dependency, or imported module whose canonical path escapes `confined_root` before reading.
///
/// # Errors
///
/// Returns [`LangError`] on confinement escape, filesystem, parse, or static validation failure.
pub fn load_and_elaborate_with_overrides_confined(
    entry: &Path,
    overrides: &Overrides,
    confined_root: Option<&Path>,
) -> Result<(Program, CoreProgram), LangError> {
    load_and_elaborate_with_options(entry, overrides, true, confined_root, LoadMode::World1)
}

/// Same as [`load_and_elaborate_with_overrides_confined`], selecting [`LoadMode::World1`] or
/// [`LoadMode::Tool`].
///
/// # Errors
///
/// Returns [`LangError`] on confinement escape, filesystem, parse, or static validation failure.
pub fn load_and_elaborate_with_mode_confined(
    entry: &Path,
    overrides: &Overrides,
    confined_root: Option<&Path>,
    mode: LoadMode,
) -> Result<(Program, CoreProgram), LangError> {
    load_and_elaborate_with_options(entry, overrides, true, confined_root, mode)
}

fn load_and_elaborate_with_options(
    entry: &Path,
    overrides: &Overrides,
    build_smt_plan: bool,
    confined_root: Option<&Path>,
    mode: LoadMode,
) -> Result<(Program, CoreProgram), LangError> {
    let (program, _, core) = load_and_elaborate_with_sources_options(
        entry,
        overrides,
        build_smt_plan,
        confined_root,
        mode,
    )?;
    Ok((program, core))
}

#[doc(hidden)] pub fn load_and_elaborate_with_sources_confined_and_mode(
    entry: &Path,
    overrides: &Overrides,
    confined_root: Option<&Path>,
    mode: LoadMode,
) -> Result<(Program, Vec<LoadedSource>, CoreProgram), LangError> {
    load_and_elaborate_with_sources_options(entry, overrides, true, confined_root, mode)
}

fn load_and_elaborate_with_sources_options(
    entry: &Path,
    overrides: &Overrides,
    build_smt_plan: bool,
    confined_root: Option<&Path>,
    mode: LoadMode,
) -> Result<(Program, Vec<LoadedSource>, CoreProgram), LangError> {
    let (program, loaded_sources) =
        load_program_and_sources_confined_with_mode(entry, overrides, confined_root, mode)?;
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
    Ok((program, loaded_sources, core))
}

/// `module::name` display form of an owner-qualified declaration.
fn diagnostic_name(program: &Program, source: &str, canonical: &str) -> String {
    program
        .modules
        .iter()
        .find(|m| {
            m.exports
                .iter()
                .any(|k| k.1 == canonical && !m.reexports.contains_key(k))
        } || {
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
#[doc(hidden)]
pub struct LoadedSource {
    pub module: String,
    pub file: std::path::PathBuf,
    path: String,
    text: String,
    package_aliases: std::collections::BTreeMap<String, String>,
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

/// Same as [`load_program_with_imports`], substituting in-memory source text for any module whose
/// full or canonical path matches an entry in `overrides`, or whose bare filename does for a root
/// package module and whose `pkg/module.kayo` path does for a dependency module (used by
/// `MUTATIONS.toml` patching).
///
/// # Errors
///
/// Returns [`LangError`] on filesystem or parse failure.
pub fn load_program_with_overrides(
    entry: &Path,
    overrides: &Overrides,
) -> Result<Program, LangError> {
    load_program_with_mode(entry, overrides, LoadMode::World1)
}

/// Same as [`load_program_with_overrides`], selecting [`LoadMode::World1`] or [`LoadMode::Tool`].
///
/// # Errors
///
/// Returns [`LangError`] on filesystem or parse failure.
pub fn load_program_with_mode(
    entry: &Path,
    overrides: &Overrides,
    mode: LoadMode,
) -> Result<Program, LangError> {
    let (program, _) = load_program_and_sources_confined_with_mode(entry, overrides, None, mode)?;
    Ok(program)
}

type Overrides = std::collections::BTreeMap<std::path::PathBuf, String>;
type Preparsed =
    std::collections::HashMap<std::path::PathBuf, (String, Result<Program, LangError>)>;

struct EmbeddedVirtualPkg {
    ident: &'static str,
    name: &'static str,
    version: &'static str,
    module: &'static str,
    virtual_dir: &'static str,
    source: &'static str,
}

const EMBEDDED_KAYO_IDE: EmbeddedVirtualPkg = EmbeddedVirtualPkg {
    ident: "kayo_ide",
    name: "kayo-ide",
    version: "0.1.0",
    module: "ide",
    virtual_dir: "<embedded>/kayo_ide",
    source: include_str!("../../../../semantics/kayo-ide/ide.kayo"),
};

const EMBEDDED_KAYO_DAP: EmbeddedVirtualPkg = EmbeddedVirtualPkg {
    ident: "kayo_dap",
    name: "kayo-dap",
    version: "0.1.0",
    module: "dap",
    virtual_dir: "<embedded>/kayo_dap",
    source: include_str!("../../../../semantics/kayo-dap/dap.kayo"),
};

const EMBEDDED_KAYO_FMT: EmbeddedVirtualPkg = EmbeddedVirtualPkg {
    ident: "kayo_fmt",
    name: "kayo-fmt",
    version: "0.1.0",
    module: "fmt",
    virtual_dir: "<embedded>/kayo_fmt",
    source: include_str!("../../../../semantics/kayo-fmt/fmt.kayo"),
};

const EMBEDDED_VIRTUAL_PKGS: &[EmbeddedVirtualPkg] = &[
    EMBEDDED_KAYO_IDE,
    EMBEDDED_KAYO_DAP,
    EMBEDDED_KAYO_FMT,
];

fn virtual_pkg_file_path(pkg: &EmbeddedVirtualPkg) -> std::path::PathBuf {
    Path::new(pkg.virtual_dir).join(format!("{}.kayo", pkg.module))
}

fn embedded_virtual_pkg_for_path(path: &Path) -> Option<&'static EmbeddedVirtualPkg> {
    EMBEDDED_VIRTUAL_PKGS
        .iter()
        .find(|pkg| path == virtual_pkg_file_path(pkg))
}

fn is_virtual_embedded_path(path: &Path) -> bool {
    embedded_virtual_pkg_for_path(path).is_some()
}

struct ResolvedImport {
    target_id: String,
    package: Option<String>,
    module: String,
    path: std::path::PathBuf,
}

fn canonicalize_existing_prefix(path: &Path) -> std::path::PathBuf {
    if is_virtual_embedded_path(path) {
        return path.to_path_buf();
    }
    if let Ok(canon) = std::fs::canonicalize(path) {
        return canon;
    }
    if let (Some(parent), Some(name)) = (path.parent(), path.file_name())
        && let Ok(canon_parent) = std::fs::canonicalize(parent)
    {
        return canon_parent.join(name);
    }
    path.to_path_buf()
}

/// Resolves an `import [package::]module` written inside `importer_file` to its target file path
/// using the module loader's exact resolution rules.
#[doc(hidden)] pub fn resolve_import_path_for_file(
    importer_file: &Path,
    package: Option<&str>,
    module: &str,
    confined_root: Option<&Path>,
    mode: LoadMode,
) -> Option<std::path::PathBuf> {
    let canon_root = confined_root.map(canonicalize_existing_prefix);
    let base_dir = importer_file.parent().unwrap_or_else(|| Path::new("."));
    let importer_canon = canonicalize_existing_prefix(importer_file);
    let mut packages = PackageLoader::new(importer_file, canon_root, mode);
    let importer_id = packages.root_package_module_id(&importer_canon);
    import_target(
        &importer_id,
        package,
        module,
        base_dir,
        &mut packages,
        Span::new(0, 0, 1, 1),
    )
    .ok()
    .map(|r| r.path)
}

/// Module id and source path of `import [package::]module` written in loader module `importer`
/// (whose own source directory is `base_dir`), along with the canonicalized `(package, module)`
/// spelling to store on the AST import node.
fn import_target(
    importer: &str,
    package: Option<&str>,
    module: &str,
    base_dir: &Path,
    packages: &mut PackageLoader,
    span: Span,
) -> Result<ResolvedImport, LangError> {
    match package {
        Some("crate") => packages.crate_module_target(importer, Some(module), span),
        Some(alias) => {
            let (pkg_id, dir) = packages.module_dir(importer, alias, module, span)?;
            let id = resolve::qualified_module_id(importer, Some(&pkg_id), module);
            Ok(ResolvedImport {
                target_id: id,
                package: Some(pkg_id),
                module: module.to_owned(),
                path: dir.join(format!("{module}.kayo")),
            })
        }
        None if module == "crate" => {
            if let Some(resolved) = packages.try_crate_entry_target(importer, span)? {
                return Ok(resolved);
            }
            let path = base_dir.join(format!("{module}.kayo"));
            if importer.contains("::") {
                Ok(ResolvedImport {
                    target_id: resolve::qualified_module_id(importer, None, module),
                    package: None,
                    module: module.to_owned(),
                    path,
                })
            } else {
                let id = packages.root_package_module_id(&path);
                Ok(ResolvedImport {
                    target_id: id.clone(),
                    package: None,
                    module: id,
                    path,
                })
            }
        }
        None => {
            let path = base_dir.join(format!("{module}.kayo"));
            if importer.contains("::") {
                Ok(ResolvedImport {
                    target_id: resolve::qualified_module_id(importer, None, module),
                    package: None,
                    module: module.to_owned(),
                    path,
                })
            } else {
                let id = packages.root_package_module_id(&path);
                Ok(ResolvedImport {
                    target_id: id.clone(),
                    package: None,
                    module: id,
                    path,
                })
            }
        }
    }
}

/// Override key matched after the full and canonical source path: the bare filename of a root
/// package module, the package-qualified `pkg/module.kayo` path of a dependency module.
fn override_key(module_id: &str) -> std::path::PathBuf {
    std::path::PathBuf::from(format!("{}.kayo", module_id.replace("::", "/")))
}

fn ensure_path_confined(
    path: &Path,
    confined_root: Option<&Path>,
    span: Span,
) -> Result<(), LangError> {
    let Some(root) = confined_root else {
        return Ok(());
    };
    if is_virtual_embedded_path(path) {
        return Ok(());
    }
    let canon_path = std::fs::canonicalize(path).map_err(|e| LangError::Io {
        context: path.display().to_string(),
        detail: e.to_string(),
    })?;
    if !canon_path.starts_with(root) {
        return Err(LangError::refusal(
            WORKSPACE_ROOT_ESCAPE_CODE,
            span,
            format!(
                "path `{}` escapes configured `--workspace-root`",
                path.display()
            ),
        ));
    }
    Ok(())
}

/// Parses the root module's direct imports (local and package) in parallel, keyed by canonical
/// path. Unresolvable imports are skipped and refused by [`collect_imports`].
fn preparse_imports(
    root: &Program,
    root_id: &str,
    base_dir: &Path,
    root_canon: &Path,
    overrides: &Overrides,
    packages: &mut PackageLoader,
    confined_root: Option<&Path>,
) -> Preparsed {
    #[cfg(not(target_arch = "wasm32"))]
    let mut preparsed = Preparsed::new();
    #[cfg(target_arch = "wasm32")]
    let preparsed = Preparsed::new();
    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut to_preparse: Vec<(std::path::PathBuf, std::path::PathBuf, std::path::PathBuf)> =
            Vec::new();
        let mut seen_pre = BTreeSet::new();
        for item in &root.items {
            let (package, module, span) = match item {
                TopItem::Import {
                    package,
                    module,
                    span,
                    ..
                } => (package, module, span),
                TopItem::UseLawGroup(u) => (&u.package, &u.module, &u.span),
                _ => continue,
            };
            let Ok(resolved) = import_target(
                root_id,
                package.as_deref(),
                module,
                base_dir,
                packages,
                *span,
            ) else {
                continue;
            };
            let target_id = resolved.target_id;
            let mod_path = resolved.path;
            if ensure_path_confined(&mod_path, confined_root, *span).is_err() {
                continue;
            }
            let key = override_key(&target_id);
            let canon = std::fs::canonicalize(&mod_path).unwrap_or_else(|_| mod_path.clone());
            if canon != *root_canon
                && seen_pre.insert(canon.clone())
                && (mod_path.is_file()
                    || is_virtual_embedded_path(&mod_path)
                    || overrides.contains_key(&mod_path)
                    || overrides.contains_key(&canon)
                    || overrides.contains_key(&key))
            {
                to_preparse.push((canon, mod_path, key));
            }
        }
        if to_preparse.len() >= 2 {
            let parsed_chunks = kayo_par::map_chunks(&to_preparse, 2, 4, |chunk| {
                chunk
                    .iter()
                    .filter_map(|(canon, mod_path, key)| {
                        let src = read_kayo_with_overrides(mod_path, key, overrides).ok()?;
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
    #[cfg(target_arch = "wasm32")]
    let _ = (
        root,
        root_id,
        base_dir,
        root_canon,
        overrides,
        packages,
        confined_root,
    );
    preparsed
}

fn load_program_and_sources_confined(
    entry: &Path,
    overrides: &Overrides,
    confined_root: Option<&Path>,
) -> Result<(Program, Vec<LoadedSource>), LangError> {
    load_program_and_sources_confined_with_mode(entry, overrides, confined_root, LoadMode::World1)
}

#[doc(hidden)]
pub fn load_program_and_sources_confined_with_mode(
    entry: &Path,
    overrides: &Overrides,
    confined_root: Option<&Path>,
    mode: LoadMode,
) -> Result<(Program, Vec<LoadedSource>), LangError> {
    let canon_root = confined_root
        .map(|r| std::fs::canonicalize(r).unwrap_or_else(|_| r.to_path_buf()));
    ensure_path_confined(entry, canon_root.as_deref(), Span::new(0, 0, 1, 1))?;
    let mut visited = BTreeSet::new();
    let mut visiting = BTreeSet::new();
    let mut loaded_ids: std::collections::BTreeMap<String, std::path::PathBuf> =
        std::collections::BTreeMap::new();
    let mut merged_items = Vec::new();
    let mut modules = Vec::new();
    let mut loaded_sources: Vec<LoadedSource> = Vec::new();
    let base_dir = entry.parent().unwrap_or_else(|| Path::new("."));
    let root_rel = entry
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("main.kayo")
        .to_owned();
    let src = read_kayo_with_overrides(entry, Path::new(&root_rel), overrides)?;
    let entry_display = entry.display().to_string();
    let mut root =
        parse_program(&src).map_err(|e| e.with_source(entry_display.clone(), src.clone()))?;
    let root_canon = canonicalize_existing_prefix(entry);
    let mut packages = PackageLoader::new(entry, canon_root.clone(), mode);
    let root_id = packages.root_package_module_id(&root_canon);
    loaded_ids.insert(root_id.clone(), root_canon.clone());
    loaded_sources.push(LoadedSource {
        module: root_id.clone(),
        file: entry.to_path_buf(),
        path: entry_display.clone(),
        text: src.clone(),
        package_aliases: std::collections::BTreeMap::new(),
    });
    visiting.insert(root_canon.clone());
    let mut preparsed = preparse_imports(
        &root,
        &root_id,
        base_dir,
        &root_canon,
        overrides,
        &mut packages,
        canon_root.as_deref(),
    );
    let root_imports = collect_imports(
        &mut root,
        &root_id,
        &entry_display,
        &src,
        base_dir,
        &mut visiting,
        &mut visited,
        &mut loaded_ids,
        &mut merged_items,
        &mut modules,
        &mut loaded_sources,
        overrides,
        &mut preparsed,
        &mut packages,
        canon_root.as_deref(),
    )?;
    visiting.remove(&root_canon);
    visited.insert(root_canon);
    let items = resolve::merge(root.items, &mut merged_items);
    modules.push(root_imports.into_module(root_id, root_rel, items, root.pub_decls));
    let mut tests = root.tests;
    let mut decl_modules = qualify::qualify(&mut merged_items, &mut tests, &mut modules)
        .map_err(|e| match loaded_sources.iter().find(|s| s.module == e.module) {
            Some(s) => e.error.with_source(s.path.clone(), s.text.clone()),
            None => e.error,
        })?;
    for (loader_id, id) in packages.identities(&modules) {
        decl_modules.set_package(loader_id, id);
    }
    for source in &mut loaded_sources {
        source.package_aliases = packages.dep_aliases(&source.module);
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

/// Source text of `path`: the override keyed by its full path, by its canonical path, or by
/// `key` ([`override_key`]), else the file on disk.
fn read_kayo_with_overrides(
    path: &Path,
    key: &Path,
    overrides: &Overrides,
) -> Result<String, LangError> {
    if let Some(s) = overrides.get(path) {
        return Ok(s.clone());
    }
    if let Ok(canon) = std::fs::canonicalize(path)
        && let Some(s) = overrides.get(&canon)
    {
        return Ok(s.clone());
    }
    if let Some(s) = overrides.get(key) {
        return Ok(s.clone());
    }
    if let Some(pkg) = embedded_virtual_pkg_for_path(path) {
        return Ok(pkg.source.to_owned());
    }
    std::fs::read_to_string(path).map_err(|e| LangError::Io {
        context: path.display().to_string(),
        detail: e.to_string(),
    })
}

/// Source and parse of the module at `path`, reusing its [`preparse_imports`] result if any.
fn parse_module(
    preparsed: Option<(String, Result<Program, LangError>)>,
    path: &Path,
    key: &Path,
    overrides: &Overrides,
) -> Result<(String, Program), LangError> {
    let (src, parsed) = if let Some(found) = preparsed {
        found
    } else {
        let src = read_kayo_with_overrides(path, key, overrides)?;
        let parsed = parse_program(&src);
        (src, parsed)
    };
    match parsed {
        Ok(program) => Ok((src, program)),
        Err(e) => Err(e.with_source(path.display().to_string(), src)),
    }
}

/// Direct imports of one module and the exports its `pub import`s re-export.
struct ModuleImports {
    /// Directly imported module identifiers in declaration order.
    direct: Vec<String>,
    /// Re-exported keys to the module declaring each.
    reexports: std::collections::BTreeMap<ast::DeclKey, String>,
}

impl ModuleImports {
    /// Module `id` whose `pub` declarations are `pub_decls` and whose imports are `self`.
    fn into_module(
        self,
        id: String,
        rel_path: String,
        items: std::ops::Range<usize>,
        mut pub_decls: BTreeSet<ast::DeclKey>,
    ) -> ModuleInfo {
        pub_decls.extend(self.reexports.keys().cloned());
        ModuleInfo {
            id,
            rel_path,
            imports: self.direct,
            items,
            exports: pub_decls,
            reexports: self.reexports,
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "recursive module loader tracks DAG traversal, provenance, and re-export validation"
)]
fn collect_imports(
    program: &mut Program,
    current_id: &str,
    current_path: &str,
    current_src: &str,
    base_dir: &Path,
    visiting: &mut BTreeSet<std::path::PathBuf>,
    visited: &mut BTreeSet<std::path::PathBuf>,
    loaded_ids: &mut std::collections::BTreeMap<String, std::path::PathBuf>,
    out_items: &mut Vec<TopItem>,
    out_modules: &mut Vec<ModuleInfo>,
    loaded_sources: &mut Vec<LoadedSource>,
    overrides: &Overrides,
    preparsed: &mut Preparsed,
    packages: &mut PackageLoader,
    confined_root: Option<&Path>,
) -> Result<ModuleImports, LangError> {
    let mut direct_imports = Vec::new();
    let mut reexports = std::collections::BTreeMap::new();
    let declared: BTreeSet<String> = program
        .items
        .iter()
        .filter_map(resolve::decl_key)
        .map(|(_, n)| n)
        .collect();
    for item in &mut program.items {
        // `use law_group [pkg::]mod::G@"v";` loads `mod` like an import but binds no names.
        let (package, module, names, is_pub, span) = match item {
            TopItem::Import {
                is_pub,
                package,
                module,
                names,
                span,
            } => (package, module, Some(&*names), *is_pub, *span),
            TopItem::UseLawGroup(u) => (&mut u.package, &mut u.module, None, false, u.span),
            _ => continue,
        };
        if is_pub && names.is_some_and(Vec::is_empty) {
            return Err(LangError::refusal(
                "empty-pub-import",
                span,
                format!("`pub import` of `{module}` must list at least one name in `::{{...}}`"),
            )
            .with_source(current_path, current_src));
        }
        let resolved = import_target(
            current_id,
            package.as_deref(),
            module.as_str(),
            base_dir,
            packages,
            span,
        )
        .map_err(|e| e.with_source(current_path, current_src))?;
        let target_id = resolved.target_id;
        let mod_path = resolved.path;
        if *package != resolved.package {
            *package = resolved.package;
        }
        if *module != resolved.module {
            *module = resolved.module;
        }
        if !direct_imports.contains(&target_id) {
            direct_imports.push(target_id.clone());
        }
        ensure_path_confined(&mod_path, confined_root, span)
            .map_err(|e| e.with_source(current_path, current_src))?;
        let canon = canonicalize_existing_prefix(&mod_path);
        if let Some(existing) = loaded_ids.get(&target_id)
            && existing != &canon
        {
            return Err(LangError::refusal(
                "module-id-collision",
                span,
                format!(
                    "module id `{target_id}` resolves to two different files: `{}` and `{}`",
                    existing.display(),
                    canon.display()
                ),
            )
            .with_source(current_path, current_src));
        }
        loaded_ids.insert(target_id.clone(), canon.clone());
        if visiting.contains(&canon) {
            return Err(LangError::refusal(
                "import-cycle",
                span,
                format!("circular module import involving `{module}`"),
            )
            .with_source(current_path, current_src));
        }
        if !visited.contains(&canon) {
            visiting.insert(canon.clone());
            let mod_display = mod_path.display().to_string();
            let rel_path = override_key(&target_id);
            let (src, mut sub) =
                parse_module(preparsed.remove(&canon), &mod_path, &rel_path, overrides)?;
            loaded_sources.push(LoadedSource {
                module: target_id.clone(),
                file: mod_path.clone(),
                path: mod_display.clone(),
                text: src.clone(),
                package_aliases: std::collections::BTreeMap::new(),
            });
            let sub_dir = mod_path.parent().unwrap_or(base_dir);
            let sub_imports = collect_imports(
                &mut sub,
                &target_id,
                &mod_display,
                &src,
                sub_dir,
                visiting,
                visited,
                loaded_ids,
                out_items,
                out_modules,
                loaded_sources,
                overrides,
                preparsed,
                packages,
                confined_root,
            )?;
            visiting.remove(&canon);
            visited.insert(canon);
            let items = resolve::merge(sub.items, out_items);
            out_modules.push(sub_imports.into_module(
                target_id.clone(),
                rel_path.to_string_lossy().into_owned(),
                items,
                sub.pub_decls,
            ));
        }
        if let Some(names) = names
            && let Some(target) = out_modules.iter().find(|m| m.id == target_id)
        {
            resolve::check_import(target, names, span)
                .and_then(|()| {
                    if is_pub {
                        reexport(target, names, current_id, &declared, span, &mut reexports)
                    } else {
                        Ok(())
                    }
                })
                .map_err(|e| e.with_source(current_path, current_src))?;
        }
    }
    Ok(ModuleImports {
        direct: direct_imports,
        reexports,
    })
}

/// Records the exports of `target` named by `pub import target::{names};` in module `current_id`
/// as re-exports, each to the module declaring it.
fn reexport(
    target: &ModuleInfo,
    names: &[String],
    current_id: &str,
    declared: &BTreeSet<String>,
    span: Span,
    reexports: &mut std::collections::BTreeMap<ast::DeclKey, String>,
) -> Result<(), LangError> {
    for key in target.exports.iter().filter(|(_, n)| names.contains(n)) {
        if declared.contains(&key.1) {
            return Err(LangError::refusal(
                "duplicate-declaration",
                span,
                format!(
                    "module `{current_id}` declares `{}` and cannot also re-export `{}::{}`",
                    key.1, target.id, key.1
                ),
            ));
        }
        let origin = target
            .reexports
            .get(key)
            .cloned()
            .unwrap_or_else(|| target.id.clone());
        reexports.insert(key.clone(), origin);
    }
    Ok(())
}

/// Lazily resolved package graph for `import pkg::mod::{..}` items, located from the entry file's
/// nearest enclosing `kayo.toml`.
struct PackageLoader {
    entry: std::path::PathBuf,
    confined_root: Option<std::path::PathBuf>,
    mode: LoadMode,
    workspace: Option<manifest::KayoWorkspace>,
    used_virtual_pkgs: std::collections::BTreeMap<String, &'static EmbeddedVirtualPkg>,
}

impl PackageLoader {
    fn new(entry: &Path, confined_root: Option<std::path::PathBuf>, mode: LoadMode) -> Self {
        Self {
            entry: entry.to_path_buf(),
            confined_root,
            mode,
            workspace: None,
            used_virtual_pkgs: std::collections::BTreeMap::new(),
        }
    }

    fn enclosing_manifest(&self) -> Option<manifest::KayoManifest> {
        let entry = canonicalize_existing_prefix(&self.entry);
        entry
            .ancestors()
            .skip(1)
            .take_while(|dir| {
                self.confined_root
                    .as_deref()
                    .is_none_or(|root| dir.starts_with(root))
            })
            .find(|dir| dir.join("kayo.toml").is_file())
            .and_then(|dir| {
                ensure_path_confined(
                    &dir.join("kayo.toml"),
                    self.confined_root.as_deref(),
                    Span::new(0, 0, 1, 1),
                )
                .ok()?;
                manifest::KayoManifest::load(dir).ok()
            })
    }

    fn root_package_module_id(&self, path: &Path) -> String {
        let canon = canonicalize_existing_prefix(path);
        let stem = canon
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("main");
        if let Some(m) = self.enclosing_manifest() {
            let mod_dir = canonicalize_existing_prefix(&m.module_dir());
            if canon.parent() == Some(mod_dir.as_path()) {
                return stem.to_owned();
            }
            let root_dir = canonicalize_existing_prefix(&m.root_dir);
            if let Ok(rel) = canon.strip_prefix(&root_dir) {
                let without_ext = rel.with_extension("");
                let normalized = without_ext
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy())
                    .collect::<Vec<_>>()
                    .join("/");
                if !normalized.is_empty() {
                    return normalized;
                }
            }
            let without_ext = canon.with_extension("");
            let normalized = without_ext.to_string_lossy().into_owned();
            if !normalized.is_empty() {
                return normalized;
            }
        }
        stem.to_owned()
    }

    fn try_workspace(
        &mut self,
        span: Span,
    ) -> Result<Option<&manifest::KayoWorkspace>, LangError> {
        if self.workspace.is_none() {
            let entry = std::fs::canonicalize(&self.entry).unwrap_or_else(|_| self.entry.clone());
            let Some(manifest_dir) = entry
                .ancestors()
                .skip(1)
                .take_while(|dir| {
                    self.confined_root
                        .as_deref()
                        .is_none_or(|root| dir.starts_with(root))
                })
                .find(|dir| dir.join("kayo.toml").is_file())
            else {
                return Ok(None);
            };
            ensure_path_confined(
                &manifest_dir.join("kayo.toml"),
                self.confined_root.as_deref(),
                span,
            )?;
            let root = manifest::KayoManifest::load(manifest_dir)?;
            ensure_path_confined(&root.entry_path(), self.confined_root.as_deref(), span)?;
            let ws = manifest::KayoWorkspace::load_confined_with_mode(
                root,
                self.confined_root.as_deref(),
                self.mode,
            )
            .map_err(|e| e.into_lang_error(span))?;
            self.workspace = Some(ws);
        }
        Ok(self.workspace.as_ref())
    }

    fn workspace(&mut self, span: Span) -> Result<&manifest::KayoWorkspace, LangError> {
        let _ = self.try_workspace(span)?;
        self.workspace.as_ref().ok_or_else(|| LangError::Io {
            context: self.entry.display().to_string(),
            detail: "package imports require an enclosing kayo.toml with [dependencies]".to_owned(),
        })
    }

    fn workspace_for_crate(&mut self, span: Span) -> Result<&manifest::KayoWorkspace, LangError> {
        let _ = self.try_workspace(span)?;
        self.workspace.as_ref().ok_or_else(|| LangError::Io {
            context: self.entry.display().to_string(),
            detail: "`import crate::...` requires an enclosing kayo.toml".to_owned(),
        })
    }

    fn crate_module_target(
        &mut self,
        importer: &str,
        module: Option<&str>,
        span: Span,
    ) -> Result<ResolvedImport, LangError> {
        let ws = self.workspace_for_crate(span)?;
        Ok(resolve_crate_import(ws, importer, module))
    }

    fn try_crate_entry_target(
        &mut self,
        importer: &str,
        span: Span,
    ) -> Result<Option<ResolvedImport>, LangError> {
        let Some(ws) = self.try_workspace(span)? else {
            return Ok(None);
        };
        Ok(Some(resolve_crate_import(ws, importer, None)))
    }

    /// Published identity of the compiled package (`""`) and of every dependency owning a loaded
    /// module. An entry file outside any package's module directory has no identity unless loaded
    /// in [`LoadMode::Tool`] or declared as a `[tools]` / `[ide]` entry.
    fn identities(&self, modules: &[ModuleInfo]) -> Vec<(String, PackageId)> {
        let id = |m: &manifest::KayoManifest| PackageId {
            name: m.name.clone(),
            version: m.version.clone(),
        };
        let entry = std::fs::canonicalize(&self.entry).unwrap_or_else(|_| self.entry.clone());
        let root = self.enclosing_manifest().filter(|m| {
            !m.name.is_empty()
                && (std::fs::canonicalize(m.module_dir()).ok().as_deref() == entry.parent()
                    || self.mode == LoadMode::Tool
                    || m.tools.values().any(|p| {
                        std::fs::canonicalize(m.root_dir.join(p)).ok().as_deref()
                            == Some(entry.as_path())
                    })
                    || m.ide_entry.as_ref().is_some_and(|p| {
                        std::fs::canonicalize(m.root_dir.join(p)).ok().as_deref()
                            == Some(entry.as_path())
                    }))
        });
        let mut out: Vec<(String, PackageId)> = root
            .iter()
            .map(|m| (core_hash::QualKey::ROOT_PKG.to_owned(), id(m)))
            .collect();
        let used: BTreeSet<&str> = modules
            .iter()
            .map(|m| core_hash::QualKey::split_module_id(&m.id).0)
            .collect();
        if let Some(ws) = &self.workspace {
            out.extend(
                ws.packages
                    .iter()
                    .filter(|(name, _)| used.contains(name.as_str()))
                    .map(|(name, pkg)| (name.clone(), id(&pkg.manifest))),
            );
        }
        for (loader_id, vpkg) in &self.used_virtual_pkgs {
            if used.contains(loader_id.as_str()) && !out.iter().any(|(name, _)| name == loader_id) {
                out.push((
                    loader_id.clone(),
                    PackageId {
                        name: vpkg.name.to_owned(),
                        version: vpkg.version.to_owned(),
                    },
                ));
            }
        }
        out
    }

    /// Map of every dependency import identifier (including `package = "..."` aliases) declared
    /// by the package owning `module_id` to its canonical resolved package identifier.
    fn dep_aliases(&self, module_id: &str) -> std::collections::BTreeMap<String, String> {
        let mut aliases = std::collections::BTreeMap::new();
        if let Some(ws) = &self.workspace {
            let (owner, _) = core_hash::QualKey::split_module_id(module_id);
            let owner = if owner.is_empty() {
                ws.root.as_str()
            } else {
                owner
            };
            if let Some(pkg) = ws.packages.get(owner) {
                for (ident, canon) in &pkg.dependencies {
                    aliases.insert(ident.clone(), canon.clone());
                }
            }
        }
        for (loader_id, vpkg) in &self.used_virtual_pkgs {
            aliases
                .entry(vpkg.ident.to_owned())
                .or_insert_with(|| loader_id.clone());
        }
        aliases
    }

    /// Package identifier and module directory of the dependency imported as `pkg` from loader
    /// module `importer`.
    fn module_dir(
        &mut self,
        importer: &str,
        pkg: &str,
        module: &str,
        span: Span,
    ) -> Result<(String, std::path::PathBuf), LangError> {
        if let Some(vpkg) = EMBEDDED_VIRTUAL_PKGS.iter().find(|p| p.ident == pkg) {
            let mut ws_occupies_ident = false;
            if let Some(ws) = self.try_workspace(span)? {
                let (importer_pkg, _) = core_hash::QualKey::split_module_id(importer);
                let importer_pkg = if importer_pkg.is_empty() {
                    ws.root.as_str()
                } else {
                    importer_pkg
                };
                if let Some((id, dep)) = ws.dependency_of(importer_pkg, pkg) {
                    return Ok((id.to_owned(), dep.manifest.module_dir()));
                }
                if let Some(dev_key) = ws
                    .packages
                    .get(importer_pkg)
                    .and_then(|p| p.manifest.dev_dependency_key(pkg))
                {
                    return Err(dev_dep_in_world1_error(importer_pkg, pkg, dev_key, span));
                }
                if is_reachable_via_world1_deps(ws, vpkg.ident)
                    && let Some(dep) = ws.packages.get(vpkg.ident)
                {
                    return Ok((vpkg.ident.to_owned(), dep.manifest.module_dir()));
                }
                ws_occupies_ident = ws.packages.contains_key(vpkg.ident);
            }
            if module != vpkg.module {
                return Err(LangError::Io {
                    context: format!("{}/{module}.kayo", vpkg.virtual_dir),
                    detail: format!(
                        "embedded package `{}` only provides module `{}`, not `{module}`",
                        vpkg.ident, vpkg.module
                    ),
                });
            }
            let loader_pkg_id = if ws_occupies_ident {
                format!("__embedded_{}", vpkg.ident)
            } else {
                vpkg.ident.to_owned()
            };
            self.used_virtual_pkgs.insert(loader_pkg_id.clone(), vpkg);
            return Ok((loader_pkg_id, std::path::PathBuf::from(vpkg.virtual_dir)));
        }
        let ws = self.workspace(span)?;
        let (importer_pkg, _) = core_hash::QualKey::split_module_id(importer);
        let importer_pkg = if importer_pkg.is_empty() {
            ws.root.as_str()
        } else {
            importer_pkg
        };
        if let Some((id, dep)) = ws.dependency_of(importer_pkg, pkg) {
            return Ok((id.to_owned(), dep.manifest.module_dir()));
        }
        if let Some(dev_key) = ws
            .packages
            .get(importer_pkg)
            .and_then(|p| p.manifest.dev_dependency_key(pkg))
        {
            return Err(dev_dep_in_world1_error(importer_pkg, pkg, dev_key, span));
        }
        Err(LangError::Io {
            context: format!("kayo.toml [dependencies] of `{importer_pkg}`"),
            detail: format!("package `{pkg}` is not a declared dependency"),
        })
    }
}

fn is_reachable_via_world1_deps(ws: &manifest::KayoWorkspace, target_pkg: &str) -> bool {
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut stack: Vec<&str> = Vec::new();
    if let Some(root) = ws.packages.get(ws.root.as_str()) {
        for key in root.manifest.dependencies.keys() {
            let ident = manifest::import_ident(key);
            if let Some(dep_id) = root.dependencies.get(&ident)
                && visited.insert(dep_id.as_str())
            {
                stack.push(dep_id.as_str());
            }
        }
    }
    while let Some(pkg_id) = stack.pop() {
        if pkg_id == target_pkg {
            return true;
        }
        if let Some(pkg) = ws.packages.get(pkg_id) {
            for dep_id in pkg.dependencies.values() {
                if visited.insert(dep_id.as_str()) {
                    stack.push(dep_id.as_str());
                }
            }
        }
    }
    false
}

fn dev_dep_in_world1_error(importer_pkg: &str, pkg: &str, dev_key: &str, span: Span) -> LangError {
    LangError::refusal(
        DEV_DEP_IN_WORLD1_CODE,
        span,
        format!(
            "package `{pkg}` (declared as `{dev_key}` in [dev-dependencies] of `{importer_pkg}`) \
             cannot be imported in World-1 mode; move it to [dependencies] or import it from a \
             [tools] entry"
        ),
    )
}

fn resolve_crate_import(
    ws: &manifest::KayoWorkspace,
    importer: &str,
    module: Option<&str>,
) -> ResolvedImport {
    let (importer_pkg, _) = core_hash::QualKey::split_module_id(importer);
    let owner_key = if importer_pkg.is_empty() {
        ws.root.as_str()
    } else {
        importer_pkg
    };
    let pkg = &ws.packages[owner_key];
    let (resolved_mod, path) = if let Some(m) = module {
        (
            m.to_owned(),
            pkg.manifest.module_dir().join(format!("{m}.kayo")),
        )
    } else {
        let entry_path = pkg.manifest.entry_path();
        let stem = entry_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("main")
            .to_owned();
        (stem, entry_path)
    };
    let target_id = if importer_pkg.is_empty() {
        resolved_mod.clone()
    } else {
        format!("{importer_pkg}::{resolved_mod}")
    };
    ResolvedImport {
        target_id,
        package: None,
        module: resolved_mod,
        path,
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
    let (_, core) = load_and_elaborate_with_options(
        &entry,
        &std::collections::BTreeMap::new(),
        false,
        None,
        LoadMode::World1,
    )?;
    Ok(core)
}

#[cfg(test)]
mod package_tests {
    use super::resolve::fixtures::TempWorkspace;
    use super::{LangError, Program, load_and_elaborate_with_overrides, load_program_with_overrides};
    use crate::lang::ast::TopItem;
    use std::collections::BTreeMap;
    use std::path::{Path, PathBuf};

    fn load(entry: &Path) -> Result<Program, LangError> {
        load_and_elaborate_with_overrides(entry, &BTreeMap::new()).map(|(p, _)| p)
    }

    fn kayo_regex_dir() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-regex")
    }

    fn app(ws: &TempWorkspace, deps: &str, main: &str) -> PathBuf {
        ws.write(
            "app/kayo.toml",
            &format!(
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
                 [dependencies]\n{deps}"
            ),
        );
        ws.write("app/main.kayo", main)
    }

    fn lib(ws: &TempWorkspace, name: &str, modules: &[(&str, &str)]) {
        ws.write(
            &format!("{name}/kayo.toml"),
            &format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\nentry = \"src/main.kayo\"\n"),
        );
        for (module, src) in modules {
            ws.write(&format!("{name}/src/{module}.kayo"), src);
        }
    }

    fn fn_names(program: &Program) -> Vec<&str> {
        program
            .items
            .iter()
            .filter_map(|it| match it {
                TopItem::Fn(f) => Some(f.name.as_str()),
                _ => None,
            })
            .collect()
    }

    /// `CHECKED` refuses at elaboration unless `cond` holds.
    fn checked(cond: &str) -> String {
        format!("const CHECKED: U8 = if {cond} {{ 1 }} else {{ undef(\"check_failed\") }};\n")
    }

    #[test]
    fn kebab_case_dependency_imports_and_evaluates_the_real_kayo_regex() {
        let ws = TempWorkspace::new("kebab-regex");
        let path = kayo_regex_dir().display().to_string();
        let valid = "re_is_valid_token_regex(\"[a-z]+\") && !re_is_valid_token_regex(\"(\")";
        let main = |cond: &str| {
            format!(
                "import kayo_regex::regex::{{re_is_valid_token_regex}};\n\
                 import kayo_regex::ast::{{Re}};\n{}\
                 pub fn valid(p: Str) -> Bool {{ re_is_valid_token_regex(p) }}\n",
                checked(cond)
            )
        };
        let entry = app(&ws, &format!("kayo-regex = {{ path = \"{path}\" }}\n"), &main(valid));
        let program = load(&entry).expect("kayo-regex imports as kayo_regex");
        assert!(program.modules.iter().any(|m| m.id == "kayo_regex::regex"));
        assert_eq!(
            program.decl_modules.package("kayo_regex").map(|p| p.name.as_str()),
            Some("kayo-regex")
        );
        let entry = app(
            &ws,
            &format!("kayo-regex = {{ path = \"{path}\" }}\n"),
            &main(&format!("!({valid})")),
        );
        let err = load(&entry).expect_err("the constant evaluates the imported function");
        assert_eq!(err.refusal_code(), Some("const-eval-refused"), "{err}");

        let entry = app(
            &ws,
            &format!("rx = {{ package = \"kayo-regex\", path = \"{path}\" }}\n"),
            &main(valid).replace("kayo_regex::", "rx::"),
        );
        let program = load(&entry).expect("renamed dependency");
        assert!(
            program.modules.iter().any(|m| m.id == "kayo_regex::regex"),
            "a renamed dependency keeps its package identity"
        );
        let entry = app(
            &ws,
            &format!("rx = {{ package = \"kayo-regex\", path = \"{path}\" }}\n"),
            &main(valid),
        );
        let err = load(&entry).expect_err("a renamed dependency is imported by its key only");
        assert!(err.to_string().contains("not a declared dependency"), "{err}");
        let entry = app(
            &ws,
            &format!("rx = {{ package = \"kayo-lexer\", path = \"{path}\" }}\n"),
            &main(valid).replace("kayo_regex::", "rx::"),
        );
        let err = load(&entry).expect_err("package name mismatch");
        assert!(
            err.to_string()
                .contains("names package `kayo-lexer` but resolves to package `kayo-regex`"),
            "{err}"
        );
    }

    #[test]
    fn bare_filename_overrides_only_root_package_modules() {
        let ws = TempWorkspace::new("override-scope");
        lib(
            &ws,
            "lib",
            &[
                ("main", "pub fn lib_main() -> U8 { 0 }\n"),
                ("ast", "pub fn lib_ast() -> U8 { 7 }\n"),
            ],
        );
        ws.write("app/ast.kayo", "pub fn root_ast() -> U8 { 1 }\n");
        let entry = app(
            &ws,
            "lib = { path = \"../lib\" }\n",
            "import ast::{root_ast};\nimport lib::ast::{lib_ast};\n\
             pub fn f() -> U8 { root_ast() + lib_ast() }\n",
        );
        let overrides = BTreeMap::from([(
            PathBuf::from("ast.kayo"),
            "pub fn root_ast() -> U8 { 2 }\npub fn root_overridden() -> U8 { 3 }\n".to_owned(),
        )]);
        let program = load_program_with_overrides(&entry, &overrides).expect("loads");
        let names = fn_names(&program);
        assert!(names.contains(&"root_overridden"), "{names:?}");
        assert!(
            names.contains(&"lib_ast"),
            "the dependency's ast.kayo is untouched: {names:?}"
        );
        load_and_elaborate_with_overrides(&entry, &overrides).expect("elaborates");

        let overrides = BTreeMap::from([(
            PathBuf::from("lib/ast.kayo"),
            "pub fn lib_ast() -> U8 { 8 }\npub fn lib_overridden() -> U8 { 9 }\n".to_owned(),
        )]);
        let names = fn_names(&load_program_with_overrides(&entry, &overrides).expect("loads"))
            .into_iter()
            .map(str::to_owned)
            .collect::<Vec<_>>();
        assert!(names.iter().any(|n| n == "lib_overridden"), "{names:?}");
        assert!(!names.iter().any(|n| n == "root_overridden"), "{names:?}");
    }

    #[test]
    fn pub_import_reexports_through_intra_package_facades() {
        let ws = TempWorkspace::new("pub-import");
        ws.write(
            "sub.kayo",
            "pub fn foo() -> U8 { 1 }\nfn hidden() -> U8 { 2 }\npub struct S { n: U8 }\n",
        );
        ws.write(
            "other.kayo",
            "pub fn foo() -> U8 { 9 }\npub fn other_val() -> U8 { foo() }\n",
        );
        ws.write("facade.kayo", "pub import sub::{foo, S};\npub fn twice() -> U8 { foo() + foo() }\n");
        ws.write("outer.kayo", "pub import facade::{foo};\n");
        let main = |imports: &str| {
            format!(
                "{imports}\nimport other::{{other_val}};\n{}\
                 pub fn f() -> U8 {{ let s = new S {{ n: 1 }}; s.n + foo() }}\n",
                checked("foo() == 1 && other_val() == 9 && twice() == 2")
            )
        };
        let entry = ws.write(
            "main.kayo",
            &main("import facade::{foo, S, twice};"),
        );
        let program = load(&entry).expect("facade re-exports");
        let facade = program.modules.iter().find(|m| m.id == "facade").expect("facade");
        assert_eq!(
            facade.reexports.values().collect::<Vec<_>>(),
            ["sub", "sub"],
            "{:?}",
            facade.reexports
        );
        let entry = ws.write(
            "main.kayo",
            &main("import outer::{foo};\nimport sub::{S};\nimport facade::{twice};"),
        );
        load(&entry).expect("re-exports chain");

        for (facade, code) in [
            ("pub import sub::{hidden};\n", "private-import"),
            ("pub fn foo() -> U8 { 3 }\npub import sub::{foo};\n", "duplicate-declaration"),
        ] {
            ws.write("facade.kayo", facade);
            let entry = ws.write("main.kayo", "import facade::{foo};\n");
            let err = load(&entry).expect_err(facade);
            assert_eq!(err.refusal_code(), Some(code), "{facade}: {err}");
        }
        ws.write("facade.kayo", "import sub::{foo};\npub fn g() -> U8 { foo() }\n");
        let entry = ws.write("main.kayo", "import facade::{foo};\n");
        let err = load(&entry).expect_err("a plain import is not re-exported");
        assert_eq!(err.refusal_code(), Some("private-import"), "{err}");
    }

    #[test]
    fn pub_import_reexports_across_packages() {
        let ws = TempWorkspace::new("pub-import-pkg");
        lib(
            &ws,
            "my-lib",
            &[
                ("main", "pub import imp::{lib_fn, Cfg};\n"),
                ("imp", "pub struct Cfg { k: U8 }\npub fn lib_fn(c: Cfg) -> U8 { c.k }\nfn private_fn() -> U8 { 0 }\n"),
            ],
        );
        ws.write("app/facade.kayo", "pub import my_lib::imp::{lib_fn};\n");
        let entry = app(
            &ws,
            "my-lib = { path = \"../my-lib\" }\n",
            &format!(
                "import my_lib::main::{{lib_fn, Cfg}};\n{}",
                checked("lib_fn(new Cfg { k: 4 }) == 4")
            ),
        );
        load(&entry).expect("the dependency's facade module re-exports");
        let entry = app(
            &ws,
            "my-lib = { path = \"../my-lib\" }\n",
            "import facade::{lib_fn};\nimport my_lib::main::{Cfg};\n\
             pub fn f() -> U8 { lib_fn(new Cfg { k: 1 }) }\n",
        );
        load(&entry).expect("a root facade re-exports a dependency item");
        ws.write("app/facade.kayo", "pub import my_lib::imp::{private_fn};\n");
        let entry = app(&ws, "my-lib = { path = \"../my-lib\" }\n", "import facade::{private_fn};\n");
        let err = load(&entry).expect_err("private");
        assert_eq!(err.refusal_code(), Some("private-import"), "{err}");

        for empty in [
            "pub import my_lib::imp;\n",
            "pub import my_lib::imp::{};\n",
        ] {
            ws.write("app/facade.kayo", empty);
            let entry = app(&ws, "my-lib = { path = \"../my-lib\" }\n", "import facade;\n");
            let err = load(&entry).expect_err(empty);
            assert_eq!(err.refusal_code(), Some("empty-pub-import"), "{empty}: {err}");
        }
    }

    #[test]
    fn module_sources_respects_scoped_override_keys_and_aliased_deps() {
        let ws = TempWorkspace::new("mod-sources-pkg");
        lib(
            &ws,
            "my-lib",
            &[
                ("ast", "pub fn dep_v() -> U8 { 10 }\n"),
                ("extra", "pub fn extra_v() -> U8 { 20 }\n"),
            ],
        );
        let root_ast = ws.write("app/ast.kayo", "pub fn root_v() -> U8 { 1 }\n");
        let entry = app(
            &ws,
            "rx = { package = \"my-lib\", path = \"../my-lib\" }\n",
            "import ast::{root_v};\nimport rx::ast::{dep_v};\n\
             pub fn f() -> U8 { root_v() + dep_v() }\n",
        );
        let (_, sources) =
            super::module_sources::ModuleSources::load(&entry).expect("load snapshot");

        // Bare `ast.kayo` overrides only the root module, never `my_lib::ast`.
        let bare_override = BTreeMap::from([(
            PathBuf::from("ast.kayo"),
            "pub fn root_v() -> U8 { 2 }\n".to_owned(),
        )]);
        let pinned = sources.pinned(&bare_override);
        let dep_ast = root_ast
            .parent()
            .expect("app dir")
            .join("../my-lib/src/ast.kayo");
        let dep_ast_canon = std::fs::canonicalize(&dep_ast).expect("canon dep_ast");
        assert_eq!(
            pinned.get(&root_ast).map(String::as_str),
            Some("pub fn root_v() -> U8 { 2 }\n")
        );
        assert!(
            pinned
                .iter()
                .any(|(p, text)| std::fs::canonicalize(p).ok().as_deref() == Some(&dep_ast_canon)
                    && text == "pub fn dep_v() -> U8 { 10 }\n"),
            "bare ast.kayo override must not clobber my_lib::ast: {pinned:?}"
        );
        let dep_override = BTreeMap::from([(
            PathBuf::from("my_lib/ast.kayo"),
            "pub fn dep_v() -> U8 { 11 }\n".to_owned(),
        )]);
        assert_ne!(
            sources.digest(&bare_override),
            sources.digest(&dep_override),
            "root override and scoped dependency override must hash distinct modules"
        );

        // `covers` resolves declared dependency aliases (`rx` -> `my_lib`).
        let keep_alias = BTreeMap::from([(
            entry.clone(),
            "import ast::{root_v};\nimport rx::ast::{dep_v};\n\
             pub fn f() -> U8 { root_v() + dep_v() + 1 }\n"
                .to_owned(),
        )]);
        assert!(sources.covers(&keep_alias), "existing aliased import stays covered");

        // Unaliased canonical name (not declared as a key), new dep module, and unknown alias
        // must all fail closed (`covers == false`).
        for uncovered in [
            "import ast::{root_v};\nimport my_lib::ast::{dep_v};\npub fn f() -> U8 { 0 }\n",
            "import ast::{root_v};\nimport rx::ast::{dep_v};\nimport rx::extra::{extra_v};\npub fn f() -> U8 { 0 }\n",
            "import ast::{root_v};\nimport bogus::ast::{dep_v};\npub fn f() -> U8 { 0 }\n",
        ] {
            let ov = BTreeMap::from([(entry.clone(), uncovered.to_owned())]);
            assert!(!sources.covers(&ov), "must not cover: {uncovered}");
        }
    }

    #[test]
    fn virtual_kayo_ide_rejects_unknown_modules_and_prefers_workspace_package() {
        let ws = TempWorkspace::new("kayo-ide-guard");
        // 1. Unknown module under virtual `kayo_ide` fails cleanly without filesystem fallback.
        let single = ws.write(
            "single.kayo",
            "import kayo_ide::bogus::{IdeDiag};\npub fn f() -> U8 { 0 }\n",
        );
        let err = load(&single).expect_err("unknown virtual kayo_ide module must fail");
        let msg = err.to_string();
        assert!(
            msg.contains("only provides module `ide`") && msg.contains("bogus"),
            "unexpected error: {msg}"
        );

        // 2. When the workspace already defines `kayo-ide` in `ws.packages`, a dependency module
        //    that imports `kayo_ide::ide` without declaring `kayo-ide` directly resolves to the
        //    workspace package instead of dual-loading embedded `<embedded>/kayo_ide`.
        ws.write(
            "kayo-ide/kayo.toml",
            "[package]\nname = \"kayo-ide\"\nversion = \"9.9.9\"\nentry = \"ide.kayo\"\n",
        );
        ws.write(
            "kayo-ide/ide.kayo",
            "pub fn ws_marker() -> U8 { 77 }\n",
        );
        lib(
            &ws,
            "helper",
            &[(
                "main",
                "import kayo_ide::ide::{ws_marker};\npub fn from_helper() -> U8 { ws_marker() }\n",
            )],
        );
        let entry = app(
            &ws,
            "kayo-ide = { path = \"../kayo-ide\" }\nhelper = { path = \"../helper\" }\n",
            &format!(
                "import kayo_ide::ide::{{ws_marker}};\nimport helper::main::{{from_helper}};\n{}",
                checked("ws_marker() == 77 && from_helper() == 77")
            ),
        );
        let prog = load(&entry).expect("workspace kayo_ide package must be shared without dual-load");
        let ide_mods: Vec<_> = prog
            .modules
            .iter()
            .filter(|m| m.id.contains("kayo_ide"))
            .collect();
        assert_eq!(
            ide_mods.len(),
            1,
            "kayo_ide::ide must be loaded exactly once: {ide_mods:?}"
        );
    }

    #[test]
    fn virtual_kayo_dap_imports_rejects_unknown_and_prefers_workspace_package() {
        let ws = TempWorkspace::new("kayo-dap-guard");

        let direct = ws.write(
            "direct.kayo",
            "import kayo_dap::dap::{DebugView, DapStepInfo, DapLocal, DapFrame, all_frames_valid};\n\
             fn get_frames(s: DapStepInfo) -> List<DapFrame> {\n\
                 let locals = [\n\
                     new DapLocal { name: \"rule\", value: s.rule, ty: Option::Some(\"Str\"), presentation: Option::None },\n\
                     new DapLocal { name: \"inputs\", value: s.inputs_json, ty: Option::Some(\"Json\"), presentation: Option::Some(\"data\") },\n\
                 ];\n\
                 [new DapFrame {\n\
                     name: if Str::len(s.rule) == 0 { \"<unnamed>\" } else { s.rule },\n\
                     uri: match s.rule_uri { Option::Some(u) => Option::Some(u), Option::None => s.universe_id },\n\
                     source_digest: s.events_json,\n\
                     span: s.rule_span,\n\
                     locals: locals,\n\
                     presentation: Option::Some(\"normal\"),\n\
                 }]\n\
             }\n\
             pub machine SimpleDap : DebugView {\n\
                 rule frames = get_frames;\n\
             }\n",
        );
        let (prog, core) = load_and_elaborate_with_overrides(&direct, &BTreeMap::new())
            .expect("embedded kayo_dap::dap must parse, check, lower, and seal cleanly");
        assert!(prog.modules.iter().any(|m| m.id == "kayo_dap::dap"));
        assert_eq!(
            prog.decl_modules
                .package("kayo_dap")
                .map(|p| (p.name.as_str(), p.version.as_str())),
            Some(("kayo-dap", "0.1.0"))
        );
        assert!(
            core.hooks
                .iter()
                .any(|h| core.decl_modules.source_name(&h.name) == "DebugView"
                    && h.kind == crate::lang::ast::IfaceKind::Effect),
            "DebugView effect must be present in sealed CoreProgram"
        );
        let handlers = super::tool_contract::extract_tool_handlers("dap", &prog, &core);
        assert_eq!(handlers.len(), 1);
        assert_eq!(handlers[0].effects.len(), 1);
        assert_eq!(handlers[0].effects[0].package, "kayo-dap");
        assert_eq!(handlers[0].effects[0].version, "0.1.0");
        assert_eq!(handlers[0].effects[0].effect, "DebugView");

        let bogus = ws.write(
            "bogus.kayo",
            "import kayo_dap::bogus::{DebugView};\npub fn f() -> U8 { 0 }\n",
        );
        let err = load(&bogus).expect_err("unknown virtual kayo_dap module must fail");
        let msg = err.to_string();
        assert!(
            msg.contains("only provides module `dap`") && msg.contains("bogus"),
            "unexpected error: {msg}"
        );

        ws.write(
            "kayo-dap/kayo.toml",
            "[package]\nname = \"kayo-dap\"\nversion = \"9.9.9\"\nentry = \"dap.kayo\"\n",
        );
        ws.write(
            "kayo-dap/dap.kayo",
            "pub fn ws_dap_marker() -> U8 { 88 }\n",
        );
        lib(
            &ws,
            "dap-helper",
            &[(
                "main",
                "import kayo_dap::dap::{ws_dap_marker};\npub fn from_helper() -> U8 { ws_dap_marker() }\n",
            )],
        );
        let entry = app(
            &ws,
            "kayo-dap = { path = \"../kayo-dap\" }\ndap-helper = { path = \"../dap-helper\" }\n",
            &format!(
                "import kayo_dap::dap::{{ws_dap_marker}};\nimport dap_helper::main::{{from_helper}};\n{}",
                checked("ws_dap_marker() == 88 && from_helper() == 88")
            ),
        );
        let prog = load(&entry).expect("workspace kayo_dap package must be preferred without dual-load");
        let dap_mods: Vec<_> = prog
            .modules
            .iter()
            .filter(|m| m.id.contains("kayo_dap"))
            .collect();
        assert_eq!(
            dap_mods.len(),
            1,
            "kayo_dap::dap must be loaded exactly once: {dap_mods:?}"
        );
        assert_eq!(
            prog.decl_modules
                .package("kayo_dap")
                .map(|p| p.version.as_str()),
            Some("9.9.9")
        );
    }

    #[test]
    fn virtual_kayo_fmt_imports_rejects_unknown_and_prefers_workspace_package() {
        let ws = TempWorkspace::new("kayo-fmt-guard");

        let direct = ws.write(
            "direct.kayo",
            "import kayo_fmt::fmt::{Formatter};\n\
             pub struct MiniAst { text: Str }\n\
             fn do_parse(s: Str) -> Option<MiniAst> { Option::Some(new MiniAst { text: s }) }\n\
             fn do_unparse(a: MiniAst) -> Str { a.text }\n\
             fn do_fmt(s: Str) -> Str { s }\n\
             pub machine SimpleFmt : Formatter<MiniAst> {\n\
                 rule parse = do_parse;\n\
                 rule unparse = do_unparse;\n\
                 rule fmt = do_fmt;\n\
             }\n",
        );
        let (prog, core) = load_and_elaborate_with_overrides(&direct, &BTreeMap::new())
            .expect("embedded kayo_fmt::fmt must parse, check, lower, and seal cleanly");
        assert!(prog.modules.iter().any(|m| m.id == "kayo_fmt::fmt"));
        assert_eq!(
            prog.decl_modules
                .package("kayo_fmt")
                .map(|p| (p.name.as_str(), p.version.as_str())),
            Some(("kayo-fmt", "0.1.0"))
        );
        assert!(
            core.hooks
                .iter()
                .any(|h| core.decl_modules.source_name(&h.name) == "Formatter"
                    && h.kind == crate::lang::ast::IfaceKind::Effect),
            "Formatter effect must be present in sealed CoreProgram"
        );
        let handlers = super::tool_contract::extract_tool_handlers("fmt", &prog, &core);
        assert_eq!(handlers.len(), 1);
        assert_eq!(handlers[0].effects.len(), 1);
        assert_eq!(handlers[0].effects[0].package, "kayo-fmt");
        assert_eq!(handlers[0].effects[0].version, "0.1.0");
        assert_eq!(handlers[0].effects[0].effect, "Formatter");

        let bogus = ws.write(
            "bogus.kayo",
            "import kayo_fmt::bogus::{Formatter};\npub fn f() -> U8 { 0 }\n",
        );
        let err = load(&bogus).expect_err("unknown virtual kayo_fmt module must fail");
        let msg = err.to_string();
        assert!(
            msg.contains("only provides module `fmt`") && msg.contains("bogus"),
            "unexpected error: {msg}"
        );

        ws.write(
            "kayo-fmt/kayo.toml",
            "[package]\nname = \"kayo-fmt\"\nversion = \"9.9.9\"\nentry = \"fmt.kayo\"\n",
        );
        ws.write(
            "kayo-fmt/fmt.kayo",
            "pub fn ws_fmt_marker() -> U8 { 77 }\n",
        );
        lib(
            &ws,
            "fmt-helper",
            &[(
                "main",
                "import kayo_fmt::fmt::{ws_fmt_marker};\npub fn from_helper() -> U8 { ws_fmt_marker() }\n",
            )],
        );
        let entry = app(
            &ws,
            "kayo-fmt = { path = \"../kayo-fmt\" }\nfmt-helper = { path = \"../fmt-helper\" }\n",
            &format!(
                "import kayo_fmt::fmt::{{ws_fmt_marker}};\nimport fmt_helper::main::{{from_helper}};\n{}",
                checked("ws_fmt_marker() == 77 && from_helper() == 77")
            ),
        );
        let prog = load(&entry).expect("workspace kayo_fmt package must be preferred without dual-load");
        let fmt_mods: Vec<_> = prog
            .modules
            .iter()
            .filter(|m| m.id.contains("kayo_fmt"))
            .collect();
        assert_eq!(
            fmt_mods.len(),
            1,
            "kayo_fmt::fmt must be loaded exactly once: {fmt_mods:?}"
        );
        assert_eq!(
            prog.decl_modules
                .package("kayo_fmt")
                .map(|p| p.version.as_str()),
            Some("9.9.9")
        );
    }
}

#[cfg(test)]
mod tests {
    use super::resolve::fixtures::TempWorkspace;
    use super::{
        LoadMode, load_and_elaborate, load_and_elaborate_with_mode, load_program_with_mode,
    };
    use std::collections::BTreeMap;

    fn write_lib(ws: &TempWorkspace, dir: &str, name: &str, modules: &[(&str, &str)]) {
        ws.write(
            &format!("{dir}/kayo.toml"),
            &format!(
                "[package]\nname = \"{name}\"\nversion = \"1.0.0\"\nentry = \"src/main.kayo\"\n"
            ),
        );
        for (module, src) in modules {
            ws.write(&format!("{dir}/src/{module}.kayo"), src);
        }
    }

    #[test]
    fn dev_dep_in_world1_is_refused() {
        let ws = TempWorkspace::new("dev-dep-firewall");
        write_lib(
            &ws,
            "dev-kit",
            "dev-kit",
            &[
                ("main", "pub fn dev_main() -> U8 { 1 }\n"),
                ("kit", "pub fn tool_val() -> U8 { 42 }\n"),
            ],
        );
        write_lib(
            &ws,
            "kayo-ide",
            "kayo-ide",
            &[("ide", "pub fn marker() -> U8 { 7 }\n")],
        );
        ws.write(
            "app/kayo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dev-dependencies]\ndev-kit = { path = \"../dev-kit\" }\n\
             kayo-ide = { path = \"../kayo-ide\" }\n",
        );

        let entry = ws.write(
            "app/src/main.kayo",
            "import dev_kit::kit::{tool_val};\npub fn f() -> U8 { tool_val() }\n",
        );
        let err = load_and_elaborate(&entry).expect_err("world1 must refuse dev-dep import");
        assert_eq!(err.refusal_code(), Some("dev-dep-in-world1"), "{err}");

        ws.write(
            "app/src/helper.kayo",
            "import dev_kit::kit::{tool_val};\npub fn h() -> U8 { tool_val() }\n",
        );
        let entry = ws.write(
            "app/src/main.kayo",
            "import helper::{h};\npub fn f() -> U8 { h() }\n",
        );
        let err =
            load_and_elaborate(&entry).expect_err("world1 must refuse transitive dev-dep import");
        assert_eq!(err.refusal_code(), Some("dev-dep-in-world1"), "{err}");

        let entry = ws.write(
            "app/src/main.kayo",
            "import kayo_ide::ide::{marker};\npub fn f() -> U8 { marker() }\n",
        );
        let err = load_and_elaborate(&entry)
            .expect_err("world1 must refuse kayo-ide declared in [dev-dependencies]");
        assert_eq!(err.refusal_code(), Some("dev-dep-in-world1"), "{err}");

        write_lib(
            &ws,
            "dep-dev",
            "dep-dev",
            &[("x", "pub fn dv() -> U8 { 9 }\n")],
        );
        ws.write(
            "core-dep/kayo.toml",
            "[package]\nname = \"core-dep\"\nversion = \"1.0.0\"\nentry = \"src/main.kayo\"\n\n\
             [dev-dependencies]\ndep-dev = { path = \"../dep-dev\" }\n",
        );
        ws.write(
            "core-dep/src/main.kayo",
            "import dep_dev::x::{dv};\npub fn from_dep() -> U8 { dv() }\n",
        );
        ws.write(
            "app/kayo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dependencies]\ncore-dep = { path = \"../core-dep\" }\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        );
        let tool = ws.write(
            "app/tools/ide.kayo",
            "import core_dep::main::{from_dep};\npub fn t() -> U8 { from_dep() }\n",
        );
        let err = load_and_elaborate_with_mode(&tool, &BTreeMap::new(), LoadMode::Tool)
            .expect_err("dependency's own [dev-dependencies] must be refused even in Tool mode");
        assert_eq!(err.refusal_code(), Some("dev-dep-in-world1"), "{err}");
    }

    #[test]
    fn tool_mode_imports_dev_deps_and_crate_without_dual_loading() {
        let ws = TempWorkspace::new("tool-crate-import");
        write_lib(
            &ws,
            "core-dep",
            "core-dep",
            &[
                ("main", "pub fn core_main() -> U8 { 0 }\n"),
                ("lib", "pub fn core_val() -> U8 { 5 }\n"),
            ],
        );
        write_lib(
            &ws,
            "dev-kit",
            "dev-kit",
            &[
                ("main", "pub fn dev_main() -> U8 { 0 }\n"),
                ("kit", "pub fn dev_val() -> U8 { 40 }\n"),
            ],
        );
        ws.write(
            "app/kayo.toml",
            "[package]\nname = \"my-app\"\nversion = \"0.2.0\"\nentry = \"src/main.kayo\"\n\n\
             [dependencies]\ncore-dep = { path = \"../core-dep\" }\n\n\
             [dev-dependencies]\ndev-kit = { path = \"../dev-kit\" }\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        );
        ws.write(
            "app/src/helper.kayo",
            "pub fn helper_val() -> U8 { 10 }\n",
        );
        ws.write(
            "app/src/main.kayo",
            "import helper::{helper_val};\n\
             import core_dep::lib::{core_val};\n\
             pub fn entry_val() -> U8 { helper_val() + core_val() }\n\
             pub fn entry_extra() -> U8 { 2 }\n",
        );
        let tool_entry = ws.write(
            "app/tools/ide.kayo",
            "import crate::{entry_val};\n\
             import crate::main::{entry_extra};\n\
             import crate::helper::{helper_val};\n\
             import dev_kit::kit::{dev_val};\n\
             const CHECKED: U8 = if entry_val() == 15 && entry_extra() == 2 && helper_val() == 10 && dev_val() == 40 { 1 } else { undef(\"check_failed\") };\n\
             pub fn run_tool() -> U8 { entry_val() + entry_extra() + helper_val() + dev_val() }\n",
        );

        let (program, _) =
            load_and_elaborate_with_mode(&tool_entry, &BTreeMap::new(), LoadMode::Tool)
                .expect("tool entry loads crate:: and dev-dependencies");

        let module_ids: Vec<&str> = program.modules.iter().map(|m| m.id.as_str()).collect();
        assert_eq!(
            module_ids.iter().filter(|&&id| id == "helper").count(),
            1,
            "helper must be loaded exactly once: {module_ids:?}"
        );
        assert_eq!(
            module_ids.iter().filter(|&&id| id == "main").count(),
            1,
            "main must be loaded exactly once: {module_ids:?}"
        );
        assert!(
            module_ids
                .iter()
                .all(|id| !id.starts_with("crate::") && !id.starts_with("my_app::")),
            "crate:: imports must use bare root module IDs: {module_ids:?}"
        );
        let root_pkg = program
            .decl_modules
            .package("")
            .expect("root PackageId must be preserved for tools/ide.kayo");
        assert_eq!(root_pkg.name, "my-app");
        assert_eq!(root_pkg.version, "0.2.0");
        assert_eq!(
            program.decl_modules.package("dev_kit").map(|p| p.name.as_str()),
            Some("dev-kit")
        );

        let loaded_only = load_program_with_mode(&tool_entry, &BTreeMap::new(), LoadMode::Tool)
            .expect("load_program_with_mode works in Tool mode");
        assert_eq!(loaded_only.modules.len(), program.modules.len());
    }

    #[test]
    fn tool_entry_with_same_stem_as_package_entry_does_not_collide() {
        let ws = TempWorkspace::new("tool-same-stem");
        ws.write(
            "app/kayo.toml",
            "[package]\nname = \"stem-app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nmain = \"tools/main.kayo\"\n",
        );
        ws.write("app/src/main.kayo", "pub fn world_val() -> U8 { 11 }\n");
        let tool_entry = ws.write(
            "app/tools/main.kayo",
            "import crate::main::{world_val};\n\
             const CHECKED: U8 = if world_val() == 11 { 1 } else { undef(\"check_failed\") };\n\
             pub fn tool_val() -> U8 { world_val() + 1 }\n",
        );
        let (program, _) =
            load_and_elaborate_with_mode(&tool_entry, &BTreeMap::new(), LoadMode::Tool)
                .expect("tools/main.kayo must not collide with src/main.kayo");
        let ids: Vec<&str> = program.modules.iter().map(|m| m.id.as_str()).collect();
        assert_eq!(ids, vec!["main", "tools/main"]);
    }

    #[test]
    fn crate_helper_and_tool_local_helper_have_distinct_module_ids_and_values() {
        let ws = TempWorkspace::new("distinct-helper-ids");
        ws.write(
            "app/kayo.toml",
            "[package]\nname = \"helper-app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        );
        ws.write("app/src/helper.kayo", "pub fn both() -> U64 { 111 }\n");
        ws.write(
            "app/src/main.kayo",
            "import helper::{both};\npub fn from_main() -> U64 { both() }\n",
        );
        ws.write("app/tools/helper.kayo", "pub fn both() -> U64 { 222 }\n");
        let tool_entry = ws.write(
            "app/tools/ide.kayo",
            "import crate::main::{from_main};\n\
             import helper::{both};\n\
             const CHECK_MAIN: U64 = if from_main() == 111 { 1 } else { undef(\"check_failed\") };\n\
             const CHECK_TOOL: U64 = if both() == 222 { 1 } else { undef(\"check_failed\") };\n\
             pub fn main_val() -> U64 { from_main() }\n\
             pub fn tool_val() -> U64 { both() }\n",
        );

        let (program, _core) =
            load_and_elaborate_with_mode(&tool_entry, &BTreeMap::new(), LoadMode::Tool)
                .expect("tools/ide.kayo must keep src/helper (111) and tools/helper (222) distinct");
        let ids: Vec<&str> = program.modules.iter().map(|m| m.id.as_str()).collect();
        assert!(ids.contains(&"helper"), "src/helper must keep id `helper`: {ids:?}");
        assert!(
            ids.contains(&"tools/helper"),
            "tools/helper must have distinct id `tools/helper`: {ids:?}"
        );
    }

    #[test]
    fn root_dev_dep_does_not_override_world1_dependency_virtual_pkg() {
        let ws = TempWorkspace::new("dev-dep-virtual-isolation");
        ws.write(
            "fake-dap/kayo.toml",
            "[package]\nname = \"kayo-dap\"\nversion = \"9.9.9\"\nentry = \"src/dap.kayo\"\n",
        );
        ws.write(
            "fake-dap/src/dap.kayo",
            "pub struct DapLocal { name: Str, value: Str, ty: Option<Str>, presentation: Option<Str> }\n\
             pub fn all_locals_named(xs: List<DapLocal>) -> Bool { false }\n",
        );
        ws.write(
            "lib/kayo.toml",
            "[package]\nname = \"w1-lib\"\nversion = \"0.1.0\"\nentry = \"src/m.kayo\"\n",
        );
        ws.write(
            "lib/src/m.kayo",
            "import kayo_dap::dap::{DapLocal, all_locals_named};\n\
             pub fn go(x: U64) -> Bool {\n\
                 all_locals_named([new DapLocal { name: \"v\", value: \"1\", ty: Option::None, presentation: Option::None }])\n\
             }\n",
        );
        ws.write(
            "app/kayo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dependencies]\nw1-lib = { path = \"../lib\" }\n\n\
             [dev-dependencies]\nkayo-dap = { path = \"../fake-dap\" }\n\n\
             [tools]\nt = \"tools/t.kayo\"\n",
        );
        let main_entry = ws.write(
            "app/src/main.kayo",
            "import w1_lib::m::{go};\n\
             const W1_ASSERT_TRUE: U64 = if go(1) { 1 } else { undef(\"check_failed\") };\n\
             pub fn entry_go(x: U64) -> Bool { go(x) }\n",
        );
        let tool_entry = ws.write(
            "app/tools/t.kayo",
            "import crate::main::{entry_go};\n\
             import kayo_dap::dap::{DapLocal, all_locals_named};\n\
             const TOOL_W1_ASSERT_TRUE: U64 = if entry_go(1) { 1 } else { undef(\"check_failed\") };\n\
             const TOOL_DEV_ASSERT_FALSE: U64 = if !all_locals_named([new DapLocal { name: \"v\", value: \"1\", ty: Option::None, presentation: Option::None }]) { 1 } else { undef(\"check_failed\") };\n\
             pub fn check_both() -> Bool { entry_go(1) }\n",
        );

        load_and_elaborate_with_mode(&main_entry, &BTreeMap::new(), LoadMode::World1)
            .expect("World-1 load evaluates embedded kayo_dap to true");
        load_and_elaborate_with_mode(&tool_entry, &BTreeMap::new(), LoadMode::Tool)
            .expect("Tool load keeps World-1 dep on embedded kayo_dap (true) while tool sees root dev-dep (false)");
    }
}
