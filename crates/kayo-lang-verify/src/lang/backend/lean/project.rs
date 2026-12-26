//! Layout and incremental writes for the modular Lean package. Shared
//! types and their instances precede the original source import graph.

use super::layout::{External, ExternalModule, GENERATED, LeanLayout, SpecRoot};
use super::names::{self, Binders, Declared, Emitted, ImportedNames};
use super::{
    BackendOutput, CoreProgram, EmittedFile, LangError, LeanBackend, LeanProfile, LeanUnsupported,
    check_lean_support, emit_lean_test_main,
    emit_world, expr::lean_str_lit, prelude,
};
use crate::lang::core_ir::DeclNamespace as Ns;
use std::collections::{BTreeMap, BTreeSet};
use std::{fmt::Write as _, fs, path::Path};

/// Required Lean toolchain for generated packages.
pub const TOOLCHAIN: &str = "leanprover/lean4:v4.37.0";

pub(super) fn backend_error(e: &impl ToString) -> LangError {
    LangError::Backend {
        backend: "lean",
        detail: e.to_string(),
    }
}

fn module_name(raw: &str) -> String {
    let mut name = String::new();
    for word in raw.split(|c: char| !c.is_ascii_alphanumeric()) {
        if !word.is_empty() {
            name.push_str(&word[..1].to_ascii_uppercase());
            name.push_str(&word[1..]);
        }
    }
    if !name.starts_with(|c: char| c.is_ascii_uppercase()) {
        name.insert_str(0, "Source");
    }
    name
}

#[derive(Default)]
pub(super) struct TypeParts {
    pub decls: String,
    pub cmp: String,
    pub canon: String,
}

fn family(name: &str) -> [String; 4] {
    ["", "Decls", "Cmp", "Canon"].map(|suffix| format!("{name}{suffix}"))
}

fn reserve_family(used: &mut BTreeSet<String>, id: &str) -> String {
    let base = module_name(id);
    let mut name = base.clone();
    let mut n = 1;
    while family(&name).iter().any(|member| used.contains(member)) {
        n += 1;
        name = format!("{base}{n}");
    }
    used.extend(family(&name));
    name
}

const TYPE_PARTS: [&str; 3] = ["Decls", "Cmp", "Canon"];

#[derive(Default)]
pub(super) struct Project<'l> {
    pub shared: String,
    /// Layout of a modular project.
    layout: Option<&'l LeanLayout>,
    /// Names below the library root of the modules that the project declares.
    names: BTreeMap<String, String>,
    /// Imported modules that the shared declarations refer to.
    shared_imports: BTreeSet<String>,
    owners: crate::lang::core_ir::DeclModules,
    parts: BTreeMap<String, TypeParts>,
    pub equations: BTreeMap<String, BTreeSet<names::Equation>>,
    files: BTreeMap<String, String>,
    main: String,
    emitted: Emitted,
    imported: ImportedNames,
}
impl<'l> Project<'l> {
    pub fn is_modular(&self) -> bool {
        self.layout.is_some()
    }

    /// The imported package and module that hold the loader module `id`.
    fn external(&self, id: &str) -> Option<(&'l External, &'l ExternalModule)> {
        let (external, module) = self.layout?.external(id)?;
        Some((external, module?))
    }

    /// Imported module that declares `name`.
    pub fn imported_owner(&self, ns: Ns, name: &str) -> Option<&str> {
        let id = self.owners.get(ns, name)?;
        self.external(id).map(|_| id.as_str())
    }

    /// Import the modules `ids` into the modules of the shared declarations.
    pub fn import_shared(&mut self, ids: impl IntoIterator<Item = String>) {
        let imported: Vec<_> = ids
            .into_iter()
            .filter(|id| self.external(id).is_some())
            .collect();
        self.shared_imports.extend(imported);
    }

    /// Output for a declaration that the project shares between its modules.
    pub fn shared_or_imported(&mut self, ns: Ns, name: &str) -> &mut String {
        match self.imported_owner(ns, name).map(str::to_owned) {
            Some(id) => self.files.entry(id).or_default(),
            None => &mut self.shared,
        }
    }

    /// Text emitted for the declarations of imported modules, by module.
    pub fn imported_text(&self) -> impl Iterator<Item = (&str, &str)> {
        let files = self.files.iter();
        let parts = self
            .parts
            .iter()
            .flat_map(|(id, p)| [(id, &p.decls), (id, &p.cmp), (id, &p.canon)]);
        files
            .chain(parts)
            .filter(|(id, _)| self.external(id).is_some())
            .map(|(id, text)| (id.as_str(), text.as_str()))
    }

    /// Record the origins of the identifiers of the emitted text `text`. See [`Emitted::record`].
    pub fn record(&mut self, text: &Declared, ns: Ns, name: &str, roles: names::Roles) {
        self.emitted.record(text, &(ns, name.to_owned()), "", roles);
    }

    /// [`Self::record`] for the function `name`, which can be an operation of a mapping.
    pub fn record_function(
        &mut self,
        core: &CoreProgram,
        text: &Declared,
        name: &str,
        roles: names::Roles,
    ) {
        for operation in ["_decode", "_encode"] {
            let mapping = name.strip_suffix(operation);
            if let Some(mapping) = core.mappings.iter().find(|m| Some(m.name.as_str()) == mapping) {
                let key = (Ns::Mapping, mapping.name.clone());
                self.emitted.record(text, &key, operation, roles);
                return;
            }
        }
        self.record(text, Ns::Value, name, roles);
    }

    pub fn record_fixed(&mut self, text: &str) {
        self.emitted.record_fixed(text);
    }

    pub const fn emitted(&self) -> &Emitted {
        &self.emitted
    }

    pub fn into_emitted(self) -> Emitted {
        self.emitted
    }

    pub fn has_types(&self, id: &str) -> bool {
        self.parts.contains_key(id)
    }

    /// The modules that an importing package can refer to.
    pub fn exported_modules(&self) -> BTreeMap<String, ExternalModule> {
        self.names
            .iter()
            .map(|(id, name)| {
                let module = ExternalModule {
                    name: name.clone(),
                    types: self.has_types(id),
                };
                (id.clone(), module)
            })
            .collect()
    }

    pub fn source(&mut self, ns: Ns, name: &str) -> &mut String {
        if !self.is_modular() {
            return &mut self.shared;
        }
        let id = self.owners.get(ns, name).unwrap_or(&self.main);
        self.files.entry(id.clone()).or_default()
    }

    pub fn type_targets(&mut self, owner: Option<&str>) -> &mut TypeParts {
        let id = owner
            .filter(|id| self.names.contains_key(*id) || self.external(id).is_some())
            .unwrap_or("");
        self.parts.entry(id.to_owned()).or_default()
    }

    pub fn flush_shared_types(&mut self) {
        if !self.is_modular()
            && let Some(parts) = self.parts.remove("")
        {
            self.shared.push_str(&parts.decls);
            self.shared.push_str(&parts.cmp);
            self.shared.push_str(&parts.canon);
        }
    }

    fn new(core: &CoreProgram, layout: &'l LeanLayout) -> Result<Self, LangError> {
        let mut project = Self {
            layout: Some(layout),
            owners: core.decl_modules.clone(),
            main: core
                .modules
                .last()
                .map_or_else(|| "main".to_owned(), |m| m.id.clone()),
            ..Self::default()
        };
        let mut used = BTreeSet::from(family("Types"));
        for id in core
            .modules
            .iter()
            .map(|m| &m.id)
            .chain(std::iter::once(&project.main))
        {
            if project.names.contains_key(id) || project.external(id).is_some() {
                continue;
            }
            if let Some((external, None)) = layout.external(id) {
                return Err(backend_error(&format!(
                    "the entry of the package imported as `{}` does not reach the module `{id}`",
                    external.root.module()
                )));
            }
            project
                .names
                .insert(id.clone(), reserve_family(&mut used, id));
        }
        Ok(project)
    }

    /// Lower `core` under `layout`.
    ///
    /// # Errors
    /// Fails for an unsupported program and for a declaration that an imported package lacks.
    pub fn emit(core: &CoreProgram, layout: &'l LeanLayout) -> Result<Self, LangError> {
        let mut project = Self::new(core, layout)?;
        let support =
            check_lean_support(core, LeanProfile::Exec).map_err(LeanUnsupported::into_error)?;
        project.equations = layout.selected_equations(core, &support.planned.fuel)?;
        emit_world(&mut project, core, &support)?;
        emit_lean_test_main(
            project.files.entry(project.main.clone()).or_default(),
            core,
            &support.types,
        );
        let imported = layout.check(core, &project)?;
        project.qualify(core, &imported)?;
        project.imported = imported;
        Ok(project)
    }

    /// Replace the references to imported declarations by the names in their libraries.
    fn qualify(&mut self, core: &CoreProgram, imported: &ImportedNames) -> Result<(), LangError> {
        let layout = self.layout;
        let own = |id: &str| layout.is_none_or(|layout| layout.external(id).is_none());
        let parts = self.parts.iter_mut().filter(|(id, _)| own(id));
        let files = self.files.iter_mut().filter(|(id, _)| own(id));
        let texts = std::iter::once(&mut self.shared)
            .chain(parts.flat_map(|(_, p)| [&mut p.decls, &mut p.cmp, &mut p.canon]))
            .chain(files.map(|(_, text)| text));
        let binders = Binders::new(core);
        for text in texts {
            if let Some(name) = imported.redeclared(&names::declared(text).idents) {
                return Err(names::clash(name));
            }
            *text = imported
                .qualify(text, &binders)
                .map_err(|name| names::clash(&name))?;
        }
        Ok(())
    }
}

pub(crate) fn options() -> &'static str {
    prelude::OPTIONS
        .split_once("set_option maxHeartbeats")
        .map_or(prelude::OPTIONS, |(opts, _)| opts)
}

struct Module<'a> {
    name: String,
    public_imports: Vec<String>,
    opens: String,
    body: &'a str,
    expose: bool,
}

fn reduced_imports<'a>(
    graph: &BTreeMap<&'a str, &'a [String]>,
    direct: &'a [String],
) -> Vec<&'a str> {
    let mut indirect = BTreeSet::new();
    let mut pending: Vec<_> = direct.iter().map(String::as_str).collect();
    while let Some(name) = pending.pop() {
        if let Some(deps) = graph.get(name) {
            for dep in *deps {
                if indirect.insert(dep.as_str()) {
                    pending.push(dep);
                }
            }
        }
    }
    direct
        .iter()
        .map(String::as_str)
        .filter(|name| indirect.insert(name))
        .collect()
}

/// Only generated public edges participate. External libraries are opaque leaves.
struct Library<'a> {
    root: &'a SpecRoot,
    modules: Vec<Module<'a>>,
}

impl<'a> Library<'a> {
    fn import(&self, name: &str) -> String {
        format!("{}.{name}", self.root.module())
    }

    fn add(
        &mut self,
        name: &str,
        imports: Vec<String>,
        opens: String,
        body: &'a str,
        expose: bool,
    ) {
        self.modules.push(Module {
            name: self.import(name),
            public_imports: imports,
            opens,
            body,
            expose,
        });
    }

    fn render(&self) -> Vec<EmittedFile> {
        let graph = self
            .modules
            .iter()
            .map(|m| (m.name.as_str(), m.public_imports.as_slice()))
            .collect();
        let ns = self.root.namespace();
        self.modules
            .iter()
            .map(|m| {
                let mut contents = String::with_capacity(m.body.len() + 256);
                contents.push_str("module\n");
                for dep in reduced_imports(&graph, &m.public_imports) {
                    let _ = writeln!(contents, "public import {dep}");
                }
                if !m.body.is_empty() {
                    let attr = if m.expose { "@[expose] " } else { "" };
                    let _ = writeln!(
                        contents,
                        "\n{attr}public section\n{}\nnamespace {ns}\n{}{}\nend {ns}",
                        options(),
                        m.opens,
                        m.body
                    );
                }
                EmittedFile {
                    path: format!("{}.lean", m.name.replace('.', "/")),
                    contents,
                }
            })
            .collect()
    }
}

/// `open` commands for the namespaces of imported packages.
fn open_commands<'a>(externals: impl Iterator<Item = &'a External>) -> String {
    let namespaces: BTreeSet<_> = externals.map(|external| external.root.namespace()).collect();
    namespaces.iter().fold(String::new(), |mut out, ns| {
        let _ = writeln!(out, "open {ns}");
        out
    })
}

impl Project<'_> {
    fn owner(&self, id: &str) -> &str {
        if id.is_empty() { "Types" } else { &self.names[id] }
    }

    /// Imports of the `suffix` type parts of the modules `ids`, and the packages they are from.
    fn type_imports<'a>(
        &self,
        library: &Library<'_>,
        suffix: &str,
        ids: impl Iterator<Item = &'a str>,
    ) -> (Vec<String>, String) {
        let mut out = Vec::new();
        let mut packages = Vec::new();
        for id in ids {
            if let Some((external, module)) = self.external(id) {
                let parts = [
                    (external.shared_types, "Types"),
                    (module.types, module.name.as_str()),
                ];
                for (_, name) in parts.into_iter().filter(|(present, _)| *present) {
                    out.push(format!("{}.{name}{suffix}", external.root.module()));
                    packages.push(external);
                }
            } else if self.parts.contains_key(id) {
                out.push(library.import(&format!("{}{suffix}", self.owner(id))));
            }
        }
        (out, open_commands(packages.into_iter()))
    }

    fn module_import(&self, library: &Library<'_>, id: &str) -> String {
        self.external(id).map_or_else(
            || library.import(self.owner(id)),
            |(external, module)| {
                format!("{}.{}", external.root.module(), module.name)
            },
        )
    }

    /// The root module and every module below it.
    pub fn sources(&self, core: &CoreProgram) -> Vec<EmittedFile> {
        let inline = LeanLayout::default();
        let root = self.layout.unwrap_or(&inline).root();
        let mut library = Library {
            root,
            modules: Vec::new(),
        };
        let mut facade = vec![library.import("Types")];
        let mut reachable = BTreeMap::<&str, BTreeSet<&str>>::new();
        reachable.insert("", self.shared_imports.iter().map(String::as_str).collect());
        for m in &core.modules {
            let mut deps = BTreeSet::from([""]);
            for dep in &m.imports {
                deps.insert(dep.as_str());
                if let Some(transitive) = reachable.get(dep.as_str()) {
                    deps.extend(transitive.iter().copied());
                }
            }
            reachable.insert(&m.id, deps);
        }
        let reached = |id: &str| reachable.get(id).into_iter().flatten().copied();
        let opens = |id: &str| {
            open_commands(reached(id).filter_map(|dep| Some(self.external(dep)?.0)))
        };

        for (id, parts) in &self.parts {
            if self.external(id).is_some() {
                continue;
            }
            let name = self.owner(id);
            for (suffix, body) in TYPE_PARTS.into_iter().zip([&parts.decls, &parts.cmp, &parts.canon])
            {
                let mut imports = if suffix == "Decls" {
                    vec!["KayoPrelude".to_owned()]
                } else {
                    vec![library.import(&format!("{name}Decls"))]
                };
                let (deps, opens) = self.type_imports(&library, suffix, reached(id));
                imports.extend(deps);
                library.add(&format!("{name}{suffix}"), imports, opens, body, true);
            }
        }
        let own_parts = |library: &Library<'_>, id: &str| {
            TYPE_PARTS
                .iter()
                .filter(|_| self.parts.contains_key(id))
                .map(|suffix| library.import(&format!("{}{suffix}", self.owner(id))))
                .collect::<Vec<_>>()
        };
        let mut shared = vec!["KayoPrelude".to_owned()];
        shared.extend(own_parts(&library, ""));
        for id in &self.shared_imports {
            shared.push(self.module_import(&library, id));
        }
        library.add("Types", shared, opens(""), &self.shared, true);
        for (id, name) in &self.names {
            let mut imports = own_parts(&library, id);
            let body = self.files.get(id).map_or("", String::as_str);
            let deps = core
                .modules
                .iter()
                .find(|m| &m.id == id)
                .map_or(&[][..], |m| &m.imports[..]);
            if imports.is_empty() || !body.is_empty() || !deps.is_empty() {
                imports.push(library.import("Types"));
            }
            for dep in deps {
                if self.names.contains_key(dep) || self.external(dep).is_some() {
                    imports.push(self.module_import(&library, dep));
                }
            }
            let expose = !core
                .grammars
                .iter()
                .any(|g| self.owners.get(Ns::Grammar, &g.name) == Some(id))
                && !core
                    .pub_decls
                    .iter()
                    .any(|(ns, n)| self.owners.get(*ns, n) == Some(id));
            library.add(name, imports, opens(id), body, expose);
            facade.push(library.import(name));
        }
        library.modules.push(Module {
            name: root.module().to_owned(),
            public_imports: facade,
            opens: String::new(),
            body: "",
            expose: false,
        });
        library.render()
    }
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ProofMap {
    namespace: String,
    proof: Vec<LawProofAlias>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct LawProofAlias {
    law: String,
    module: String,
    theorem: String,
}

fn qualified(name: &str) -> bool {
    name.split('.').all(|part| {
        part.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && part
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '\''))
            && super::lean_ident(part) == part
    })
}

fn generated_manifest(output: &BackendOutput, root: &SpecRoot) -> String {
    output
        .files
        .iter()
        .map(|f| &f.path)
        .filter(|p| is_generated_module(root, p))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .fold(String::new(), |mut text, path| {
            let _ = writeln!(text, "{path}");
            text
        })
}

fn law_alias_file(
    core: &CoreProgram,
    root: &SpecRoot,
    path: &Path,
) -> Result<EmittedFile, LangError> {
    let source = fs::read_to_string(path).map_err(|e| backend_error(&e))?;
    let mapping = toml::from_str(&source).map_err(|e| backend_error(&e))?;
    emit_law_aliases(core, root, mapping)
}

fn emit_law_aliases(
    core: &CoreProgram,
    root: &SpecRoot,
    mapping: ProofMap,
) -> Result<EmittedFile, LangError> {
    let ns = mapping.namespace;
    let generated = |name: &str| name.split('.').next() == Some(root.module());
    if !qualified(&ns) || generated(&ns) || ns.split('.').next() == Some("KayoSpec") {
        return Err(backend_error(&"invalid proof namespace"));
    }
    let mut imports = BTreeSet::from([format!("{}.Main", root.module())]);
    let mut proofs = BTreeMap::new();
    for alias in mapping.proof {
        let leaf = format!("law_{}", alias.law);
        if !core.laws.iter().any(|l| l.name == alias.law)
            || !qualified(&leaf)
            || !qualified(&alias.module)
            || !qualified(&alias.theorem)
            || generated(&alias.module)
            || alias.module == format!("{ns}.LawAliases")
            || alias.theorem == format!("{ns}.{leaf}")
            || alias.theorem == leaf
            || proofs.insert(leaf, alias.theorem).is_some()
        {
            return Err(backend_error(&format!(
                "invalid or duplicate law alias for {}",
                alias.law
            )));
        }
        imports.insert(alias.module);
    }
    let mut out = String::new();
    for module in imports {
        let _ = writeln!(out, "import {module}");
    }
    let _ = writeln!(out, "\nnamespace {ns}");
    for (leaf, theorem) in proofs {
        let _ = writeln!(
            out,
            "\ntheorem {leaf} :\n    {}.{leaf} :=\n  {theorem}",
            root.namespace()
        );
    }
    let _ = writeln!(out, "\nend {ns}");
    Ok(EmittedFile {
        path: format!("{}/LawAliases.lean", ns.replace('.', "/")),
        contents: out,
    })
}

/// Whether `path` is a module directly below the library root `root`.
fn is_generated_module(root: &SpecRoot, path: &str) -> bool {
    path.strip_prefix(root.module())
        .and_then(|rest| rest.strip_prefix('/')?.strip_suffix(".lean"))
        .is_some_and(|name| !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric()))
}

/// Generated library of a program, with the Lean names of the declarations of the program.
#[derive(Debug)]
pub struct GeneratedLibrary {
    /// Emitted modules.
    pub output: BackendOutput,
    namespace: String,
    imported: ImportedNames,
}

impl GeneratedLibrary {
    /// Qualified Lean name of the declaration that this backend emits as `name`: in the library
    /// that owns it when the program imports it, and in this library otherwise.
    #[must_use]
    pub fn qualified_name(&self, name: &str) -> String {
        self.imported
            .target(name)
            .unwrap_or_else(|| format!("{}.{name}", self.namespace))
    }
}

impl LeanBackend {
    /// Construct a pinned Lake package using the local prelude.
    ///
    /// # Errors
    /// Returns an error if the dependency cannot be resolved.
    pub fn emit_modular(
        core: &CoreProgram,
        prelude_path: &Path,
    ) -> Result<BackendOutput, LangError> {
        Self::emit_package(core, &SpecRoot::default(), prelude_path)
    }

    /// Construct a pinned Lake package whose library `root` contains every dependency.
    ///
    /// # Errors
    /// Returns an error if the dependency cannot be resolved.
    pub fn emit_package(
        core: &CoreProgram,
        root: &SpecRoot,
        prelude_path: &Path,
    ) -> Result<BackendOutput, LangError> {
        let path = prelude_path.canonicalize().map_err(|e| backend_error(&e))?;
        let dep = lean_str_lit(
            path.to_str()
                .ok_or_else(|| backend_error(&"non-UTF8 prelude path"))?,
        );
        let mut files = vec![
            EmittedFile {
                path: "lean-toolchain".to_owned(),
                contents: format!("{TOOLCHAIN}\n"),
            },
            EmittedFile {
                path: "lakefile.lean".to_owned(),
                contents: format!(
                    r#"import Lake
open Lake DSL
package «kayo-spec»
require «kayo-prelude» from {dep}

@[default_target] lean_lib {root} where
  roots := match get_config? sources with
    | some s => (s.splitOn ",").toArray.map String.toName
    | none => #[`{root}]
  leanOptions := if (get_config? heartbeats).isSome then #[⟨`profiler, true⟩, ⟨`Elab.async, false⟩] else #[]
"#,
                    root = root.module()
                ),
            },
        ];
        files.extend(Self::emit_library(core, &LeanLayout::inline(root.clone()))?.files);
        Ok(BackendOutput { files })
    }

    /// Construct the generated library of an existing Lake package.
    ///
    /// # Errors
    /// Fails for an unsupported program and for a declaration that an imported package lacks.
    pub fn emit_library(
        core: &CoreProgram,
        layout: &LeanLayout,
    ) -> Result<BackendOutput, LangError> {
        Ok(Self::generate_library(core, layout)?.output)
    }

    /// [`Self::emit_library`] with the names of its declarations.
    ///
    /// # Errors
    /// Fails for an unsupported program and for a declaration that an imported package lacks.
    pub fn generate_library(
        core: &CoreProgram,
        layout: &LeanLayout,
    ) -> Result<GeneratedLibrary, LangError> {
        let project = Project::emit(core, layout)?;
        Ok(GeneratedLibrary {
            output: BackendOutput {
                files: project.sources(core),
            },
            namespace: layout.root().namespace(),
            imported: project.imported,
        })
    }

    /// Write only changed sources, preserving Lake artifacts and user proofs.
    ///
    /// # Errors
    /// Returns generation and filesystem errors.
    pub fn write_modular_project(
        core: &CoreProgram,
        out_dir: &Path,
        prelude_path: &Path,
    ) -> Result<usize, LangError> {
        Self::write_package(core, &SpecRoot::default(), out_dir, prelude_path)
    }

    /// Write a Lake package whose library is `root`. See [`Self::write_modular_project`].
    ///
    /// # Errors
    /// Returns generation and filesystem errors.
    pub fn write_package(
        core: &CoreProgram,
        root: &SpecRoot,
        out_dir: &Path,
        prelude_path: &Path,
    ) -> Result<usize, LangError> {
        let output = Self::emit_package(core, root, prelude_path)?;
        Self::write_with_aliases(core, root, output, out_dir)
    }

    /// Write the generated library `root` of the existing Lake package `dir`, which imports the
    /// Kayo dependencies whose Lean packages the Lake configuration of `dir` requires.
    ///
    /// # Errors
    /// Returns layout, generation and filesystem errors.
    pub fn write_library(
        core: &CoreProgram,
        root: SpecRoot,
        dir: &Path,
    ) -> Result<usize, LangError> {
        let layout = LeanLayout::for_package(core, root, dir)?;
        let output = Self::emit_library(core, &layout)?;
        Self::write_with_aliases(core, layout.root(), output, dir)
    }

    /// Compare generated Lean, aliases and the ownership manifest without writing to the checkout.
    ///
    /// # Errors
    /// Fails on generation errors, missing files and stale contents.
    pub fn check_library(core: &CoreProgram, root: SpecRoot, dir: &Path) -> Result<(), LangError> {
        let layout = LeanLayout::for_package(core, root, dir)?;
        let root = layout.root();
        let mut output = Self::emit_library(core, &layout)?;
        let aliases = dir.join("law-proofs.toml");
        if aliases.try_exists().map_err(|e| backend_error(&e))? {
            output.files.push(law_alias_file(core, root, &aliases)?);
        }
        output.files.push(EmittedFile {
            path: format!("{}/{GENERATED}", root.module()),
            contents: generated_manifest(&output, root),
        });
        for file in output.files {
            let path = dir.join(file.path);
            if fs::read(&path).map_err(|e| backend_error(&format!("{}: {e}", path.display())))?
                != file.contents.as_bytes()
            {
                return Err(backend_error(&format!(
                    "stale generated file {}",
                    path.display()
                )));
            }
        }
        Ok(())
    }

    fn write_with_aliases(
        core: &CoreProgram,
        root: &SpecRoot,
        mut output: BackendOutput,
        out_dir: &Path,
    ) -> Result<usize, LangError> {
        if let Some(path) = kayo_process::env_config::lean_law_aliases() {
            output
                .files
                .push(law_alias_file(core, root, path.as_ref())?);
        }
        Self::write_project(output, root, out_dir)
    }

    pub(super) fn write_project(
        output: BackendOutput,
        root: &SpecRoot,
        out_dir: &Path,
    ) -> Result<usize, LangError> {
        let mut changed = 0;
        let manifest = out_dir.join(root.module()).join(GENERATED);
        let new = generated_manifest(&output, root);
        let generated: BTreeSet<_> = new.lines().collect();
        for file in output.files {
            let path = out_dir.join(file.path);
            if fs::read(&path).is_ok_and(|b| b == file.contents.as_bytes()) {
                continue;
            }
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).map_err(|e| backend_error(&e))?;
            }
            fs::write(path, file.contents).map_err(|e| backend_error(&e))?;
            changed += 1;
        }
        let old = match fs::read_to_string(&manifest) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
            Err(e) => return Err(backend_error(&e)),
        };
        for path in old.lines() {
            if !generated.contains(path) && is_generated_module(root, path) {
                match fs::remove_file(out_dir.join(path)) {
                    Ok(()) => changed += 1,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                    Err(e) => return Err(backend_error(&e)),
                }
            }
        }
        if new != old {
            fs::write(manifest, new).map_err(|e| backend_error(&e))?;
        }
        Ok(changed)
    }
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "test fixtures assert expected success directly")]
mod tests {
    use super::*;
    use crate::lang::load_and_elaborate_with_overrides;
    use std::path::PathBuf;

    #[test]
    fn public_reduction_preserves_instance_diamonds_order_and_external_leaves() {
        let deps = |names: &[&str]| names.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>();
        let decls = deps(&["KayoPrelude", "Other.Types"]);
        let cmp = deps(&["Spec.Decls", "Other.Cmp"]);
        let canon = deps(&["Spec.Decls", "Other.Canon"]);
        let owner = deps(&["Spec.Decls", "Spec.Cmp", "Spec.Canon"]);
        let graph = BTreeMap::from([
            ("Spec.Decls", decls.as_slice()),
            ("Spec.Cmp", cmp.as_slice()),
            ("Spec.Canon", canon.as_slice()),
            ("Spec.Owner", owner.as_slice()),
        ]);
        assert_eq!(reduced_imports(&graph, &owner), ["Spec.Cmp", "Spec.Canon"]);
        let direct = deps(&[
            "KayoPrelude",
            "Other.Main",
            "Spec.Canon",
            "Spec.Owner",
            "Spec.Cmp",
            "Other.Types",
            "Other.Main",
            "Other.Unknown",
        ]);
        assert_eq!(
            reduced_imports(&graph, &direct),
            ["Other.Main", "Spec.Owner", "Other.Unknown"]
        );
    }

    #[test]
    fn generated_public_imports_preserve_every_modules_closure() {
        fn closure(graph: &BTreeMap<String, Vec<String>>, name: &str) -> BTreeSet<String> {
            let mut seen = BTreeSet::new();
            let mut pending = vec![name];
            while let Some(next) = pending.pop() {
                if seen.insert(next.to_owned())
                    && let Some(children) = graph.get(next)
                {
                    pending.extend(children.iter().map(String::as_str));
                }
            }
            seen
        }

        for package in ["kore-in-kayo", "kayo-lang"] {
            let dir = root().join("semantics").join(package).join("lean");
            let mut original = BTreeMap::new();
            for path in fs::read_dir(dir.join("Spec"))
                .unwrap()
                .map(|e| e.unwrap().path())
                .chain([dir.join("Spec.lean")])
                .filter(|p| p.extension().is_some_and(|e| e == "lean"))
            {
                let name = path
                    .strip_prefix(&dir)
                    .unwrap()
                    .with_extension("")
                    .to_str()
                    .unwrap()
                    .replace('/', ".");
                let imports = fs::read_to_string(path)
                    .unwrap()
                    .lines()
                    .filter_map(|l| l.strip_prefix("public import ").map(str::to_owned))
                    .collect::<Vec<_>>();
                original.insert(name, imports);
            }
            let graph = original
                .iter()
                .map(|(k, ds)| (k.as_str(), ds.as_slice()))
                .collect();
            let reduced = original
                .iter()
                .map(|(k, ds)| {
                    let kept = reduced_imports(&graph, ds)
                        .into_iter()
                        .map(str::to_owned)
                        .collect();
                    (k.clone(), kept)
                })
                .collect::<BTreeMap<String, Vec<String>>>();
            for (name, deps) in &reduced {
                assert_eq!(closure(&original, name), closure(&reduced, name), "{name}");
                for dep in deps {
                    let reachable = closure(&reduced, dep);
                    assert!(deps.iter().all(|d| d == dep || !reachable.contains(d)));
                }
            }
            assert_eq!(reduced["Spec"], ["Spec.Main"]);
        }
    }

    #[test]
    fn family_reservation_handles_both_collision_orders() {
        for (first, second) in [
            ("ast", "ast_cmp"),
            ("ast_decls", "ast"),
        ] {
            let mut used = BTreeSet::from(family("Types"));
            assert_eq!(reserve_family(&mut used, first), module_name(first));
            assert_eq!(
                reserve_family(&mut used, second),
                format!("{}2", module_name(second))
            );
            assert_eq!(reserve_family(&mut used, "types_canon"), "TypesCanon2");
        }
    }

    #[test]
    fn types_split_by_owner_isolates_leaf_module_type_edits() {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let entry = root.join("semantics/kayo-lang/spec/main.kayo");
        let prelude = root.join("lean/kayo-prelude");
        let check_path = root.join("semantics/kayo-lang/spec/check.kayo");

        let (_, base_core) =
            load_and_elaborate_with_overrides(&entry, &BTreeMap::new()).expect("base spec");
        let base_out = LeanBackend::emit_modular(&base_core, &prelude).expect("emit base");
        let base_map: BTreeMap<&str, &str> = base_out
            .files
            .iter()
            .map(|f| (f.path.as_str(), f.contents.as_str()))
            .collect();

        assert!(base_map["Spec/AstDecls.lean"].contains("inductive KProgram"));
        assert_eq!(
            base_map
                .values()
                .map(|s| s.matches("inductive KProgram").count())
                .sum::<usize>(),
            1
        );
        assert!(!base_map["Spec/Ast.lean"].contains("public import Spec.AstDecls"));
        for suffix in ["Cmp", "Canon"] {
            assert!(
                base_map[format!("Spec/Ast{suffix}.lean").as_str()]
                    .contains("public import Spec.AstDecls")
            );
            assert!(base_map["Spec/Ast.lean"].contains(&format!("public import Spec.Ast{suffix}")));
        }
        assert!(!base_map["Spec/AstDecls.lean"].contains("instance"));
        assert!(!base_map["Spec/AstCmp.lean"].contains("KayoCanon"));
        assert!(!base_map["Spec/AstCanon.lean"].contains("KayoKeyOrd"));
        assert!(
            base_map
                .values()
                .all(|s| !s.contains("maxHeartbeats 8000000\n"))
        );
        assert!(base_map.keys().all(|path| !path.contains("Eqns")));
        let eval = base_map["Spec/EvalBase.lean"];
        assert!(
            eval.find("theorem match_pat_succ ").unwrap()
                < eval.find("theorem match_pat_Wild ").unwrap()
        );
        assert!(!eval.contains("match_pat_return_tag"));
        assert!(!eval.contains("match_pat_zero"));

        let check_src = fs::read_to_string(&check_path).expect("read check.kayo");
        let edited_check = format!("{check_src}\nstruct LocalTypeProbe {{ x: Int }}\n");
        let mut overrides = BTreeMap::new();
        overrides.insert(check_path, edited_check);
        let (_, edited_core) =
            load_and_elaborate_with_overrides(&entry, &overrides).expect("edited spec");
        let edited_out = LeanBackend::emit_modular(&edited_core, &prelude).expect("emit edited");

        let changed_files: BTreeSet<&str> = edited_out
            .files
            .iter()
            .filter(|f| base_map.get(f.path.as_str()) != Some(&f.contents.as_str()))
            .map(|f| f.path.as_str())
            .collect();
        assert_eq!(
            changed_files,
            BTreeSet::from([
                "Spec/CheckDecls.lean",
                "Spec/CheckCmp.lean",
                "Spec/CheckCanon.lean"
            ])
        );
    }

    fn root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    fn ir_package() -> BackendOutput {
        let entry = root().join("semantics/kayo-lang-ir/spec/main.kayo");
        let (_, core) = load_and_elaborate_with_overrides(&entry, &BTreeMap::new()).unwrap();
        LeanBackend::emit_modular(&core, &root().join("lean/kayo-prelude")).unwrap()
    }

    #[test]
    fn ir_counter_needs_the_final_dispatcher_invocation() {
        let out = ir_package();
        let source = |path: &str| {
            out.files
                .iter()
                .find(|f| f.path == path)
                .unwrap()
                .contents
                .as_str()
        };
        let types = source("Spec/Types.lean");
        assert!(types.contains("public import KayoPrelude"));
        assert!(!types.contains("inductive KayoProg"));
        assert!(!types.contains("def defaultFuel"));
        assert!(!types.contains("def irMachineDispatcherFuel"));
        let body = source("Spec/EvalFull.lean");
        let entry = "__kayo_fn_run_machine_loop_fuel irMachineDispatcherFuel m (__kayo_fn_machine_steps_limit )";
        assert!(body.contains(entry));
        for bad in ["4096", "10000"] {
            assert!(!body.replace("irMachineDispatcherFuel", bad).contains(entry));
        }
        assert_eq!(body.matches("theorem machine_limit_exact ").count(), 1);
        assert!(body.contains("theorem machine_limit_one_short"));
        assert!(!body.contains("run_machine_loop_return_tag"));
        assert!(out.files.iter().all(|f| !f.path.contains("Eqns")));
        let unrelated = crate::lang::elaborate_spec(
            "
partial fn run_machine_loop(n: Int) -> Int { run_machine_loop(n) }
fn run_core_machine(n: Int) -> Int { run_machine_loop(n) }
test t { 0 }",
        )
        .unwrap();
        let unrelated = super::super::emit_lean_spec(&unrelated).unwrap();
        assert!(!unrelated.contains("__kayo_fn_run_machine_loop_fuel irMachineDispatcherFuel"));
    }

    #[test]
    fn removes_only_manifest_owned_shards() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let emit = |paths: &[&str]| {
            LeanBackend::write_project(
                BackendOutput {
                    files: paths
                        .iter()
                        .map(|p| EmittedFile {
                            path: p.to_string(),
                            contents: "module\n".into(),
                        })
                        .collect(),
                },
                &SpecRoot::default(),
                dir,
            )
            .unwrap()
        };
        assert_eq!(emit(&["Spec/AstDecls.lean", "Spec/Ast.lean"]), 2);
        fs::write(dir.join("Spec/MyProof.lean"), "example : True := trivial").unwrap();
        assert_eq!(emit(&["Spec/Ast.lean"]), 1);
        assert_eq!(emit(&["Spec/Ast.lean"]), 0);
        assert!(!dir.join("Spec/AstDecls.lean").exists());
        assert!(dir.join("Spec/MyProof.lean").is_file());
    }

    #[test]
    fn law_aliases_are_explicit_and_deterministic() {
        let core = crate::lang::elaborate_spec("law good: 1 == 1; test t { 0 }").unwrap();
        let mapping = |module: &str, theorem: &str| LawProofAlias {
            law: "good".into(),
            module: module.into(),
            theorem: theorem.into(),
        };
        let emit = |proof| {
            emit_law_aliases(
                &core,
                &SpecRoot::default(),
                ProofMap {
                    namespace: "Proofs".into(),
                    proof,
                },
            )
            .map(|file| file.contents)
        };
        let good = || mapping("Proofs.Arithmetic", "Proofs.good");
        assert!(
            emit(vec![good()])
                .unwrap()
                .contains("theorem law_good :\n    KayoSpec.law_good :=\n  Proofs.good")
        );
        assert!(emit(vec![good(), good()]).is_err());
        assert!(emit(vec![mapping("Spec.Main", "Proofs.good")]).is_err());
        assert!(emit(vec![mapping("Proofs.Laws", "Proofs.law_good")]).is_err());
        assert!(emit(vec![mapping("Proofs.Laws", "Proofs.good\nend Proofs")]).is_err());
        assert!(
            emit(vec![LawProofAlias {
                law: "missing".into(),
                ..good()
            }])
            .is_err()
        );
    }

    #[test]
    fn production_equations_require_checked_addition() {
        use crate::lang::backend::symbolic::prelude::prelude_dsl;
        let source = prelude_dsl();
        let valid = |s: &str| {
            s.lines().any(|line| line ==
            r#"BAdd(VInt(0, a), VInt(w2, b)) => Abr(Refused("int-overflow")) @20 if IntGt(IntAdd(a, b), 255)"#)
        };
        assert!(valid(&source));
        let wrapped = source.replace(
            r#"Abr(Refused("int-overflow"))"#,
            "VInt(0, IntEMod(IntAdd(a, b), 256))",
        );
        assert!(!valid(&wrapped));
    }

    fn arithmetic_inventory() -> String {
        use crate::lang::backend::symbolic::prelude::prelude_unit;
        prelude_unit().unwrap().render_reachable(&BTreeSet::from([
            "BAdd".into(),
            "BSub".into(),
            "BMul".into(),
        ]))
    }

    // Generate the required clauses independently from the production equation
    // generator. Match entire rendered sentences, including width, guard and priority.
    fn required_arithmetic() -> BTreeSet<String> {
        use crate::lang::backend::symbolic::{
            kdsl::Unit,
            prelude::{M256, MAX256, prelude_dsl},
        };
        let mut unit = Unit::default();
        let decls = prelude_dsl()
            .lines()
            .filter(|line| line.starts_with("sym "))
            .collect::<Vec<_>>()
            .join("\n");
        unit.feed(&decls).unwrap();
        for (op, hook) in [("BAdd", "IntAdd"), ("BSub", "IntSub"), ("BMul", "IntMul")] {
            let value = format!("{hook}(a, b)");
            for (w, (lo, hi)) in [
                ("0", "255"),
                ("0", "65535"),
                ("0", "4294967295"),
                ("0", "18446744073709551615"),
                ("-9223372036854775808", "9223372036854775807"),
                ("0", MAX256),
            ]
            .into_iter()
            .enumerate()
            {
                for (left, right) in [
                    (w.to_string(), "w2".to_owned()),
                    ("6".to_owned(), w.to_string()),
                ] {
                    let lhs = format!("{op}(VInt({left}, a), VInt({right}, b))");
                    unit.feed(&format!(
                        r#"
{lhs} => VInt({w}, {value}) @20 if BoolAnd(IntGe({value}, {lo}), IntLe({value}, {hi}))
{lhs} => Abr(Refused("int-underflow")) @20 if IntLt({value}, {lo})
{lhs} => Abr(Refused("int-overflow")) @20 if IntGt({value}, {hi})"#
                    ))
                    .unwrap();
                }
            }
            unit.feed(&format!(
                "{op}(VInt(6, a), VInt(6, b)) => VInt(6, {value}) @20"
            ))
            .unwrap();
            for (args, x, y) in [
                ("VU256(a), VU256(b)", "a".to_owned(), "b".to_owned()),
                (
                    "VU256(a), VInt(wb, b)",
                    "a".to_owned(),
                    format!("IntEMod(b, {M256})"),
                ),
                (
                    "VInt(wa, a), VU256(b)",
                    format!("IntEMod(a, {M256})"),
                    "b".to_owned(),
                ),
            ] {
                let v = format!("{hook}({x}, {y})");
                let (ok, bad, limit, code) = if op == "BSub" {
                    ("IntGe", "IntLt", "0", "int-underflow")
                } else {
                    ("IntLe", "IntGt", MAX256, "int-overflow")
                };
                unit.feed(&format!(
                    r#"
{op}({args}) => VU256({v}) @20 if {ok}({v}, {limit})
{op}({args}) => Abr(Refused("{code}")) @20 if {bad}({v}, {limit})"#
                ))
                .unwrap();
            }
        }
        let expected = unit.render_reachable(&BTreeSet::from([
            "BAdd".into(),
            "BSub".into(),
            "BMul".into(),
        ]));
        assert!(expected.contains("LblBAdd{}("));
        expected
            .lines()
            .filter(|l| l.contains("priority{}"))
            .map(str::to_owned)
            .collect()
    }

    #[test]
    fn production_label_is_badd_not_eadd() {
        let source = arithmetic_inventory();
        let required = required_arithmetic();
        let complete = |src: &str| {
            let lines = src.lines().collect::<BTreeSet<_>>();
            required.iter().all(|line| lines.contains(line.as_str()))
        };
        assert!(complete(&source));
        assert!(!complete(&source.replace("LblBAdd", "LblEAdd")));
    }

    #[test]
    fn missing_production_arithmetic_equation_breaks_inventory() {
        let source = arithmetic_inventory();
        let required = required_arithmetic();
        assert_eq!(required.len(), 3 * (6 * 2 * 3 + 1 + 3 * 2));
        let mut inventory = source.lines().map(str::to_owned).collect::<BTreeSet<_>>();
        assert!(required.is_subset(&inventory));
        for missing in &required {
            assert!(inventory.remove(missing));
            assert!(!required.is_subset(&inventory));
            inventory.insert(missing.clone());
        }
    }

    fn logic_closure(entry: &str) -> BTreeSet<String> {
        let mut pending = vec![entry.to_owned()];
        let mut visited = BTreeSet::new();
        while let Some(module) = pending.pop() {
            if !visited.insert(module.clone()) {
                continue;
            }
            let dir = match module.split('.').next().unwrap() {
                "KayoBridge" => "lean/kayo-bridge",
                "KayoPrelude" => "lean/kayo-prelude",
                "IrSpec" => "semantics/kayo-lang-ir/lean",
                "KoreLean" => "kore-in-lean",
                _ => continue,
            };
            let file = root()
                .join(dir)
                .join(module.replace('.', "/"))
                .with_extension("lean");
            let source = fs::read_to_string(file).unwrap();
            for line in source.lines() {
                let line = line
                    .trim_start()
                    .strip_prefix("public ")
                    .unwrap_or(line.trim_start());
                if let Some(m) = line
                    .strip_prefix("import ")
                    .and_then(|s| s.split_whitespace().next())
                {
                    pending.push(m.to_owned());
                }
            }
        }
        visited
    }

    #[test]
    fn bridge_core_cannot_import_the_kore_parser() {
        let dir = root().join("lean/kayo-bridge");
        let checker = fs::read_to_string(dir.join("tools/Check.lean")).unwrap();
        assert!(checker.contains("\"Parser\"") && checker.contains("core.header.moduleNames"));
        let logic = logic_closure("KoreLean.Logic");
        let isolated = |closure: &BTreeSet<String>| {
            closure.iter().all(|m| {
                !m.starts_with("KayoBridge.Certificates")
                    && !m.starts_with("examples.")
                    && (!m.starts_with("KoreLean.")
                        || (logic.contains(m)
                            && !m.split('.').any(|part| {
                                matches!(
                                    part,
                                    "Exec" | "Interpreter" | "Parser" | "Normalize" | "Normalizer"
                                )
                            })))
            })
        };
        let mut core = logic_closure("KayoBridge");
        for file in fs::read_dir(dir.join("KayoBridge")).unwrap() {
            let path = file.unwrap().path();
            if path.extension().is_some_and(|e| e == "lean") && !path.ends_with("Certificates.lean")
            {
                core.extend(logic_closure(&format!(
                    "KayoBridge.{}",
                    path.file_stem().unwrap().to_str().unwrap()
                )));
            }
        }
        assert!(core.contains("KoreLean.Semantics.BinarySpec"));
        assert!(core.contains("IrSpec.EvalCore"));
        assert!(!core.iter().any(|m| m == "Spec" || m.starts_with("Spec.")));
        assert!(isolated(&core));
        core.insert("KoreLean.Parser".into());
        assert!(!isolated(&core));
    }

    fn bridge_library<'a>(lakefile: &'a str, name: &str) -> &'a str {
        let start = lakefile
            .find(&format!("lean_lib {name} where"))
            .unwrap();
        lakefile[start..].split("\nlean_lib ").next().unwrap()
    }

    #[test]
    fn bridge_targets_split_core_certificates_and_examples() {
        let dir = root().join("lean/kayo-bridge");
        let lakefile = fs::read_to_string(dir.join("lakefile.lean")).unwrap();
        assert_eq!(lakefile.matches("@[default_target]").count(), 2);
        assert!(!lakefile.contains("@[default_target]\nlean_lib KayoBridgeExamples"));
        assert_eq!(lakefile.matches("lean_lib ").count(), 3);

        let outside = ["Certificates", "RuleOutcome"];
        let core = bridge_library(&lakefile, "KayoBridge");
        assert!(core.contains(".one `KayoBridge,"), "{core}");
        assert!(core.contains(".andSubmodules `KayoBridge.EqModel,"), "{core}");
        assert!(!core.contains("examples"), "{core}");
        let mut sources = BTreeSet::new();
        for file in fs::read_dir(dir.join("KayoBridge")).unwrap() {
            let path = file.unwrap().path();
            if path.extension().is_some_and(|e| e == "lean") {
                sources.insert(path.file_stem().unwrap().to_str().unwrap().to_owned());
            }
        }
        for name in outside {
            assert!(sources.remove(name), "public module KayoBridge.{name} must stay");
            assert!(!core.contains(name), "{core}");
        }
        assert_eq!(sources.len(), 6);
        for name in &sources {
            let module = format!("`KayoBridge.{name}");
            let listed = core
                .split(|c: char| matches!(c, ',' | '[' | ']') || c.is_whitespace())
                .filter(|token| *token == module)
                .count();
            assert_eq!(listed, 2, "{module} is a root and a glob of the core library");
        }

        let certificates = bridge_library(&lakefile, "KayoBridgeCertificates");
        assert!(certificates.contains("globs := #[.one `KayoBridge.Certificates]"));
        assert_eq!(certificates.matches('`').count(), 1);
        let examples = bridge_library(&lakefile, "KayoBridgeExamples");
        assert!(
            examples.contains("globs := #[.submodules `examples, .one `KayoBridge.RuleOutcome]")
        );
        assert_eq!(examples.matches('`').count(), 2);

        let closure = logic_closure("KayoBridge");
        for name in &sources {
            assert!(closure.contains(&format!("KayoBridge.{name}")), "{name}");
        }
        assert!(closure.iter().all(|module| {
            !module.starts_with("examples.")
                && !outside
                    .iter()
                    .any(|name| *module == format!("KayoBridge.{name}"))
        }));

        let script = fs::read_to_string(dir.join("tools/check-reference.sh")).unwrap();
        assert!(script.contains("lake build KayoBridge +KayoBridge.RuleOutcome\n"));
        assert!(script.contains(
            "lake build KayoBridge KayoBridgeCertificates KayoBridgeExamples KoreLean.Parser\n"
        ));
    }
}
