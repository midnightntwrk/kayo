//! Layout and incremental writes for the modular Lean package. Shared
//! types and their instances precede the original source import graph.

use super::cdc::{CdcBounds, CdcUnit, cdc_shard_units, unit_digest};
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

fn family(name: &str) -> [String; 5] {
    ["", "Decls", "Cmp", "Canon", "Eqns"].map(|suffix| format!("{name}{suffix}"))
}

/// Lengths of the lowercase hex digest that names an equation shard `{base}Eqns{hex}`.
const SHARD_HEX_LENS: [usize; 4] = [8, 16, 32, 64];

/// The family base whose equation shard `{base}Eqns{hex}` has the name `module`.
fn shard_owner(module: &str) -> Option<&str> {
    let stem = module.trim_end_matches(|c: char| matches!(c, '0'..='9' | 'a'..='f'));
    if !SHARD_HEX_LENS.contains(&(module.len() - stem.len())) {
        return None;
    }
    stem.strip_suffix("Eqns").filter(|base| !base.is_empty())
}

/// Names of the shards of `base`: `{base}Eqns` and the shortest prefix of the shard body digest
/// that no other shard shares, so a shard keeps its file name whatever its position.
fn shard_names(base: &str, shards: &[EquationShard]) -> Vec<String> {
    let hex: Vec<String> = shards
        .iter()
        .map(|shard| {
            unit_digest(&shard.body)
                .iter()
                .fold(String::with_capacity(64), |mut out, b| {
                    let _ = write!(out, "{b:02x}");
                    out
                })
        })
        .collect();
    hex.iter()
        .enumerate()
        .map(|(i, h)| {
            let len = SHARD_HEX_LENS
                .into_iter()
                .find(|&len| {
                    hex.iter()
                        .enumerate()
                        .all(|(j, other)| j == i || other[..len] != h[..len])
                })
                .unwrap_or(64);
            format!("{base}Eqns{}", &h[..len])
        })
        .collect()
}

fn family_is_free(used: &BTreeSet<String>, name: &str) -> bool {
    let reserved = |base: &str| family(base).iter().all(|member| used.contains(member));
    let taken =
        |member: &String| used.contains(member) || shard_owner(member).is_some_and(reserved);
    if family(name).iter().any(taken) {
        return false;
    }
    !used
        .iter()
        .any(|member| shard_owner(member) == Some(name))
}

fn reserve_family(used: &mut BTreeSet<String>, id: &str) -> String {
    let base = module_name(id);
    // A numeric suffix after `Eqns` or after a shard name names another shard.
    let separator = if base.ends_with("Eqns") || shard_owner(&base).is_some() {
        "Mod"
    } else {
        ""
    };
    let mut name = base.clone();
    let mut n = 1;
    while !family_is_free(used, &name) {
        n += 1;
        name = format!("{base}{separator}{n}");
    }
    used.extend(family(&name));
    name
}

/// Largest number of theorems in an unsharded equation module and in one of its shards.
const SHARD_THEOREMS: usize = 40;
/// Largest number of body lines in an unsharded equation module and in one of its shards.
const SHARD_LINES: usize = 400;

/// Content-defined bounds of independent equation shards (`COH2 H9`).
const CDC_BOUNDS: CdcBounds = CdcBounds {
    max_theorems: SHARD_THEOREMS,
    max_lines: SHARD_LINES,
    boundary_bits: 2,
};

/// Equations emitted together for one owner.
struct EquationUnit {
    body: String,
    /// The unit refers to equations of other units of its owner or of imported owners.
    dependent: bool,
}

struct EquationShard {
    body: String,
    dependent: bool,
    theorems: usize,
    lines: usize,
}

fn equation_size(body: &str) -> (usize, usize) {
    (body.matches("\ntheorem ").count(), body.lines().count())
}

/// Partition `units` into shards.
///
/// A unit is never split, so the equations of one mutually recursive group share a shard.
/// Independent units are placed by content-defined chunking over their digests
/// ([`cdc_shard_units`]), so adding or removing one independent unit changes at most two of
/// their shards.
/// Dependent units follow in source order, and a dependent shard imports every earlier shard.
/// The result has one shard when the owner is within both limits or nothing can be separated.
fn shard_equations(units: &[EquationUnit]) -> Vec<EquationShard> {
    let whole = units.iter().map(|unit| unit.body.as_str()).collect::<String>();
    let (theorems, lines) = equation_size(&whole);
    let single = |body: String| {
        vec![EquationShard {
            body,
            dependent: true,
            theorems,
            lines,
        }]
    };
    if theorems <= SHARD_THEOREMS && lines <= SHARD_LINES {
        return single(whole);
    }
    let independent: Vec<&EquationUnit> = units.iter().filter(|unit| !unit.dependent).collect();
    let cdc_units: Vec<CdcUnit> = independent
        .iter()
        .map(|unit| {
            let (theorems, lines) = equation_size(&unit.body);
            CdcUnit {
                digest: unit_digest(&unit.body),
                theorems,
                lines,
            }
        })
        .collect();
    let mut shards: Vec<EquationShard> = cdc_shard_units(&cdc_units, &CDC_BOUNDS)
        .into_iter()
        .map(|members| {
            let body: String = members
                .iter()
                .map(|&i| independent[i].body.as_str())
                .collect();
            let (theorems, lines) = equation_size(&body);
            EquationShard {
                body,
                dependent: false,
                theorems,
                lines,
            }
        })
        .collect();
    for unit in units.iter().filter(|unit| unit.dependent) {
        let (theorems, lines) = equation_size(&unit.body);
        let fits = shards.last().is_some_and(|shard| {
            shard.dependent
                && shard.theorems + theorems <= SHARD_THEOREMS
                && shard.lines + lines <= SHARD_LINES
        });
        if !fits {
            shards.push(EquationShard {
                body: String::new(),
                dependent: true,
                theorems: 0,
                lines: 0,
            });
        }
        if let Some(shard) = shards.last_mut() {
            shard.body.push_str(&unit.body);
            shard.theorems += theorems;
            shard.lines += lines;
        }
    }
    if shards.len() < 2 {
        return single(whole);
    }
    shards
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
    equations: BTreeMap<String, Vec<EquationUnit>>,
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
        let equations = self
            .equations
            .iter()
            .flat_map(|(id, units)| units.iter().map(move |unit| (id, &unit.body)));
        files
            .chain(parts)
            .chain(equations)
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
                    equations: self.equations.contains_key(id),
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

    /// Start the dispatcher equations of the mutually recursive group that contains `name`.
    /// They refer to no equation outside the group.
    pub fn equation_group(&mut self, name: &str) -> &mut String {
        self.equation_unit(name, false)
    }

    /// Start equations that may refer to every equation emitted for the owner of `name` and
    /// for the owners it imports.
    pub fn dependent_equations(&mut self, name: &str) -> &mut String {
        self.equation_unit(name, true)
    }

    fn equation_unit(&mut self, name: &str, dependent: bool) -> &mut String {
        if !self.is_modular() {
            return &mut self.shared;
        }
        let id = self.owners.get(Ns::Value, name).unwrap_or(&self.main);
        let units = self.equations.entry(id.clone()).or_default();
        units.push(EquationUnit {
            body: String::new(),
            dependent,
        });
        let last = units.len() - 1;
        &mut units[last].body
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
        let equations = self.equations.iter_mut().filter(|(id, _)| own(id));
        let texts = std::iter::once(&mut self.shared)
            .chain(parts.flat_map(|(_, p)| [&mut p.decls, &mut p.cmp, &mut p.canon]))
            .chain(files.map(|(_, text)| text))
            .chain(equations.flat_map(|(_, units)| units.iter_mut().map(|unit| &mut unit.body)));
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

/// Renders the modules of one library.
struct Library<'r> {
    root: &'r SpecRoot,
    files: Vec<EmittedFile>,
}

impl Library<'_> {
    fn import(&self, name: &str) -> String {
        format!("public import {}.{name}\n", self.root.module())
    }

    /// Add the module `name`, whose `body` refers to the namespaces `opens`.
    fn add(&mut self, name: &str, imports: &str, opens: &str, body: &str, expose: bool) {
        let contents = if body.is_empty() {
            format!("module\n{imports}")
        } else {
            let attr = if expose { "@[expose] " } else { "" };
            let ns = self.root.namespace();
            format!(
                "module\n{imports}\n{attr}public section\n{}\nnamespace {ns}\n{opens}{body}\nend {ns}\n",
                options()
            )
        };
        self.files.push(EmittedFile {
            path: format!("{}/{name}.lean", self.root.module()),
            contents,
        });
    }

    /// Emit `{name}Eqns` and, when the owner has several shards, one module per shard,
    /// named by its body digest ([`shard_names`]).
    ///
    /// `{name}Eqns` then imports every shard publicly,
    /// so it provides the imports and equations of the unsharded module.
    /// `deps` lists the equation modules of the owners that `name` imports.
    fn add_equations(&mut self, name: &str, deps: &str, opens: &str, units: &[EquationUnit]) {
        let source = self.import(name);
        let imports = format!("{source}{deps}");
        let facade = format!("{name}Eqns");
        let shards = shard_equations(units);
        if let [whole] = shards.as_slice() {
            self.add(&facade, &imports, opens, &whole.body, false);
            return;
        }
        let names = shard_names(name, &shards);
        debug_assert!(
            names.iter().collect::<BTreeSet<_>>().len() == names.len(),
            "equation shards of `{name}` declare the same theorems"
        );
        let mut earlier = String::new();
        for (shard, shard_name) in shards.iter().zip(&names) {
            let header = if shard.dependent {
                format!("{imports}{earlier}")
            } else {
                source.clone()
            };
            self.add(shard_name, &header, opens, &shard.body, false);
            earlier.push_str(&self.import(shard_name));
        }
        self.add(&facade, &format!("{imports}{earlier}"), "", "", false);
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
    ) -> (String, String) {
        let mut imports = BTreeSet::new();
        let mut out = String::new();
        let mut packages = Vec::new();
        for id in ids {
            if let Some((external, module)) = self.external(id) {
                let parts = [
                    (external.shared_types, "Types"),
                    (module.types, module.name.as_str()),
                ];
                for (_, name) in parts.into_iter().filter(|(present, _)| *present) {
                    let line = format!("public import {}.{name}{suffix}\n", external.root.module());
                    if imports.insert(line.clone()) {
                        out.push_str(&line);
                    }
                    packages.push(external);
                }
            } else if self.parts.contains_key(id) {
                out.push_str(&library.import(&format!("{}{suffix}", self.owner(id))));
            }
        }
        (out, open_commands(packages.into_iter()))
    }

    /// Import of the module `id`, or of its equations.
    fn module_import(&self, library: &Library<'_>, id: &str, suffix: &str) -> String {
        self.external(id).map_or_else(
            || library.import(&format!("{}{suffix}", self.owner(id))),
            |(external, module)| {
                let root = external.root.module();
                format!("public import {root}.{}{suffix}\n", module.name)
            },
        )
    }

    /// The root module and every module below it.
    pub fn sources(&self, core: &CoreProgram) -> Vec<EmittedFile> {
        let inline = LeanLayout::default();
        let root = self.layout.unwrap_or(&inline).root();
        let mut library = Library {
            root,
            files: Vec::new(),
        };
        let mut facade = format!("module\n{}", library.import("Types"));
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
                    "public import KayoPrelude\n".to_owned()
                } else {
                    library.import(&format!("{name}Decls"))
                };
                let (deps, opens) = self.type_imports(&library, suffix, reached(id));
                imports.push_str(&deps);
                library.add(&format!("{name}{suffix}"), &imports, &opens, body, true);
            }
        }
        let own_parts = |library: &Library<'_>, id: &str| {
            let suffixes = TYPE_PARTS.iter().filter(|_| self.parts.contains_key(id));
            suffixes.fold(String::new(), |mut out, suffix| {
                out.push_str(&library.import(&format!("{}{suffix}", self.owner(id))));
                out
            })
        };
        let mut shared = format!("public import KayoPrelude\n{}", own_parts(&library, ""));
        for id in &self.shared_imports {
            shared.push_str(&self.module_import(&library, id, ""));
        }
        library.add("Types", &shared, &opens(""), &self.shared, true);
        for (id, name) in &self.names {
            let mut imports = own_parts(&library, id);
            let body = self.files.get(id).map_or("", String::as_str);
            let deps = core
                .modules
                .iter()
                .find(|m| &m.id == id)
                .map_or(&[][..], |m| &m.imports[..]);
            if imports.is_empty() || !body.is_empty() || !deps.is_empty() {
                imports.push_str(&library.import("Types"));
            }
            for dep in deps {
                if self.names.contains_key(dep) || self.external(dep).is_some() {
                    imports.push_str(&self.module_import(&library, dep, ""));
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
            library.add(name, &imports, &opens(id), body, expose);
            facade.push_str(&library.import(name));
            if let Some(units) = self.equations.get(id) {
                let mut deps = String::new();
                for dep in reached(id) {
                    let present = self
                        .external(dep)
                        .map_or_else(|| self.equations.contains_key(dep), |(_, m)| m.equations);
                    if present {
                        deps.push_str(&self.module_import(&library, dep, "Eqns"));
                    }
                }
                library.add_equations(name, &deps, &opens(id), units);
                facade.push_str(&library.import(&format!("{name}Eqns")));
            }
        }
        let mut files = library.files;
        files.push(EmittedFile {
            path: format!("{}.lean", root.module()),
            contents: facade,
        });
        files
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
    fn family_reservation_handles_both_collision_orders() {
        for (first, second) in [
            ("ast", "ast_cmp"),
            ("ast_eqns", "ast"),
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
    fn family_reservation_keeps_equation_shard_names_free() {
        assert_eq!(shard_owner("AstEqns0123abcd"), Some("Ast"));
        assert_eq!(shard_owner("AstEqns0123abcd0123abcd"), Some("Ast"));
        for other in [
            "AstEqns",
            "AstEqns0",
            "AstEqns12",
            "AstEqns0123abc",
            "AstEqns0123ABCD",
            "Ast2",
            "Eqns0123abcd",
            "AstEqns0123abcdMod2",
        ] {
            assert_eq!(shard_owner(other), None, "{other}");
        }
        for (first, second, renamed) in [
            ("ast", "ast_eqns0123abcd", "AstEqns0123abcdMod2"),
            ("ast", "ast_eqns", "AstEqnsMod2"),
            ("ast_eqns0123abcd", "ast", "Ast2"),
            ("ast_eqns", "ast_eqns2", "AstEqns2"),
        ] {
            let mut used = BTreeSet::from(family("Types"));
            assert_eq!(reserve_family(&mut used, first), module_name(first));
            assert_eq!(reserve_family(&mut used, second), renamed, "{first} {second}");
            let bases = [module_name(first), renamed.to_owned()];
            for base in &bases {
                for member in &used {
                    assert_ne!(shard_owner(member), Some(base.as_str()), "{member}");
                }
            }
        }
    }

    fn emitted(units: &[EquationUnit]) -> BTreeMap<String, String> {
        let mut files = BTreeMap::new();
        let root = SpecRoot::default();
        let mut library = Library {
            root: &root,
            files: vec![],
        };
        library.add_equations("Owner", "", "", units);
        files.extend(library.files.into_iter().map(|f| (f.path, f.contents)));
        files
    }

    #[test]
    fn inserting_one_equation_unit_changes_at_most_two_shard_files() {
        let units: Vec<EquationUnit> = (0..200)
            .map(|id| named_unit(id, 1 + id % 3, false))
            .collect();
        let before = emitted(&units);
        let shard_files = |files: &BTreeMap<String, String>| {
            files
                .keys()
                .filter(|p| {
                    p.strip_prefix("Spec/")
                        .and_then(|f| f.strip_suffix(".lean"))
                        .is_some_and(|name| shard_owner(name) == Some("Owner"))
                })
                .count()
        };
        assert!(shard_files(&before) > 5, "{} shards", shard_files(&before));
        for (extra, position) in [(1000, 0), (1001, 57), (1002, 120), (1003, 200)] {
            let mut grown = units.clone_units();
            grown.insert(position, named_unit(extra, 2, false));
            let after = emitted(&grown);
            let changed: BTreeSet<&str> = after
                .iter()
                .filter(|(path, contents)| before.get(*path) != Some(contents))
                .map(|(path, _)| path.as_str())
                .collect();
            let removed = before.keys().filter(|p| !after.contains_key(*p)).count();
            let shards = changed
                .iter()
                .filter(|p| **p != "Spec/OwnerEqns.lean")
                .count();
            assert!(
                shards <= 2 && removed <= 2,
                "insert #{extra} at {position}: {changed:?}, {removed} removed"
            );
            assert!(changed.iter().all(|p| *p == "Spec/OwnerEqns.lean"
                || p.strip_prefix("Spec/")
                    .and_then(|f| f.strip_suffix(".lean"))
                    .is_some_and(|name| shard_owner(name) == Some("Owner"))));
        }
    }

    #[test]
    fn shard_names_extend_the_digest_prefix_only_on_collision() {
        let shard = |body: &str| EquationShard {
            body: body.to_owned(),
            dependent: false,
            theorems: 1,
            lines: 1,
        };
        let names = shard_names("Owner", &[shard("a"), shard("b")]);
        assert!(names.iter().all(|n| n.len() == "OwnerEqns".len() + 8), "{names:?}");
        let hex = |body: &str| {
            unit_digest(body).iter().fold(String::new(), |mut out, b| {
                let _ = write!(out, "{b:02x}");
                out
            })
        };
        let mut seen = std::collections::HashMap::new();
        let (a, b) = (0_u64..)
            .find_map(|i| {
                let body = format!("t{i}");
                seen.insert(hex(&body)[..8].to_owned(), body.clone())
                    .map(|other| (other, body))
            })
            .expect("a 32-bit digest prefix collision");
        let names = shard_names("Owner", &[shard(&a), shard(&b), shard("c")]);
        assert_eq!(names[0].len(), "OwnerEqns".len() + 16, "{names:?}");
        assert_eq!(names[1].len(), "OwnerEqns".len() + 16, "{names:?}");
        assert_eq!(names[2].len(), "OwnerEqns".len() + 8, "{names:?}");
        assert_ne!(names[0], names[1]);
        assert!(names.iter().all(|n| shard_owner(n) == Some("Owner")), "{names:?}");
    }

    fn unit(theorems: usize, dependent: bool) -> EquationUnit {
        named_unit(0, theorems, dependent)
    }

    fn named_unit(id: usize, theorems: usize, dependent: bool) -> EquationUnit {
        EquationUnit {
            body: (0..theorems).fold(String::new(), |mut out, k| {
                let _ = write!(out, "\ntheorem t{id}_{k} : True := trivial\n");
                out
            }),
            dependent,
        }
    }

    fn joined(units: &[EquationUnit]) -> String {
        units.iter().map(|unit| unit.body.as_str()).collect()
    }

    fn shape(shards: &[EquationShard]) -> Vec<(usize, bool)> {
        shards.iter().map(|s| (s.theorems, s.dependent)).collect()
    }

    #[test]
    fn equation_shards_keep_groups_whole_and_dependents_last() {
        let small = [unit(20, false), unit(15, false), unit(5, true)];
        let whole = shard_equations(&small);
        assert_eq!(whole.len(), 1);
        assert_eq!(whole[0].body, joined(&small));

        let mut large = (0..9).map(|id| named_unit(id, 10, false)).collect::<Vec<_>>();
        large.push(named_unit(99, 5, true));
        let shards = shard_equations(&large);
        assert!(shards.len() >= 3, "{:?}", shape(&shards));
        assert_eq!(shape(&shards).last(), Some(&(5, true)));
        assert!(shards[..shards.len() - 1].iter().all(|s| !s.dependent));
        for unit in &large {
            assert_eq!(
                shards.iter().filter(|s| s.body.contains(&unit.body)).count(),
                1
            );
        }
        assert_eq!(
            shards.iter().map(|s| s.body.len()).sum::<usize>(),
            joined(&large).len()
        );
        for shard in &shards {
            assert_eq!(equation_size(&shard.body), (shard.theorems, shard.lines));
            assert!(shard.theorems <= SHARD_THEOREMS && shard.lines <= SHARD_LINES);
        }
        let mut permuted = large.clone_units();
        permuted.swap(0, 7);
        assert_eq!(
            shard_equations(&permuted)
                .iter()
                .map(|s| s.body.as_str())
                .collect::<Vec<_>>(),
            shards.iter().map(|s| s.body.as_str()).collect::<Vec<_>>(),
            "independent shards depend on content, not on source order"
        );

        let group = [unit(100, false)];
        assert_eq!(shard_equations(&group).len(), 1);
        let grouped = shard_equations(&[unit(100, false), unit(3, true)]);
        assert_eq!(shape(&grouped), [(100, false), (3, true)]);

        let reordered = shard_equations(&[unit(3, true), unit(50, false)]);
        assert_eq!(shape(&reordered), [(50, false), (3, true)]);

        let long = EquationUnit {
            body: format!("\ntheorem t : True := by\n{}", "  skip\n".repeat(SHARD_LINES)),
            dependent: false,
        };
        let by_lines = shard_equations(&[long, unit(1, false)]);
        assert_eq!(by_lines.len(), 2);
        assert!(
            by_lines
                .iter()
                .any(|s| s.lines > SHARD_LINES && s.theorems == 1)
        );
    }

    trait CloneUnits {
        fn clone_units(&self) -> Vec<EquationUnit>;
    }

    impl CloneUnits for Vec<EquationUnit> {
        fn clone_units(&self) -> Vec<EquationUnit> {
            self.iter()
                .map(|u| EquationUnit {
                    body: u.body.clone(),
                    dependent: u.dependent,
                })
                .collect()
        }
    }

    /// Shard module names of `owner` in the import order of its facade.
    fn shard_modules(files: &BTreeMap<&str, &str>, owner: &str) -> Vec<String> {
        files[format!("Spec/{owner}Eqns.lean").as_str()]
            .lines()
            .filter_map(|line| line.strip_prefix("public import Spec."))
            .filter(|name| shard_owner(name) == Some(owner))
            .map(str::to_owned)
            .collect()
    }

    fn equation_shards<'a>(files: &BTreeMap<&str, &'a str>, owner: &str) -> Vec<&'a str> {
        shard_modules(files, owner)
            .iter()
            .map(|name| files[format!("Spec/{name}.lean").as_str()])
            .collect()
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
        for suffix in ["Decls", "Cmp", "Canon"] {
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
        assert_eval_base_shards(&base_map);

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

    fn assert_eval_base_shards(base_map: &BTreeMap<&str, &str>) {
        let facade = base_map["Spec/EvalBaseEqns.lean"];
        let shards = equation_shards(base_map, "EvalBase");
        assert!(shards.len() > 1, "{facade}");
        assert!(
            facade
                .lines()
                .all(|line| line == "module" || line.starts_with("public import Spec."))
        );
        assert!(facade.contains("public import Spec.EvalBase\n"));
        assert!(facade.contains("public import Spec.HelpersEqns\n"));
        let names = shard_modules(base_map, "EvalBase");
        let sibling = |index: usize| format!("public import Spec.{}\n", names[index]);
        let on_disk = base_map
            .keys()
            .filter_map(|p| p.strip_prefix("Spec/")?.strip_suffix(".lean"))
            .filter(|name| shard_owner(name) == Some("EvalBase"))
            .count();
        assert_eq!(on_disk, shards.len(), "every shard is imported by the facade");
        let holding = |theorem: &str| {
            let found = shards
                .iter()
                .enumerate()
                .filter(|(_, shard)| shard.contains(theorem))
                .map(|(index, _)| index)
                .collect::<Vec<_>>();
            assert_eq!(found.len(), 1, "{theorem}");
            found[0]
        };
        let dispatcher = holding("theorem match_pat_succ ");
        let specialized = holding("theorem match_pat_Wild ");
        assert!(dispatcher < specialized);
        assert!(!shards[dispatcher].contains("public import Spec.EvalBaseEqns"));
        assert!(!shards[dispatcher].contains("public import Spec.HelpersEqns"));
        assert!(shards[specialized].contains("public import Spec.HelpersEqns\n"));
        for index in 0..specialized {
            assert!(shards[specialized].contains(&sibling(index)));
        }
        for shard in &shards {
            assert!(shard.contains("public import Spec.EvalBase\n"));
            assert!(!shard.contains("@[simp]"));
        }
        for path in base_map.keys() {
            if let Some(name) = path
                .strip_prefix("Spec/")
                .and_then(|file| file.strip_suffix(".lean"))
            {
                assert!(name.bytes().all(|b| b.is_ascii_alphanumeric()), "{path}");
            }
        }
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
        assert!(types.contains("def defaultFuel : Nat := 4096"));
        assert!(types.contains("def irMachineStepLimit : Nat := 10000"));
        assert!(types.contains("def irMachineDispatcherFuel : Nat := irMachineStepLimit + 1"));
        let body = source("Spec/EvalFull.lean");
        let entry = "__kayo_fn_run_machine_loop_fuel irMachineDispatcherFuel m (__kayo_fn_machine_steps_limit )";
        assert!(body.contains(entry));
        for bad in ["4096", "10000"] {
            assert!(!body.replace("irMachineDispatcherFuel", bad).contains(entry));
        }
        let facade = source("Spec/EvalFullEqns.lean");
        assert!(facade.contains("public import Spec.EvalFull\n"));
        assert!(facade.contains("public import Spec.EvalCoreEqns\n"));
        let eqns = out
            .files
            .iter()
            .filter(|f| {
                f.path
                    .strip_prefix("Spec/")
                    .and_then(|file| file.strip_suffix(".lean"))
                    .is_some_and(|name| name == "EvalFullEqns" || shard_owner(name) == Some("EvalFull"))
            })
            .map(|f| f.contents.as_str())
            .collect::<String>();
        assert_eq!(eqns.matches("theorem machine_limit_exact ").count(), 1);
        let core = equation_shards(
            &out.files
                .iter()
                .map(|f| (f.path.as_str(), f.contents.as_str()))
                .collect(),
            "EvalCore",
        );
        assert!(core.len() > 1);
        for name in shard_modules(
            &out.files
                .iter()
                .map(|f| (f.path.as_str(), f.contents.as_str()))
                .collect(),
            "EvalCore",
        ) {
            assert!(SHARD_HEX_LENS.contains(&(name.len() - "EvalCoreEqns".len())), "{name}");
        }
        assert!(eqns.contains("theorem machine_limit_one_short"));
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
        assert!(core.contains("IrSpec.EvalCoreEqns"));
        assert!(!core.iter().any(|m| m == "Spec" || m.starts_with("Spec.")));
        assert!(isolated(&core));
        core.insert("KoreLean.Parser".into());
        assert!(!isolated(&core));
    }

    fn bridge_library<'a>(lakefile: &'a str, name: &str) -> &'a str {
        let start = lakefile
            .find(&format!("lean_lib {name} where"))
            .unwrap();
        lakefile[start..].split("@[default_target]").next().unwrap()
    }

    #[test]
    fn bridge_targets_split_core_certificates_and_examples() {
        let dir = root().join("lean/kayo-bridge");
        let lakefile = fs::read_to_string(dir.join("lakefile.lean")).unwrap();
        assert_eq!(lakefile.matches("@[default_target]").count(), 3);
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
