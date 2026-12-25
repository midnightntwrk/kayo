//! Layout and incremental writes for the modular Lean package. Shared
//! types and their instances precede the original source import graph.

use super::cdc::{CdcBounds, CdcUnit, cdc_shard_units, unit_digest};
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

#[derive(Default)]
pub(super) struct Project {
    pub shared: String,
    names: BTreeMap<String, String>,
    owners: crate::lang::core_ir::DeclModules,
    parts: BTreeMap<String, TypeParts>,
    equations: BTreeMap<String, Vec<EquationUnit>>,
    files: BTreeMap<String, String>,
    main: String,
}
impl Project {
    pub fn is_modular(&self) -> bool {
        !self.names.is_empty()
    }

    pub fn source(&mut self, ns: Ns, name: &str) -> &mut String {
        if self.names.is_empty() {
            return &mut self.shared;
        }
        let id = self.owners.get(ns, name).unwrap_or(&self.main);
        self.files.entry(id.clone()).or_default()
    }

    pub fn type_targets(&mut self, owner: Option<&str>) -> &mut TypeParts {
        let id = owner
            .filter(|id| self.names.contains_key(*id))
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

    fn new(core: &CoreProgram) -> Self {
        let mut project = Self {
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
            if project.names.contains_key(id) {
                continue;
            }
            project
                .names
                .insert(id.clone(), reserve_family(&mut used, id));
        }
        project
    }
}

pub(crate) fn options() -> &'static str {
    prelude::OPTIONS
        .split_once("set_option maxHeartbeats")
        .map_or(prelude::OPTIONS, |(opts, _)| opts)
}

fn module(imports: &str, body: &str, expose: bool) -> String {
    if body.is_empty() {
        return format!("module\n{imports}");
    }
    let attr = if expose { "@[expose] " } else { "" };
    format!(
        "module\n{imports}\n{attr}public section\n{}\nnamespace KayoSpec\n{body}\nend KayoSpec\n",
        options()
    )
}

/// Emit `Spec/{name}Eqns.lean` and, when the owner has several shards, one module per shard,
/// named by its body digest ([`shard_names`]).
///
/// `Spec.{name}Eqns` then imports every shard publicly,
/// so it provides the imports and equations of the unsharded module.
/// `deps` lists the equation modules of the owners that `name` imports.
fn equation_modules(
    name: &str,
    deps: &str,
    units: &[EquationUnit],
    add: &mut impl FnMut(&str, String),
) {
    let source = format!("public import Spec.{name}\n");
    let imports = format!("{source}{deps}");
    let shards = shard_equations(units);
    if let [whole] = shards.as_slice() {
        add(
            &format!("Spec/{name}Eqns.lean"),
            module(&imports, &whole.body, false),
        );
        return;
    }
    let names = shard_names(name, &shards);
    debug_assert!(
        names.iter().collect::<BTreeSet<_>>().len() == names.len(),
        "equation shards of `{name}` declare the same theorems"
    );
    let mut earlier = String::new();
    for (shard, module_name) in shards.iter().zip(&names) {
        let header = if shard.dependent {
            format!("{imports}{earlier}")
        } else {
            source.clone()
        };
        add(
            &format!("Spec/{module_name}.lean"),
            module(&header, &shard.body, false),
        );
        let _ = writeln!(earlier, "public import Spec.{module_name}");
    }
    add(
        &format!("Spec/{name}Eqns.lean"),
        module(&format!("{imports}{earlier}"), "", false),
    );
}

impl Project {
    fn assemble(&self, core: &CoreProgram, mut add: impl FnMut(&str, String)) {
        let mut facade = "module\npublic import Spec.Types\n".to_owned();
        let mut reachable = BTreeMap::<&str, BTreeSet<&str>>::new();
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

        let owner = |id: &str| {
            if id.is_empty() {
                "Types"
            } else {
                self.names[id].as_str()
            }
        };
        for (id, parts) in &self.parts {
            let name = owner(id);
            for (suffix, body) in [
                ("Decls", &parts.decls),
                ("Cmp", &parts.cmp),
                ("Canon", &parts.canon),
            ] {
                let mut imports = if suffix == "Decls" {
                    "public import KayoPrelude\n".into()
                } else {
                    format!("public import Spec.{name}Decls\n")
                };
                for &dep in reachable.get(id.as_str()).into_iter().flatten() {
                    if self.parts.contains_key(dep) {
                        let _ = writeln!(imports, "public import Spec.{}{suffix}", owner(dep));
                    }
                }
                add(
                    &format!("Spec/{name}{suffix}.lean"),
                    module(&imports, body, true),
                );
            }
        }
        let shard_imports = |id: &str| {
            let mut shard_lines = String::new();
            if self.parts.contains_key(id) {
                for suffix in ["Decls", "Cmp", "Canon"] {
                    let _ = writeln!(shard_lines, "public import Spec.{}{suffix}", owner(id));
                }
            }
            shard_lines
        };
        let root_imports = format!("public import KayoPrelude\n{}", shard_imports(""));
        add(
            "Spec/Types.lean",
            module(&root_imports, &self.shared, true),
        );
        for (id, name) in &self.names {
            let mut imports = shard_imports(id);
            let body = self.files.get(id).map_or("", String::as_str);
            let deps = core
                .modules
                .iter()
                .find(|m| &m.id == id)
                .map_or(&[][..], |m| &m.imports[..]);
            if imports.is_empty() || !body.is_empty() || !deps.is_empty() {
                imports.push_str("public import Spec.Types\n");
            }
            for dep in deps.iter().filter_map(|dep| self.names.get(dep)) {
                let _ = writeln!(imports, "public import Spec.{dep}");
            }
            let expose = !core
                .grammars
                .iter()
                .any(|g| self.owners.get(Ns::Grammar, &g.name) == Some(id))
                && !core
                    .pub_decls
                    .iter()
                    .any(|(ns, n)| self.owners.get(*ns, n) == Some(id));
            add(&format!("Spec/{name}.lean"), module(&imports, body, expose));
            let _ = writeln!(facade, "public import Spec.{name}");
            if let Some(units) = self.equations.get(id) {
                let mut deps = String::new();
                for &dep in reachable.get(id.as_str()).into_iter().flatten() {
                    if self.equations.contains_key(dep) {
                        let _ = writeln!(deps, "public import Spec.{}Eqns", owner(dep));
                    }
                }
                equation_modules(name, &deps, units, &mut add);
                let _ = writeln!(facade, "public import Spec.{name}Eqns");
            }
        }
        add("Spec.lean", facade);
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

fn emit_law_aliases(core: &CoreProgram, mapping: ProofMap) -> Result<String, LangError> {
    let ns = mapping.namespace;
    if !qualified(&ns) || matches!(ns.split('.').next(), Some("KayoSpec" | "Spec")) {
        return Err(backend_error(&"invalid proof namespace"));
    }
    let mut imports = BTreeSet::from(["Spec.Main".to_owned()]);
    let mut proofs = BTreeMap::new();
    for alias in mapping.proof {
        let leaf = format!("law_{}", alias.law);
        if !core.laws.iter().any(|l| l.name == alias.law)
            || !qualified(&leaf)
            || !qualified(&alias.module)
            || !qualified(&alias.theorem)
            || matches!(alias.module.split('.').next(), Some("Spec"))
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
            "\ntheorem {leaf} :\n    KayoSpec.{leaf} :=\n  {theorem}"
        );
    }
    let _ = writeln!(out, "\nend {ns}");
    Ok(out)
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
        let path = prelude_path.canonicalize().map_err(|e| backend_error(&e))?;
        let dep = lean_str_lit(
            path.to_str()
                .ok_or_else(|| backend_error(&"non-UTF8 prelude path"))?,
        );
        let mut project = Project::new(core);
        let support =
            check_lean_support(core, LeanProfile::Exec).map_err(LeanUnsupported::into_error)?;
        emit_world(&mut project, core, &support)?;
        emit_lean_test_main(
            project.files.entry(project.main.clone()).or_default(),
            core,
            &support.types,
        );
        let mut files = vec![];
        let mut add = |path: &str, contents: String| {
            files.push(EmittedFile {
                path: path.to_owned(),
                contents,
            });
        };
        add("lean-toolchain", format!("{TOOLCHAIN}\n"));
        add(
            "lakefile.lean",
            format!(
                r#"import Lake
open Lake DSL
package «kayo-spec»
require «kayo-prelude» from {dep}

@[default_target] lean_lib Spec where
  roots := match get_config? sources with
    | some s => (s.splitOn ",").toArray.map String.toName
    | none => #[`Spec]
  leanOptions := if (get_config? heartbeats).isSome then #[⟨`profiler, true⟩, ⟨`Elab.async, false⟩] else #[]
"#
            ),
        );
        project.assemble(core, add);
        Ok(BackendOutput { files })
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
        let mut output = Self::emit_modular(core, prelude_path)?;
        if let Some(path) = kayo_process::env_config::lean_law_aliases() {
            let source = fs::read_to_string(path).map_err(|e| backend_error(&e))?;
            let mapping = toml::from_str(&source).map_err(|e| backend_error(&e))?;
            output.files.push(EmittedFile {
                path: ".kayo-law-aliases".into(),
                contents: emit_law_aliases(core, mapping)?,
            });
        }
        Self::write_project(output, out_dir)
    }

    pub(super) fn write_project(output: BackendOutput, out_dir: &Path) -> Result<usize, LangError> {
        fs::create_dir_all(out_dir.join("Spec")).map_err(|e| backend_error(&e))?;
        let mut changed = 0;
        let manifest = out_dir.join(".kayo-generated");
        let generated = output
            .files
            .iter()
            .filter_map(|file| {
                let name = file.path.strip_prefix("Spec/")?.strip_suffix(".lean")?;
                (!name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric()))
                    .then(|| file.path.clone())
            })
            .collect::<BTreeSet<_>>();
        for file in output.files {
            let path = out_dir.join(file.path);
            if fs::read(&path).is_ok_and(|b| b == file.contents.as_bytes()) {
                continue;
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
            if !generated.contains(path)
                && let Some(name) = path
                    .strip_prefix("Spec/")
                    .and_then(|s| s.strip_suffix(".lean"))
                && !name.is_empty()
                && name.bytes().all(|b| b.is_ascii_alphanumeric())
            {
                match fs::remove_file(out_dir.join(path)) {
                    Ok(()) => changed += 1,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                    Err(e) => return Err(backend_error(&e)),
                }
            }
        }
        let mut new = String::new();
        for path in generated {
            let _ = writeln!(new, "{path}");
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
        equation_modules("Owner", "", units, &mut |path, contents| {
            files.insert(path.to_owned(), contents);
        });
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
    fn relocated_ir_must_not_reintroduce_the_language_root() {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        LeanBackend::write_project(ir_package(), &dir.join(".lake/generated/IrSpec")).unwrap();
        let status = kayo_process::ProcessSpec::new("bash")
            .current_dir(dir)
            .env("KAYO", "true")
            .args(["-euc", r#"source "$1"; emit fixture IrSpec"#, "test"])
            .arg(root().join("semantics/emit-lean.sh"))
            .run()
            .unwrap();
        assert!(
            status.success(),
            "{}",
            String::from_utf8_lossy(&status.stderr)
        );
        let facade = fs::read_to_string(dir.join("IrSpec.lean")).unwrap();
        let independent = |s: &str| {
            s.contains("public import IrSpec.CoreAst") && !s.contains("public import Spec.")
        };
        assert!(independent(&facade));
        assert!(!independent(&facade.replace("IrSpec.", "Spec.")));
        let types = fs::read_to_string(dir.join("IrSpec/Types.lean")).unwrap();
        assert!(types.contains("namespace KayoSpec.IrSpec\n"));
        assert!(!types.contains("namespace KayoSpec\n"));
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
                ProofMap {
                    namespace: "Proofs".into(),
                    proof,
                },
            )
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
