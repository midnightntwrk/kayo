//! Layout and incremental writes for the modular Lean package. Shared
//! types and their instances precede the original source import graph.

use super::{
    BackendOutput, CoreProgram, EmittedFile, LangError, LeanBackend, TypeCtx, emit_lean_test_main,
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

fn reserve_family(used: &mut BTreeSet<String>, id: &str) -> String {
    let base = module_name(id);
    let mut name = base.clone();
    let mut n = 1;
    while family(&name)
        .iter()
        .any(|candidate| used.contains(candidate))
    {
        n += 1;
        name = format!("{base}{n}");
    }
    used.extend(family(&name));
    name
}

#[derive(Default)]
pub(super) struct Project {
    pub shared: String,
    names: BTreeMap<String, String>,
    owners: crate::lang::core_ir::DeclModules,
    parts: BTreeMap<String, TypeParts>,
    equations: BTreeMap<String, String>,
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

    pub fn equation_source(&mut self, name: &str) -> &mut String {
        if !self.is_modular() {
            return &mut self.shared;
        }
        let id = self.owners.get(Ns::Value, name).unwrap_or(&self.main);
        self.equations.entry(id.clone()).or_default()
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
            if let Some(eqns) = self.equations.get(id) {
                let mut imports = format!("public import Spec.{name}\n");
                for &dep in reachable.get(id.as_str()).into_iter().flatten() {
                    if self.equations.contains_key(dep) {
                        let _ = writeln!(imports, "public import Spec.{}Eqns", owner(dep));
                    }
                }
                add(
                    &format!("Spec/{name}Eqns.lean"),
                    module(&imports, eqns, false),
                );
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
        let types = TypeCtx::from_core(core);
        emit_world(&mut project, core, &types)?;
        emit_lean_test_main(
            project.files.entry(project.main.clone()).or_default(),
            core,
            &types,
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
        if let Some(path) = std::env::var_os("KAYO_LEAN_LAW_ALIASES") {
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
        assert!(base_map["Spec/EvalBaseEqns.lean"].contains("theorem match_pat_succ"));
        assert!(!base_map["Spec/EvalBaseEqns.lean"].contains("@[simp]"));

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
        assert!(types.contains("def defaultFuel : Nat := 4096"));
        assert!(types.contains("def irMachineStepLimit : Nat := 10000"));
        assert!(types.contains("def irMachineDispatcherFuel : Nat := irMachineStepLimit + 1"));
        let body = source("Spec/EvalFull.lean");
        let entry = "__kayo_fn_run_machine_loop_fuel irMachineDispatcherFuel m (10000 : Int)";
        assert!(body.contains(entry));
        for bad in ["4096", "10000"] {
            assert!(!body.replace("irMachineDispatcherFuel", bad).contains(entry));
        }
        let eqns = source("Spec/EvalFullEqns.lean");
        assert!(eqns.contains("theorem machine_limit_exact"));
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
}
