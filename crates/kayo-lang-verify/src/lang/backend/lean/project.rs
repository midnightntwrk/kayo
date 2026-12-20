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
pub(super) struct Project {
    pub shared: String,
    names: BTreeMap<String, String>,
    owners: crate::lang::core_ir::DeclModules,
    type_files: BTreeMap<String, String>,
    type_impl_files: BTreeMap<String, String>,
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

    pub fn type_targets(&mut self, owner_module: Option<&str>) -> (&mut String, &mut String) {
        if self.names.is_empty() {
            // Non-modular standalone output puts both declarations and traversals in `shared`.
            // Callers write decls then traversals sequentially; return `shared` via split path
            // below when modular, otherwise use `shared` via `type_impl_files` sentinel.
            return (
                self.type_files.entry(String::new()).or_default(),
                self.type_impl_files.entry(String::new()).or_default(),
            );
        }
        match owner_module {
            Some(id) if self.names.contains_key(id) => (
                self.type_files.entry(id.to_owned()).or_default(),
                self.type_impl_files.entry(id.to_owned()).or_default(),
            ),
            _ => (
                self.type_files.entry(String::new()).or_default(),
                self.type_impl_files.entry(String::new()).or_default(),
            ),
        }
    }

    pub fn flush_shared_types(&mut self) {
        if let Some(decls) = self.type_files.remove("") {
            self.shared.push_str(&decls);
        }
        if let Some(impls) = self.type_impl_files.remove("") {
            self.shared.push_str(&impls);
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
        let mut used = BTreeSet::from(["Types".to_owned()]);
        for id in core
            .modules
            .iter()
            .map(|m| &m.id)
            .chain(std::iter::once(&project.main))
        {
            if project.names.contains_key(id) {
                continue;
            }
            let base = module_name(id);
            let mut name = base.clone();
            let mut n = 1;
            while !used.insert(name.clone()) {
                n += 1;
                name = format!("{base}{n}");
            }
            project.names.insert(id.clone(), name);
        }
        project
    }
}

fn module(imports: &str, type_body: &str, type_impls: &str, body: &str, expose: bool) -> String {
    let mut out = format!("module\n{imports}\n");
    if !type_body.is_empty() {
        let _ = writeln!(
            out,
            "@[expose] public section\n{}\nnamespace KayoSpec\n{type_body}\nend KayoSpec\nend\n",
            prelude::OPTIONS
        );
    }
    if !type_impls.is_empty() {
        let _ = writeln!(
            out,
            "public section\n{}\nnamespace KayoSpec\n{type_impls}\nend KayoSpec\nend\n",
            prelude::OPTIONS
        );
    }
    if !body.is_empty() || (type_body.is_empty() && type_impls.is_empty()) {
        let attr = if expose { "@[expose] " } else { "" };
        let _ = writeln!(
            out,
            "{attr}public section\n{}\nnamespace KayoSpec\n{body}\nend KayoSpec",
            prelude::OPTIONS
        );
    }
    out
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
        add(
            "Spec/Types.lean",
            module("public import KayoPrelude\n", "", "", &project.shared, true),
        );
        let mut facade = "module\npublic import Spec.Types\n".to_owned();
        for (id, name) in &project.names {
            let mut imports = "public import Spec.Types\n".to_owned();
            if let Some(m) = core.modules.iter().find(|m| &m.id == id) {
                for import in &m.imports {
                    if let Some(dep) = project.names.get(import) {
                        let _ = writeln!(imports, "public import Spec.{dep}");
                    }
                }
            }
            let type_body = project.type_files.remove(id).unwrap_or_default();
            let type_impls = project.type_impl_files.remove(id).unwrap_or_default();
            let body = project.files.remove(id).unwrap_or_default();
            let has_grammar = core
                .grammars
                .iter()
                .any(|g| core.decl_modules.get(Ns::Grammar, &g.name) == Some(id));
            let expose = !has_grammar
                && !core
                    .pub_decls
                    .iter()
                    .any(|(ns, n)| core.decl_modules.get(*ns, n) == Some(id));
            add(
                &format!("Spec/{name}.lean"),
                module(&imports, &type_body, &type_impls, &body, expose),
            );
            let _ = writeln!(facade, "public import Spec.{name}");
        }
        add("Spec.lean", facade);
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
        Self::write_project(Self::emit_modular(core, prelude_path)?, out_dir)
    }

    pub(super) fn write_project(output: BackendOutput, out_dir: &Path) -> Result<usize, LangError> {
        fs::create_dir_all(out_dir.join("Spec")).map_err(|e| backend_error(&e))?;
        let mut changed = 0;
        for file in output.files {
            let path = out_dir.join(file.path);
            if fs::read(&path).is_ok_and(|b| b == file.contents.as_bytes()) {
                continue;
            }
            fs::write(path, file.contents).map_err(|e| backend_error(&e))?;
            changed += 1;
        }
        Ok(changed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::load_and_elaborate_with_overrides;
    use std::path::PathBuf;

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

        // `KProgram` is owned by `ast.kayo` -> lives in `Spec/Ast.lean`, not `Spec/Types.lean`.
        assert!(
            base_map["Spec/Ast.lean"].contains("inductive KProgram"),
            "Spec/Ast.lean must own KProgram"
        );
        assert!(
            !base_map["Spec/Types.lean"].contains("inductive KProgram"),
            "Spec/Types.lean must no longer contain ast.kayo's types"
        );

        // Adding a module-local struct in `check.kayo` changes ONLY `Spec/Check.lean`!
        let check_src = fs::read_to_string(&check_path).expect("read check.kayo");
        let edited_check = format!("{check_src}\nstruct LocalTypeProbe {{ x: Int }}\n");
        let mut overrides = BTreeMap::new();
        overrides.insert(check_path, edited_check);
        let (_, edited_core) =
            load_and_elaborate_with_overrides(&entry, &overrides).expect("edited spec");
        let edited_out = LeanBackend::emit_modular(&edited_core, &prelude).expect("emit edited");

        let changed_files: Vec<&str> = edited_out
            .files
            .iter()
            .filter(|f| base_map.get(f.path.as_str()) != Some(&f.contents.as_str()))
            .map(|f| f.path.as_str())
            .collect();
        assert_eq!(
            changed_files,
            vec!["Spec/Check.lean"],
            "editing a struct in check.kayo must touch ONLY Spec/Check.lean"
        );
    }
}
