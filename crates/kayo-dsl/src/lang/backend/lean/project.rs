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
    files: BTreeMap<String, String>,
    main: String,
}
impl Project {
    pub fn source(&mut self, ns: Ns, name: &str) -> &mut String {
        if self.names.is_empty() {
            return &mut self.shared;
        }
        let id = self.owners.get(ns, name).unwrap_or(&self.main);
        self.files.entry(id.clone()).or_default()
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

fn module(imports: &str, body: &str, expose: bool) -> String {
    let attr = if expose { "@[expose] " } else { "" };
    format!(
        "module\n{imports}meta import Lean.Elab.Command\n\n{attr}public section\n{}\nnamespace KayoSpec\n{body}\nend KayoSpec\n{}\n",
        prelude::OPTIONS,
        r#"run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}""#
    )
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
        Self::emit_with_instances(core, prelude_path, "")
    }

    pub(super) fn emit_with_instances(
        core: &CoreProgram,
        prelude_path: &Path,
        instances: &str,
    ) -> Result<BackendOutput, LangError> {
        let path = prelude_path.canonicalize().map_err(|e| backend_error(&e))?;
        let dep = lean_str_lit(
            path.to_str()
                .ok_or_else(|| backend_error(&"non-UTF8 prelude path"))?,
        );
        let mut project = Project::new(core);
        project.shared.push_str(instances);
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
  leanOptions := if (get_config? heartbeats).isSome then #[⟨`Elab.async, false⟩] else #[]
"#
            ),
        );
        add(
            "Spec/Types.lean",
            module("public import KayoPrelude\n", &project.shared, true),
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
            let body = project.files.remove(id).unwrap_or_default();
            let expose = !core
                .pub_decls
                .iter()
                .any(|(ns, n)| core.decl_modules.get(*ns, n) == Some(id));
            add(
                &format!("Spec/{name}.lean"),
                module(&imports, &body, expose),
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
