//! Lean library root of an emitted specification, and the Lean packages it imports.
//!
//! A Lake package that requires, by path, the Lean package of a Kayo dependency imports the
//! modules of that dependency. Every other dependency is emitted into the library of the package.

use super::audit;
use super::names::{self, Exports, ImportedNames, LocalKey};
use super::project::{Project, backend_error};
use super::{CoreProgram, EmittedFile};
use crate::lang::ast::{DeclKey, PackageId};
use crate::lang::core_hash::{DefDigest, QualKey};
use crate::lang::core_ir::DeclNamespace as Ns;
use crate::lang::manifest::{KayoManifest, import_ident};
use crate::lang::span::LangError;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// File in the directory of a library root that lists the generated modules.
pub(super) const GENERATED: &str = ".kayo-generated";

/// Root module of an emitted Lean library.
///
/// `Spec` declares into the namespace `KayoSpec`, and any other root `R` into `KayoSpec.R`.
/// So the libraries of packages with distinct roots can be imported together.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SpecRoot(String);

impl Default for SpecRoot {
    fn default() -> Self {
        Self("Spec".to_owned())
    }
}

impl SpecRoot {
    /// # Errors
    /// Refuses a name that is not one capitalized ASCII identifier, or that is the root of the
    /// internal proofs or of a library that every package shares.
    pub fn new(name: &str) -> Result<Self, LangError> {
        let well_formed = name.starts_with(|c: char| c.is_ascii_uppercase())
            && name.bytes().all(|b| b.is_ascii_alphanumeric());
        let root = Self(name.to_owned());
        if !well_formed || (root != Self::default() && audit::is_isolated_root(name)) {
            return Err(backend_error(&format!("invalid Lean library root `{name}`")));
        }
        Ok(root)
    }

    /// All generated libraries in deterministic order.
    ///
    /// # Errors
    /// Returns directory errors or a malformed root bearing a generation manifest.
    pub fn detect_all(dir: &Path) -> std::io::Result<Vec<Self>> {
        let mut roots = Vec::new();
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            if entry.file_type()?.is_dir() && entry.path().join(GENERATED).try_exists()? {
                roots.push(Self::new(&entry.file_name().to_string_lossy())
                    .map_err(std::io::Error::other)?);
            }
        }
        roots.sort();
        Ok(roots)
    }

    /// Single-library callers cannot infer a unique root from a multi-library package.
    #[must_use]
    pub fn detect(dir: &Path) -> Option<Self> {
        let mut roots = Self::detect_all(dir).ok()?;
        (roots.len() == 1).then(|| roots.remove(0))
    }

    /// Name of the root module.
    #[must_use]
    pub fn module(&self) -> &str {
        &self.0
    }

    /// Namespace of the declarations of the library.
    #[must_use]
    pub fn namespace(&self) -> String {
        if *self == Self::default() {
            "KayoSpec".to_owned()
        } else {
            format!("KayoSpec.{}", self.0)
        }
    }
}

/// Generated module of an imported package.
#[derive(Debug)]
pub(super) struct ExternalModule {
    /// Name below the library root.
    pub name: String,
    /// The module has `Decls`, `Cmp` and `Canon` parts.
    pub types: bool,
}

/// The generated library of an imported package.
#[derive(Debug)]
pub(super) struct External {
    pub root: SpecRoot,
    /// Modules by their identifier in the imported package.
    pub modules: BTreeMap<String, ExternalModule>,
    /// `Types` has `Decls`, `Cmp` and `Canon` parts.
    pub shared_types: bool,
    package: PackageId,
    dir: PathBuf,
    /// Directories of the Lean packages that this one imports, by package identifier.
    dependencies: BTreeMap<String, PathBuf>,
    /// Lines of the generated modules, without the namespaces of the packages that it imports.
    lines: BTreeSet<String>,
    defs: BTreeMap<DeclKey, DefDigest>,
    /// Canonical names in the library of the declarations of this package.
    names: BTreeMap<LocalKey, String>,
    /// Origins of the identifiers that the generated modules declare.
    emitted: names::Emitted,
}

/// Library root of an emitted package and the packages that it imports.
#[derive(Debug, Default)]
pub struct LeanLayout {
    root: SpecRoot,
    externals: BTreeMap<String, External>,
    requests: BTreeMap<String, BTreeMap<String, Vec<names::Equation>>>,
}

fn dependency_packages(core: &CoreProgram) -> BTreeSet<&str> {
    core.modules
        .iter()
        .map(|module| QualKey::split_module_id(&module.id).0)
        .filter(|package| *package != QualKey::ROOT_PKG)
        .collect()
}

/// Manifest of the Kayo package whose Lean package is `dir`.
fn enclosing_manifest(dir: &Path) -> Result<KayoManifest, LangError> {
    dir.ancestors()
        .skip(1)
        .flat_map(|parent| [parent.join("kayo.toml"), parent.join("spec/kayo.toml")])
        .find(|manifest| manifest.is_file())
        .map_or_else(
            || {
                Err(backend_error(&format!(
                    "no kayo.toml encloses the generated Lean package {}",
                    dir.display()
                )))
            },
            |manifest| KayoManifest::load(&manifest),
        )
}

impl LeanLayout {
    /// A layout that emits every dependency into the library `root`.
    #[must_use]
    pub const fn inline(root: SpecRoot) -> Self {
        Self {
            root,
            externals: BTreeMap::new(),
            requests: BTreeMap::new(),
        }
    }

    /// Layout of the generated library `root` of `core` in the Lake package `dir`.
    ///
    /// # Errors
    /// Fails for an unreadable Lake configuration, and for a required Lean package whose
    /// generated modules are stale, belong to another version of the dependency, or contain
    /// copies of a package that this layout does not import from the same place.
    pub fn for_package(core: &CoreProgram, root: SpecRoot, dir: &Path) -> Result<Self, LangError> {
        let mut layout = Self::inline(root);
        let requests = dir.join("equations.toml");
        if requests.try_exists().map_err(|e| backend_error(&e))? {
            let src = fs::read_to_string(&requests).map_err(|e| backend_error(&e))?;
            layout.requests = toml::from_str(&src)
                .map_err(|e| backend_error(&format!("{}: {e}", requests.display())))?;
        }
        let used = dependency_packages(core);
        if used.is_empty() {
            return Ok(layout);
        }
        for lean in audit::required_packages(dir).map_err(|e| backend_error(&e))? {
            let roots = SpecRoot::detect_all(&lean).map_err(|e| backend_error(&e))?;
            if roots.is_empty() {
                continue;
            }
            let manifest = enclosing_manifest(&lean)?;
            let id = import_ident(&manifest.name);
            if !used.contains(id.as_str()) {
                continue;
            }
            let [root] = roots.as_slice() else {
                return Err(backend_error(&format!(
                    "ambiguous generated libraries for dependency `{id}` in {}", lean.display()
                )));
            };
            let external = External::load(root.clone(), lean, &manifest)?;
            if core.decl_modules.package(&id) != Some(&external.package) {
                return Err(backend_error(&format!(
                    "the Lean package {} is not of the version of `{id}` that the program imports",
                    external.dir.display()
                )));
            }
            let taken = external.root == layout.root
                || layout.externals.values().any(|other| other.root == external.root);
            if taken {
                return Err(backend_error(&format!(
                    "two generated Lean libraries have the root `{}`",
                    external.root.module()
                )));
            }
            layout.externals.insert(id, external);
        }
        for external in layout.externals.values() {
            for (id, dir) in &external.dependencies {
                let same = layout.externals.get(id).is_some_and(|other| other.dir == *dir);
                if used.contains(id.as_str()) && !same {
                    return Err(external.refusal(id, "is not the copy that this package uses"));
                }
            }
        }
        Ok(layout)
    }

    pub(super) fn selected_equations(
        &self,
        core: &CoreProgram,
        fuel: &BTreeMap<String, String>,
    ) -> Result<BTreeMap<String, BTreeSet<names::Equation>>, LangError> {
        let mut selected = BTreeMap::new();
        if self.requests.is_empty() {
            return Ok(selected);
        }
        let locals = names::package_names(core, QualKey::ROOT_PKG);
        for (module, functions) in &self.requests {
            for (name, kinds) in functions {
                let key = (module.clone(), Ns::Value, name.clone());
                let canonical = locals
                    .get(&key)
                    .filter(|n| fuel.contains_key(*n))
                    .ok_or_else(|| {
                        backend_error(&format!(
                            "equations.toml: no fuel dispatcher for {module}::{name}"
                        ))
                    })?;
                for kind in kinds {
                    kind.include(selected.entry(canonical.clone()).or_default());
                }
            }
        }
        Ok(selected)
    }

    pub(super) const fn root(&self) -> &SpecRoot {
        &self.root
    }

    /// The imported package and module that hold the loader module `id`.
    pub(super) fn external(&self, id: &str) -> Option<(&External, Option<&ExternalModule>)> {
        let (package, module) = QualKey::split_module_id(id);
        let external = self.externals.get(package)?;
        Some((external, external.modules.get(module)))
    }

    /// Check that the imported modules declare what `project` refers to in them.
    ///
    /// The transitive digest of a declaration covers its package, its body and its callees. The
    /// text of a declaration also depends on the program that contains it, so the emitted lines
    /// are compared too, under the names that the package gives its declarations.
    ///
    /// Returns those names.
    ///
    /// # Errors
    /// Returns the first declaration or line that the imported package does not have.
    pub(super) fn check(
        &self,
        core: &CoreProgram,
        project: &Project,
    ) -> Result<ImportedNames, LangError> {
        let mut imported = ImportedNames::default();
        if self.externals.is_empty() {
            return Ok(imported);
        }
        let table = core.digest_table();
        for (key, qualified) in &table.qual_keys {
            let Some(external) = self.externals.get(&qualified.pkg) else {
                continue;
            };
            let reason = if matches!(key.0, Ns::Machine | Ns::Effect | Ns::Tapes | Ns::Query) {
                "depends on types that each library declares for itself"
            } else if external.digest_of(core, key, &qualified.module).map(|def| def.transitive)
                != table.defs.get(key).map(|def| def.transitive)
            {
                "differs from the declaration in that package"
            } else {
                continue;
            };
            return Err(external.refusal(&key.1, reason));
        }
        for query in &core.queries {
            let owner = core.decl_modules.get(Ns::Query, &query.name);
            if let Some((external, _)) = owner.and_then(|id| self.external(id)) {
                return Err(external.refusal(
                    &query.name,
                    "depends on types that each library declares for itself",
                ));
            }
        }
        let here: BTreeMap<&str, _> = self
            .externals
            .keys()
            .map(|id| (id.as_str(), names::package_names(core, id)))
            .collect();
        for (id, text) in project.imported_text() {
            let (package, _) = QualKey::split_module_id(id);
            let Some(external) = self.externals.get(package) else {
                continue;
            };
            let others: Vec<_> = self
                .externals
                .iter()
                .filter(|(other, _)| *other != package)
                .map(|(_, other)| &other.emitted)
                .collect();
            let exports = Exports {
                namespace: external.root.namespace(),
                names: &external.names,
                emitted: &external.emitted,
            };
            imported
                .insert(text, project.emitted(), &here[package], &exports, &others)
                .map_err(|name| external.refusal(&name, "has no counterpart in that package"))?;
        }
        for (id, text) in project.imported_text() {
            let Some((external, _)) = self.external(id) else {
                continue;
            };
            let text = imported.respell(text);
            if let Some(line) = text.lines().find(|line| !external.lines.contains(*line)) {
                return Err(external.refusal(id, &format!("lacks the line `{line}`")));
            }
        }
        Ok(imported)
    }
}

impl External {
    fn load(root: SpecRoot, dir: PathBuf, manifest: &KayoManifest) -> Result<Self, LangError> {
        let core = crate::lang::elaborate_project_or_path(&manifest.root_dir)?;
        let layout = LeanLayout::for_package(&core, root, &dir)?;
        let project = Project::emit(&core, &layout)?;
        let files = project.sources(&core);
        for EmittedFile { path, contents } in &files {
            if fs::read_to_string(dir.join(path)).ok().as_ref() != Some(contents) {
                return Err(backend_error(&format!(
                    "missing or stale generated module {}; regenerate that package first",
                    dir.join(path).display()
                )));
            }
        }
        if super::needs_builtin_span(&core) {
            return Err(backend_error(&format!(
                "{} declares its own copy of the builtin type `Span` and cannot be imported",
                dir.display()
            )));
        }
        let text: String = files.iter().map(|file| file.contents.as_str()).collect();
        let external = Self {
            modules: project.exported_modules(),
            shared_types: project.has_types(""),
            package: PackageId {
                name: manifest.name.clone(),
                version: manifest.version.clone(),
            },
            lines: names::unqualified_lines(
                &text,
                &layout
                    .externals
                    .values()
                    .map(|external| external.root.namespace())
                    .collect(),
            ),
            names: names::package_names(&core, QualKey::ROOT_PKG),
            emitted: project.into_emitted(),
            defs: core.digest_table().defs,
            dependencies: layout
                .externals
                .iter()
                .map(|(id, external)| (id.clone(), external.dir.clone()))
                .collect(),
            root: layout.root.clone(),
            dir,
        };
        for package in dependency_packages(&core) {
            if !layout.externals.contains_key(package) {
                return Err(external.refusal(package, "is a copy inside that package"));
            }
        }
        Ok(external)
    }

    /// Digest that the package has for the declaration `key` of `core` in its module `module`.
    fn digest_of(&self, core: &CoreProgram, key: &DeclKey, module: &str) -> Option<&DefDigest> {
        let source = core.decl_modules.source_name(&key.1).into_owned();
        let name = self.names.get(&(module.to_owned(), key.0, source))?;
        self.defs.get(&(key.0, name.clone()))
    }

    fn refusal(&self, name: &str, reason: &str) -> LangError {
        backend_error(&format!(
            "cannot import `{name}` from the Lean package {}: it {reason}",
            self.dir.display()
        ))
    }
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "test fixtures assert expected success directly")]
mod tests {
    use super::super::LeanBackend;
    use super::*;

    const LIB: &str = "pub enum Shape { Dot, Box(Int) }\n\
        pub const UNIT: Int = 7;\n\
        pub fn area(s: Shape) -> Int { match s { Shape::Dot => 0, Shape::Box(n) => n * n } }\n";
    const APP: &str = "import lib_pkg::main::{Shape, UNIT, area};\n\
        pub struct Tile { shape: Shape }\n\
        pub const LIMIT: Int = UNIT + 1;\n\
        pub fn cover(t: Tile) -> Int { area(t.shape) + LIMIT }\n\
        test t { cover(new Tile { shape: Shape::Box(3) }) }\n";

    struct Workspace(tempfile::TempDir);

    impl Workspace {
        /// The package `app` that depends on `lib-pkg`, with a Lean package beside each.
        fn new(required: bool) -> Self {
            let ws = Self(tempfile::tempdir().unwrap());
            let prelude = kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
                .unwrap()
                .canonicalize()
                .unwrap();
            let lakefile = |name: &str, root: &str| {
                format!(
                    "name = \"{name}\"\ndefaultTargets = [\"{root}\"]\n\
                     [[require]]\nname = \"kayo-prelude\"\npath = {prelude:?}\n\
                     [[lean_lib]]\nname = \"{root}\"\n"
                )
            };
            ws.write("lib/kayo.toml", "[package]\nname = \"lib-pkg\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n");
            ws.write("lib/main.kayo", LIB);
            ws.write("lib/lean/lakefile.toml", &lakefile("lib-proofs", "LibSpec"));
            ws.write("app/kayo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n[dependencies]\nlib-pkg = { path = \"../lib\" }\n");
            ws.write("app/main.kayo", APP);
            let mut app = lakefile("app-proofs", "Spec");
            if required {
                app.push_str("[[require]]\nname = \"lib-proofs\"\npath = \"../../lib/lean\"\n");
            }
            ws.write("app/lean/lakefile.toml", &app);
            for package in ["lib", "app"] {
                ws.write(&format!("{package}/lean/lean-toolchain"), super::super::TOOLCHAIN);
            }
            ws
        }

        fn write(&self, path: &str, text: &str) {
            let path = self.0.path().join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }

        fn core(&self, package: &str) -> CoreProgram {
            crate::lang::elaborate_project_or_path(&self.0.path().join(package)).unwrap()
        }

        fn emit(&self, package: &str, root: &str) -> Result<usize, LangError> {
            let dir = self.0.path().join(package).join("lean");
            LeanBackend::write_library(&self.core(package), SpecRoot::new(root)?, &dir)
        }

        fn sources(&self) -> String {
            let mut out = String::new();
            for entry in fs::read_dir(self.0.path().join("app/lean/Spec")).unwrap().flatten() {
                out.push_str(&fs::read_to_string(entry.path()).unwrap());
            }
            out
        }
    }

    #[test]
    fn selected_equations_are_inline_closed_and_checked_for_freshness() {
        let ws = Workspace::new(false);
        ws.write(
            "lib/main.kayo",
            "pub partial fn count(n: Int) -> Int { if n <= 0 { 0 } else { count(n - 1) } }\n",
        );
        let dir = ws.0.path().join("lib/lean");
        let path = dir.join("LibSpec/Main.lean");
        let check =
            || LeanBackend::check_library(&ws.core("lib"), SpecRoot::new("LibSpec").unwrap(), &dir);
        ws.emit("lib", "LibSpec").unwrap();
        check().unwrap();
        let original = fs::read_to_string(&path).unwrap();
        assert!(!original.contains("theorem count_"));
        ws.write(
            "lib/lean/equations.toml",
            "[main]\ncount = [\"request_run\"]\n",
        );
        check().expect_err("stale inventory");
        assert_eq!(fs::read_to_string(&path).unwrap(), original);
        ws.emit("lib", "LibSpec").unwrap();
        check().unwrap();
        let body = fs::read_to_string(path).unwrap();
        for suffix in [
            "raw_succ",
            "succ",
            "dispatch",
            "request_eval",
            "request_run",
        ] {
            assert_eq!(body.matches(&format!("theorem count_{suffix} ")).count(), 1);
        }
        assert!(!body.contains("count_return_tag"));
        assert!(!body.contains("count_zero"));
        assert!(!dir.join("LibSpec/MainEqns.lean").exists());
        ws.write("lib/lean/equations.toml", "[wrong]\ncount = [\"succ\"]\n");
        ws.emit("lib", "LibSpec").expect_err("wrong owner");
    }

    #[test]
    fn library_roots_are_checked() {
        for root in ["Spec", "IrSpec", "MiniKSpec"] {
            let expected = if root == "Spec" { "KayoSpec".to_owned() } else { format!("KayoSpec.{root}") };
            assert_eq!(SpecRoot::new(root).unwrap().namespace(), expected);
        }
        for root in ["", "spec", "A.B", "A/B", "../A", "Proofs", "KayoSpec", "KoreLean", "KayoPrelude", "Lean", "Std"] {
            assert!(SpecRoot::new(root).is_err(), "{root}");
        }
    }

    #[test]
    fn a_required_package_is_imported_and_shares_its_types() {
        let ws = Workspace::new(true);
        ws.emit("lib", "LibSpec").unwrap();
        ws.emit("app", "Spec").unwrap();
        assert_eq!(ws.emit("app", "Spec").unwrap(), 0);
        let sources = ws.sources();
        assert!(sources.contains("public import LibSpec.Main\n"));
        assert!(sources.contains("open KayoSpec.LibSpec\n"));
        for copy in ["inductive Shape", "def __kayo_fn_area", "def UNIT"] {
            assert!(!sources.contains(copy), "{copy}");
        }
        let dir = ws.0.path().join("app/lean");
        let proof = "import Spec\ndef same (s : KayoSpec.LibSpec.Shape) : KayoSpec.Tile := ⟨s⟩\n\
             theorem covers : same .Dot = { shape := .Dot } := rfl\n";
        ws.write("app/lean/Same.lean", proof);
        let lakefile = fs::read_to_string(dir.join("lakefile.toml")).unwrap();
        let lakefile = lakefile.replacen("[\"Spec\"]", "[\"Spec\", \"Same\"]", 1);
        ws.write("app/lean/lakefile.toml", &format!("{lakefile}[[lean_lib]]\nname = \"Same\"\n"));
        let mode = audit::Mode::Audit { paranoid: false };
        let summary = audit::run_with_policy(&dir, mode, &audit::AuditPolicy::default()).unwrap();
        assert!(summary.theorem_names.contains(&"covers".to_owned()));
        assert!(summary.summary_line.contains("1 required packages"), "{}", summary.summary_line);
    }

    /// Package `lib-pkg` whose modules both declare `helper`, `LIMIT` and `Mode`.
    const LIB_MAIN: &str = "import util::{twice};\n\
        pub enum Shape { Dot, Box(Int) }\n\
        pub enum Mode { Idle }\n\
        pub const LIMIT: Int = 4;\n\
        fn helper(n: Int) -> Int { n * n }\n\
        pub fn area(s: Shape) -> Int { match s { Shape::Dot => 0, Shape::Box(n) => helper(n) + twice(n) + LIMIT } }\n\
        pub fn idle(m: Mode) -> Int { match m { Mode::Idle => 0 } }\n\
        partial fn down(n: Int) -> Int { if n <= 0 { 0 } else { down(n - 2) } }\n\
        pub partial fn sink(n: Int) -> Int { down(n) }\n";
    const LIB_UTIL: &str = "pub enum Mode { On, Off(Int) }\n\
        pub const LIMIT: Int = 3;\n\
        #[decreases(n)]\n\
        fn helper(n: Int) -> Int { if n <= 0 { 0 } else { helper(n - 1) + LIMIT } }\n\
        pub fn twice(n: Int) -> Int { helper(n) + helper(n) }\n\
        pub fn mode(m: Mode) -> Int { match m { Mode::On => 1, Mode::Off(n) => n } }\n\
        partial fn down(n: Int) -> Int { if n <= 0 { 0 } else { down(n - 1) } }\n\
        pub partial fn drain(n: Int) -> Int { down(n) }\n";

    /// Emit `app` with the source `source` against a `lib-pkg` whose modules share names, and
    /// audit its Lean package with the module `Same` of the text `proof`.
    fn colliding(source: &str, proof: &str) -> (String, audit::AuditSummary) {
        let ws = Workspace::new(true);
        ws.write("lib/main.kayo", LIB_MAIN);
        ws.write("lib/util.kayo", LIB_UTIL);
        ws.write("app/main.kayo", source);
        ws.emit("lib", "LibSpec").unwrap();
        ws.emit("app", "Spec").unwrap();
        assert_eq!(ws.emit("app", "Spec").unwrap(), 0);
        ws.write("app/lean/Same.lean", proof);
        let dir = ws.0.path().join("app/lean");
        let lakefile = fs::read_to_string(dir.join("lakefile.toml")).unwrap();
        let lakefile = lakefile.replacen("[\"Spec\"]", "[\"Spec\", \"Same\"]", 1);
        ws.write("app/lean/lakefile.toml", &format!("{lakefile}[[lean_lib]]\nname = \"Same\"\n"));
        let mode = audit::Mode::Audit { paranoid: false };
        let summary = audit::run_with_policy(&dir, mode, &audit::AuditPolicy::default()).unwrap();
        (ws.sources(), summary)
    }

    #[test]
    fn a_name_shared_with_an_imported_package_denotes_its_own_declaration() {
        let ws = Workspace::new(true);
        ws.write("lib/main.kayo", &format!("{}fn helper(n: Int) -> Int {{ n * n }}\n", LIB.replace("n * n", "helper(n)")));
        ws.write("app/main.kayo", &format!("{APP}fn helper(n: Int) -> Int {{ n + UNIT }}\npub fn next(n: Int) -> Int {{ helper(n) }}\n"));
        ws.emit("lib", "LibSpec").unwrap();
        ws.emit("app", "Spec").unwrap();
        assert!(ws.sources().contains("def __kayo_fn_helper "));

        let (sources, summary) = colliding(
            "import lib_pkg::main::{Shape, area, sink};\n\
             import lib_pkg::util::{Mode, mode, LIMIT};\n\
             pub struct Tile { shape: Shape, m: Mode }\n\
             fn helper(n: Int) -> Int { n + 1 + LIMIT }\n\
             pub fn cover(t: Tile) -> Int { helper(area(t.shape)) + mode(t.m) }\n\
             partial fn down(n: Int) -> Int { if n <= 0 { 0 } else { down(n - 3) } }\n\
             pub partial fn deep(n: Int) -> Int { down(sink(n)) }\n\
             test t { cover(new Tile { shape: Shape::Box(3), m: Mode::On }) }\n",
            "import Spec\n\
             theorem mode_is_imported (t : KayoSpec.Tile) : \
             (t.m : KayoSpec.LibSpec.Mode_m4util) = t.m := rfl\n\
             theorem own_helper : KayoSpec.__kayo_fn_helper 2 = 6 := by decide\n",
        );
        assert!(sources.contains("KayoSpec.LibSpec.Mode_m4util"), "{sources}");
        assert!(sources.contains("KayoSpec.LibSpec.LIMIT_m4util"), "{sources}");
        assert!(!sources.contains("_p7lib_pkg"), "{sources}");
        assert!(summary.theorem_names.contains(&"own_helper".to_owned()));
        assert!(summary.theorem_names.contains(&"mode_is_imported".to_owned()));
    }

    #[test]
    fn a_name_shared_by_two_modules_of_an_imported_package_is_resolved() {
        // Both modules are loaded, so neither declaration keeps its source name here.
        let (sources, _) = colliding(
            "import lib_pkg::main::{Shape, area, idle, Mode};\n\
             pub fn cover(s: Shape, m: Mode) -> Int { area(s) + idle(m) }\n",
            "import Spec\n\
             theorem mode_is_imported (s : KayoSpec.LibSpec.Shape) : \
             KayoSpec.__kayo_fn_cover s .Idle = KayoSpec.__kayo_fn_cover s .Idle := rfl\n",
        );
        assert!(!sources.contains("_p7lib_pkg"), "{sources}");

        // Only `util` is loaded, so its declarations keep their source names here alone.
        let (sources, summary) = colliding(
            "import lib_pkg::util::{Mode, mode, twice, drain, LIMIT};\n\
             pub struct Knob { m: Mode }\n\
             pub fn cover(k: Knob) -> Int { mode(k.m) + twice(LIMIT) }\n\
             pub partial fn deep(n: Int) -> Int { drain(n) + LIMIT }\n",
            "import Spec\n\
             theorem mode_is_imported (k : KayoSpec.Knob) : \
             (k.m : KayoSpec.LibSpec.Mode_m4util) = k.m := rfl\n",
        );
        assert!(sources.contains("KayoSpec.LibSpec.LIMIT_m4util"), "{sources}");
        assert!(summary.theorem_names.contains(&"mode_is_imported".to_owned()));
    }

    #[test]
    fn an_identifier_of_one_function_can_end_with_the_name_of_another() {
        // `kayo_go_step` is the dispatcher step of `go`, and not an identifier of `step`.
        let ws = Workspace::new(true);
        let go = "partial fn go(n: Int) -> Int { if n <= 0 { 0 } else { go(n - 1) } }\n";
        ws.write(
            "lib/main.kayo",
            &format!("import util::{{run}};\n{go}pub partial fn all(n: Int) -> Int {{ go(run(n)) }}\n"),
        );
        ws.write(
            "lib/util.kayo",
            &format!(
                "{go}pub fn step(n: Int) -> Int {{ n + 1 }}\n\
                 pub partial fn run(n: Int) -> Int {{ go(step(n)) }}\n"
            ),
        );
        ws.write(
            "app/main.kayo",
            "import lib_pkg::util::{run, step};\n\
             pub partial fn deep(n: Int) -> Int { run(step(n)) }\n",
        );
        ws.emit("lib", "LibSpec").unwrap();
        ws.emit("app", "Spec").unwrap();
        assert!(!ws.sources().contains("kayo_go"), "{}", ws.sources());
        let dir = ws.0.path().join("app/lean");
        let mode = audit::Mode::Audit { paranoid: false };
        audit::run_with_policy(&dir, mode, &audit::AuditPolicy::default()).unwrap();
    }

    #[test]
    fn a_local_name_that_hides_a_renamed_import_is_refused() {
        let ws = Workspace::new(true);
        ws.write("lib/main.kayo", LIB_MAIN);
        ws.write("lib/util.kayo", LIB_UTIL);
        ws.write(
            "app/main.kayo",
            "import lib_pkg::util::{LIMIT};\n\
             fn shadow(LIMIT: Int) -> Int { LIMIT }\n\
             pub fn cover(n: Int) -> Int { shadow(n) + LIMIT }\n",
        );
        ws.emit("lib", "LibSpec").unwrap();
        let error = ws.emit("app", "Spec").unwrap_err().to_string();
        assert!(error.contains("`LIMIT` denotes a declaration of an imported"), "{error}");
    }

    #[test]
    fn a_dependency_without_a_required_lean_package_is_emitted() {
        let ws = Workspace::new(false);
        ws.emit("lib", "LibSpec").unwrap();
        ws.emit("app", "Spec").unwrap();
        let sources = ws.sources();
        assert!(sources.contains("inductive Shape") && !sources.contains("LibSpec"));
    }

    #[test]
    fn a_stale_or_different_upstream_library_is_refused() {
        let ws = Workspace::new(true);
        ws.emit("lib", "LibSpec").unwrap();
        ws.write("lib/main.kayo", &LIB.replace("n * n", "n + n"));
        let error = ws.emit("app", "Spec").unwrap_err().to_string();
        assert!(error.contains("stale generated module"), "{error}");

        let older = ws.core("app");
        ws.write("lib/main.kayo", LIB);
        let dir = ws.0.path().join("app/lean");
        let error = LeanBackend::write_library(&older, SpecRoot::default(), &dir)
            .unwrap_err()
            .to_string();
        assert!(error.contains("cannot import") && error.contains("differs"), "{error}");
        ws.emit("app", "Spec").unwrap();
    }

    #[test]
    fn two_libraries_with_one_root_are_refused() {
        let ws = Workspace::new(true);
        ws.emit("lib", "Spec").unwrap();
        let error = ws.emit("app", "Spec").unwrap_err().to_string();
        assert!(error.contains("have the root `Spec`"), "{error}");
    }
}
