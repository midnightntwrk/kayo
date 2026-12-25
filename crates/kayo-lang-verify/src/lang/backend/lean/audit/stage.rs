//! Clean staging of a Lean package and of the packages that it requires by path.
//!
//! An audit accepts artifacts only from a build of the sources that [`super::package_digest`]
//! covers.
//! The stage holds exactly those sources, so an artifact, a trace, a compiled configuration or a
//! package override under `.lake` of an audited package never reaches Lake.
//! The packages that Kayo ships are built in place.

use super::{
    AuditPolicy, SHIPPED_PACKAGES, TOOLCHAIN, checked_output, inputs, lake_command, proc_err,
    uses_sources_config,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Error};
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

/// Longest build of a stage. It compiles every audited module.
const BUILD_TIMEOUT: Duration = Duration::from_secs(1800);

/// Directory of the workspace that mirrors the absolute path of each staged file.
const TREE: &str = "tree";

pub(super) fn shipped_packages() -> BTreeSet<PathBuf> {
    SHIPPED_PACKAGES
        .iter()
        .filter_map(|(env, path)| kayo_process::find_repo_resource(*env, path))
        .filter_map(|dir| dir.canonicalize().ok())
        .collect()
}

/// Source file of each module of a package.
pub(super) type ModuleFiles = BTreeMap<String, PathBuf>;

/// A Lake package that an audited package requires by path.
pub(super) struct Dependency {
    pub(super) dir: PathBuf,
    pub(super) modules: ModuleFiles,
}

/// The modules of the package in `dir`.
///
/// A directory with its own Lake configuration is another package. `nested` decides whether that
/// package may be there.
///
/// # Errors
/// Fails when two source roots hold the same module: the Lake configuration then decides which
/// file is built.
pub(super) fn module_files(
    dir: &Path,
    nested: &dyn Fn(&Path) -> io::Result<()>,
) -> io::Result<ModuleFiles> {
    let roots = inputs::source_roots(dir)?;
    let mut modules = ModuleFiles::new();
    collect(dir, "", roots.reserves_tools, nested, &mut modules)?;
    for root in roots.extra {
        collect(&root, "", false, nested, &mut modules)?;
    }
    Ok(modules)
}

fn collect(
    dir: &Path,
    prefix: &str,
    skip_tools: bool,
    nested: &dyn Fn(&Path) -> io::Result<()>,
    out: &mut ModuleFiles,
) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if name == ".lake"
            || name == ".git"
            || name == "lakefile.lean"
            || (skip_tools && name == "tools")
        {
            continue;
        }
        let kind = entry.file_type()?;
        if kind.is_symlink() && path.is_dir() {
            return Err(Error::other("unsupported linked Lean directory"));
        }
        if kind.is_dir() {
            if path.join("lakefile.lean").is_file() || path.join("lakefile.toml").is_file() {
                nested(&path)?;
                continue;
            }
            collect(&path, &format!("{prefix}{name}."), false, nested, out)?;
        } else if let Some(stem) = name.strip_suffix(".lean") {
            let module = format!("{prefix}{stem}");
            let plain = |part: &str| {
                !part.is_empty()
                    && part
                        .chars()
                        .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
            };
            if !module.split('.').all(plain) {
                return Err(Error::other(format!(
                    "unsupported Lean module path {}",
                    path.display()
                )));
            }
            if let Some(other) = out.insert(module.clone(), path.clone()) {
                return Err(Error::other(format!(
                    "{} and {} both provide the module `{module}`",
                    other.display(),
                    path.display()
                )));
            }
        }
    }
    Ok(())
}

/// A manifest of a package whose requirements by path are exactly those of its configurations.
struct Resolution {
    manifest: serde_json::Map<String, Value>,
    /// Canonical directory of each package required by path, without the package itself.
    paths: BTreeMap<String, PathBuf>,
}

/// Check that Lake resolves the package in `root` from its configurations alone.
///
/// Lake takes the kind, the directory and the configuration file of a required package from the
/// manifest, and lets `.lake/package-overrides.json` replace each manifest entry.
/// It only warns when these contradict the configuration.
fn resolve(root: &Path) -> io::Result<Resolution> {
    let inputs::Requirements { mut paths, fetched } = inputs::requirements(root)?;
    paths.retain(|_, dir| dir != root);
    for dir in std::iter::once(root).chain(paths.values().map(PathBuf::as_path)) {
        if inputs::has_overrides(dir) {
            return Err(Error::other(format!(
                "{} redirects required packages",
                inputs::overrides(dir).display()
            )));
        }
    }
    let file = root.join("lake-manifest.json");
    let reject = |name: &str, reason: String| {
        Error::other(format!("{}: package `{name}` {reason}", file.display()))
    };
    let manifest: serde_json::Map<String, Value> =
        serde_json::from_slice(&fs::read(&file)?).map_err(Error::other)?;
    let mut listed = BTreeSet::new();
    let entries = match manifest.get("packages") {
        None => &[][..],
        Some(Value::Array(entries)) => entries,
        Some(_) => return Err(Error::other(format!("{}: malformed packages", file.display()))),
    };
    for entry in entries {
        let text = |field: &str| entry.get(field).and_then(Value::as_str);
        let name = inputs::bare_name(text("name").unwrap_or_default());
        if !listed.insert(name) {
            return Err(reject(name, "is listed twice".to_owned()));
        }
        if !matches!(entry.get("copy"), None | Some(Value::Null | Value::Bool(false))) {
            return Err(reject(name, "sets `copy`, so Lake reads another directory".to_owned()));
        }
        let config = match entry.get("configFile") {
            None | Some(Value::Null) => None,
            Some(Value::String(config)) => Some(Path::new(config)),
            Some(_) => return Err(reject(name, "has a malformed `configFile`".to_owned())),
        };
        let kind = text("type").unwrap_or_default();
        let default_config = match (paths.get(name), kind) {
            (Some(required), "path") => {
                let dir = root.join(text("dir").unwrap_or_default());
                let resolved = dir
                    .canonicalize()
                    .map_err(|e| reject(name, format!("is at {}: {e}", dir.display())))?;
                if resolved != *required {
                    return Err(reject(
                        name,
                        format!(
                            "is at {}, but the Lake configuration requires {}",
                            resolved.display(),
                            required.display()
                        ),
                    ));
                }
                inputs::is_default_config(required, config)
            }
            (Some(required), _) => {
                return Err(reject(
                    name,
                    format!(
                        "has the type `{kind}`, but the Lake configuration requires the path {}",
                        required.display()
                    ),
                ));
            }
            // A fetched package can require others that no local configuration names.
            (None, "git") if !fetched.is_empty() => config.is_none_or(|config| {
                ["lakefile", "lakefile.lean", "lakefile.toml"]
                    .iter()
                    .any(|name| config == Path::new(name))
            }),
            (None, _) => {
                return Err(reject(
                    name,
                    format!("has the type `{kind}`, but no Lake configuration requires it"),
                ));
            }
        };
        if !default_config {
            return Err(reject(name, "names another `configFile`".to_owned()));
        }
    }
    if let Some(name) = paths.keys().find(|name| !listed.contains(name.as_str())) {
        return Err(reject(name, "is required but not listed; run `lake update`".to_owned()));
    }
    Ok(Resolution { manifest, paths })
}

/// The packages that the audit of `root` covers in addition to `root`: all that it requires by
/// path, except those that Kayo ships.
///
/// # Errors
/// Fails when two of the packages, or one of them and `root`, provide the same module, when a
/// package has no module, and when it contains a package that nothing requires.
/// Fails too when `policy` exempts a module of a dependency from the isolation of `KoreLean`.
fn dependencies(
    root: &Path,
    modules: &ModuleFiles,
    paths: &BTreeMap<String, PathBuf>,
    policy: &AuditPolicy,
) -> io::Result<Vec<Dependency>> {
    let shipped = shipped_packages();
    let required: BTreeSet<&Path> = paths.values().map(PathBuf::as_path).collect();
    let nested = |dir: &Path| {
        if dir == root || required.contains(dir) {
            return Ok(());
        }
        Err(Error::other(format!(
            "{} has its own Lake configuration, but no package requires it",
            dir.display()
        )))
    };
    let mut providers: BTreeMap<String, &Path> =
        modules.keys().map(|module| (module.clone(), root)).collect();
    let mut found = Vec::new();
    for dir in required.iter().copied().filter(|dir| !shipped.contains(*dir)) {
        let modules = module_files(dir, &nested)?;
        if modules.is_empty() {
            return Err(Error::other(format!(
                "the required package {} has no Lean modules",
                dir.display()
            )));
        }
        for module in modules.keys() {
            if let Some(other) = providers.insert(module.clone(), dir) {
                return Err(Error::other(format!(
                    "the packages {} and {} both provide the module `{module}`",
                    other.display(),
                    dir.display()
                )));
            }
            if policy.in_kore_lean_root(module) {
                return Err(Error::other(format!(
                    "`{module}` of the required package {} cannot be under an allowed KoreLean root",
                    dir.display()
                )));
            }
        }
        found.push(Dependency {
            dir: dir.to_owned(),
            modules,
        });
    }
    Ok(found)
}

/// `path` without `.` and `..`. The parents of a sealed input are never links.
fn normalized(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

/// A copy of the sources of a package and of its requirements in a workspace without artifacts.
pub struct Stage {
    _guard: tempfile::TempDir,
    workspace: PathBuf,
    /// Canonical directory of the package that the stage copies.
    pub(super) original: PathBuf,
    /// Copy of that package.
    pub(super) package: PathBuf,
    /// Modules of the package.
    pub(super) modules: ModuleFiles,
    pub(super) dependencies: Vec<Dependency>,
    manifest: serde_json::Map<String, Value>,
    built: OnceLock<()>,
}

impl Stage {
    /// Copy the package in `dir` and the packages it requires by path.
    ///
    /// # Errors
    /// Fails when the manifest or an override makes Lake resolve a requirement differently from
    /// the Lake configurations, and when the packages do not determine the file of each module.
    pub fn prepare(dir: &Path, policy: &AuditPolicy) -> io::Result<Self> {
        let original = dir.canonicalize()?;
        let Resolution {
            mut manifest,
            paths,
        } = resolve(&original)?;
        // The package may contain examples with their own configuration. Lake builds none of their
        // modules for it, and the export rejects a module that no audited package provides.
        let modules = module_files(&original, &|_| Ok(()))?;
        let dependencies = dependencies(&original, &modules, &paths, policy)?;

        // The sandbox of `lake check` and `lake comparator` hides `/tmp` except for the project.
        let mut builder = tempfile::Builder::new();
        builder.prefix("kayo-lean-stage-");
        let guard = builder
            .tempdir_in("/var/tmp")
            .or_else(|_| builder.tempdir())?;
        let workspace = guard.path().canonicalize()?;
        let mut stage = Self {
            _guard: guard,
            package: PathBuf::new(),
            workspace,
            original,
            modules,
            dependencies,
            manifest: serde_json::Map::new(),
            built: OnceLock::new(),
        };
        stage.package = stage.mirror(&stage.original);
        let staged = stage.dependencies.iter().map(|dependency| &dependency.dir);
        for package in std::iter::once(&stage.original).chain(staged) {
            for file in inputs::sealed_inputs(package)? {
                let target = stage.mirror(&file);
                fs::create_dir_all(target.parent().unwrap_or(&stage.workspace))?;
                if !target.exists() {
                    fs::write(&target, fs::read(&file)?)?;
                }
            }
        }

        if let Some(Value::Array(entries)) = manifest.get_mut("packages") {
            for entry in entries {
                let name = entry.get("name").and_then(Value::as_str).unwrap_or_default();
                if let Some(dir) = paths.get(inputs::bare_name(name)) {
                    *entry = path_entry(name, &stage.resolved(dir));
                }
            }
        }
        for (field, value) in [("packagesDir", ".lake/packages"), ("lakeDir", ".lake")] {
            manifest.insert(field.to_owned(), value.into());
        }
        write_manifest(&stage.package, &manifest)?;
        stage.manifest = manifest;
        Ok(stage)
    }

    fn mirror(&self, path: &Path) -> PathBuf {
        let path = normalized(path);
        let relative = path.strip_prefix("/").unwrap_or(&path);
        self.workspace.join(TREE).join(relative)
    }

    /// Directory that Lake uses for the required package in `dir`: its copy, or `dir` itself for a
    /// shipped package.
    fn resolved(&self, dir: &Path) -> PathBuf {
        if self.dependencies.iter().any(|dependency| dependency.dir == dir) {
            self.mirror(dir)
        } else {
            dir.to_owned()
        }
    }

    /// `error` with the paths of the staged files replaced by those of the originals.
    pub(super) fn localize(&self, error: &Error) -> Error {
        let tree = self.workspace.join(TREE);
        Error::new(
            error.kind(),
            error.to_string().replace(&*tree.to_string_lossy(), ""),
        )
    }

    /// Lake command in `dir` that uses no artifact from outside the stage.
    fn lake(&self, dir: &Path) -> kayo_process::ProcessSpec {
        lake_command()
            .current_dir(dir)
            .env("LAKE_CACHE_DIR", self.workspace.join(".cache"))
    }

    /// Copies of the Lean sources of the audited packages.
    pub(super) fn lean_files(&self) -> io::Result<Vec<PathBuf>> {
        let mut files = BTreeSet::new();
        let dependencies = self.dependencies.iter().map(|dependency| &dependency.dir);
        for package in std::iter::once(&self.original).chain(dependencies) {
            let mut sources = Vec::new();
            super::collect_lean_files(package, &mut sources)?;
            files.extend(sources.iter().map(|file| self.mirror(file)));
        }
        Ok(files.into_iter().collect())
    }

    /// Names of the modules of the package.
    pub(super) fn module_names(&self) -> Vec<String> {
        self.modules.keys().cloned().collect()
    }

    /// Names of the modules of all audited packages, those of the package itself first.
    pub(super) fn audited_modules(&self) -> Vec<String> {
        let dependencies = self.dependencies.iter().map(|dependency| &dependency.modules);
        std::iter::once(&self.modules)
            .chain(dependencies)
            .flat_map(BTreeMap::keys)
            .cloned()
            .collect()
    }

    /// Directory of the packages that Lake fetches for the stage.
    pub(super) fn fetched(&self) -> PathBuf {
        self.package.join(".lake/packages")
    }

    /// Directory that holds the copies of all audited packages.
    pub(super) fn tree(&self) -> PathBuf {
        self.workspace.join(TREE)
    }

    /// Build every audited module from the staged sources, once.
    ///
    /// Naming each module makes Lake fail for a module that no library of its package owns.
    ///
    /// # Errors
    /// Fails for a failed build, and when Lake or Lean takes a module from another file than the
    /// one that the audit covers.
    pub(super) fn build(&self) -> io::Result<()> {
        if self.built.get().is_some() {
            return Ok(());
        }
        let modules = self.audited_modules();
        if modules.is_empty() {
            return Err(Error::other("no Lean modules found to audit"));
        }
        let mut options = Vec::new();
        if uses_sources_config(&self.package) && !self.modules.is_empty() {
            options.push("-R".to_owned());
            options.push(format!("-Ksources={}", self.module_names().join(",")));
        }
        let out = self
            .lake(&self.package)
            .timeout(BUILD_TIMEOUT)
            .args(&options)
            .arg("build")
            .args(super::module_targets(&modules))
            .run()
            .map_err(proc_err)?;
        checked_output(&out, "lake build (audited modules)")?;
        self.verify_locations(&options)?;
        let _ = self.built.set(());
        Ok(())
    }

    /// Check that Lake builds each audited module from its staged source into its own package, and
    /// that Lean loads that artifact.
    fn verify_locations(&self, options: &[String]) -> io::Result<()> {
        let dependencies = self
            .dependencies
            .iter()
            .map(|dependency| (&dependency.dir, &dependency.modules));
        let expected: Vec<(&PathBuf, &String, &PathBuf)> =
            std::iter::once((&self.original, &self.modules))
                .chain(dependencies)
                .flat_map(|(dir, modules)| {
                    modules.iter().map(move |(module, file)| (dir, module, file))
                })
                .collect();
        let out = self
            .lake(&self.package)
            .timeout(BUILD_TIMEOUT)
            .args(options)
            .arg("query")
            .args(
                expected
                    .iter()
                    .flat_map(|(_, module, _)| [format!("+{module}:lean"), format!("+{module}:olean")]),
            )
            .run()
            .map_err(proc_err)?;
        checked_output(&out, "lake query (audited modules)")?;
        let stdout = out.stdout_lossy();
        let lines: Vec<&str> = stdout.lines().collect();
        if lines.len() != 2 * expected.len() {
            return Err(Error::other(format!(
                "lake query located {} files of {} modules",
                lines.len(),
                expected.len()
            )));
        }
        let search_path = super::lake_lean_path(&self.package)?;
        let search_path: Vec<PathBuf> = std::env::split_paths(&search_path).collect();
        for ((dir, module, file), [lean, olean]) in expected.into_iter().zip(lines.as_chunks().0) {
            let source = Path::new(lean).canonicalize()?;
            // An absolute `srcDir` names the original file, which the digest covers too.
            if source != self.mirror(file) && source != file.canonicalize()? {
                return Err(Error::other(format!(
                    "Lake builds the module `{module}` from {} instead of {}",
                    source.display(),
                    file.display()
                )));
            }
            let olean = Path::new(olean).canonicalize()?;
            if !olean.starts_with(self.mirror(dir)) {
                return Err(Error::other(format!(
                    "Lake builds the module `{module}` into {}, outside the package {}",
                    olean.display(),
                    dir.display()
                )));
            }
            let relative = format!("{}.olean", module.replace('.', "/"));
            let loaded = search_path
                .iter()
                .map(|library| library.join(&relative))
                .find(|candidate| candidate.exists())
                .ok_or_else(|| {
                    Error::other(format!("`{module}` is not on the Lean search path"))
                })?
                .canonicalize()?;
            if loaded != olean {
                return Err(Error::other(format!(
                    "{} shadows the module `{module}` of the package {}",
                    loaded.display(),
                    dir.display()
                )));
            }
        }
        Ok(())
    }

    /// Turn the workspace into a package that requires the package `prelude` from `trusted` and
    /// the staged package under the name `target`, and return its directory.
    pub(super) fn enclosing_workspace(
        &self,
        (prelude, trusted): (&str, &Path),
        target: &str,
        lakefile: &str,
    ) -> io::Result<&Path> {
        let mut packages = vec![path_entry(prelude, trusted), path_entry(target, &self.package)];
        if let Some(Value::Array(entries)) = self.manifest.get("packages") {
            packages.extend(entries.iter().filter_map(|entry| {
                let name = entry.get("name").and_then(Value::as_str)?;
                (inputs::bare_name(name) != prelude).then(|| entry.clone())
            }));
        }
        let mut manifest = self.manifest.clone();
        manifest.remove("name");
        manifest.insert("packages".to_owned(), Value::Array(packages));
        manifest.insert(
            "packagesDir".to_owned(),
            self.fetched().to_string_lossy().into(),
        );
        write_manifest(&self.workspace, &manifest)?;
        fs::write(self.workspace.join("lean-toolchain"), format!("{TOOLCHAIN}\n"))?;
        fs::write(self.workspace.join("lakefile.lean"), lakefile)?;
        Ok(&self.workspace)
    }
}

fn path_entry(name: &str, dir: &Path) -> Value {
    serde_json::json!({
        "type": "path",
        "scope": "",
        "name": format!("«{}»", inputs::bare_name(name)),
        "manifestFile": "lake-manifest.json",
        "inherited": false,
        "dir": dir.to_string_lossy(),
        "configFile": "lakefile",
    })
}

fn write_manifest(dir: &Path, manifest: &serde_json::Map<String, Value>) -> io::Result<()> {
    let text = serde_json::to_string_pretty(manifest).map_err(Error::other)?;
    fs::write(dir.join("lake-manifest.json"), text)
}
