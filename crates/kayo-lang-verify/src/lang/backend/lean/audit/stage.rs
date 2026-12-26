//! Clean staging of a Lean package and of the packages that it requires by path.
//!
//! An audit accepts artifacts only from a build of the sources that [`super::package_digest`]
//! covers.
//! The stage holds exactly those sources, so an artifact, a trace, a compiled configuration or a
//! package override under `.lake` of an audited package never reaches Lake.
//! No Lake configuration of an audited package reaches it either: [`super::config`] writes a
//! declarative one.
//!
//! Lean runs code of a module while it builds it, so every build runs in the sandbox, and in an
//! order that keeps the artifacts with trusted statements out of reach of handwritten modules:
//! 1. the modules of each package that Kayo ships, in place, from a workspace with only that
//!    package and its requirements;
//! 2. the generated modules;
//! 3. the challenge of a comparison and the modules that it imports;
//! 4. the other handwritten modules.
//!
//! All artifacts of the earlier steps are read-only in each step. A shipped package is writable
//! only in its own build.
//!
//! Before the first step, [`Stage::check_providers`] reads the configurations that Lake loads and
//! fails when they do not determine the file of each module.
//!
//! The digests of those artifacts are checked again before each use of the build.

use super::{
    AuditPolicy, GENERATED, SHIPPED_PACKAGES, SpecRoot, TOOLCHAIN, checked_output, config, inputs,
    lake_command, lean_code, private_cache, proc_err, providers, refine, toolchain_bin,
    uses_sources_config,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io::{self, Error};
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

/// Longest build of a stage. It compiles every audited module.
const BUILD_TIMEOUT: Duration = Duration::from_secs(1800);

/// Library directory of a staged package. The staged configuration does not relocate it.
const LIBRARY: &str = ".lake/build/lib/lean";

/// Directory of a staged package that a build can write.
const BUILD: &str = ".lake/build";

/// Commands, tactics and terms that run code of a module while Lean builds it, or that change how
/// Lean reads the rest of the module. No generated module contains one.
const METAPROGRAMS: [&str; 27] = [
    "run_cmd",
    "run_elab",
    "run_meta",
    "run_tac",
    "by_elab",
    "eval%",
    "initialize",
    "builtin_initialize",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "simproc",
    "dsimproc",
    "simproc_decl",
    "dsimproc_decl",
    "binder_predicate",
    "attribute",
    "unsafe",
];

/// Attributes that a generated module can use. Others can register code that Lean runs.
const ATTRIBUTES: [&str; 6] = ["expose", "simp", "ext", "grind", "reducible", "instance"];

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

/// A package that Lake would clone with Git.
struct Remote {
    name: String,
    url: String,
    rev: String,
    /// Directory of the package in the repository.
    sub_dir: PathBuf,
}

/// Whether a required package name contains only plain filename characters (no path separators or
/// leading dot).
fn is_safe_package_name(name: &str) -> bool {
    let plain = |c: char| c.is_alphanumeric() || matches!(c, '_' | '-' | '.');
    !name.is_empty() && !name.starts_with('.') && name.chars().all(plain)
}

impl Remote {
    /// The package that a manifest entry of the type `git` names.
    fn parse(name: &str, entry: &Value) -> Result<Self, String> {
        let text = |field: &str| entry.get(field).and_then(Value::as_str);
        if !is_safe_package_name(name) {
            return Err("has an unsupported name".to_owned());
        }
        let rev = text("rev").unwrap_or_default();
        if rev.len() < 40 || !rev.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("has no full commit in `rev`".to_owned());
        }
        let sub_dir = PathBuf::from(text("subDir").unwrap_or_default());
        if inputs::leaves_package(&sub_dir) {
            return Err("has a `subDir` outside its repository".to_owned());
        }
        Ok(Self {
            name: name.to_owned(),
            url: text("url").ok_or("has no `url`")?.to_owned(),
            rev: rev.to_owned(),
            sub_dir,
        })
    }

    /// Clone the package below `packages` and return its directory, without the build and the
    /// overrides that the repository may contain. `base` resolves a relative URL.
    fn fetch(&self, packages: &Path, base: &Path) -> io::Result<PathBuf> {
        let repository = packages.join(&self.name);
        let git = |args: &[&str]| {
            let out = kayo_process::ProcessSpec::new("git")
                .args(["-c", "core.hooksPath=/dev/null"])
                .args(args)
                .current_dir(base)
                .env("GIT_TERMINAL_PROMPT", "0")
                .timeout(BUILD_TIMEOUT)
                .run()
                .map_err(proc_err)?;
            checked_output(&out, &format!("git (required package `{}`)", self.name))
        };
        let target = repository.to_string_lossy();
        git(&["clone", "--quiet", "--no-checkout", "--", &self.url, &target])?;
        git(&["-C", &target, "checkout", "--quiet", "--detach", &self.rev])?;
        let package = repository.join(&self.sub_dir).canonicalize()?;
        if !package.starts_with(packages.canonicalize()?.join(&self.name)) {
            return Err(Error::other(format!(
                "the package `{}` is outside its repository",
                self.name
            )));
        }
        remove(&package.join(".lake"))?;
        Ok(package)
    }
}

/// Remove `path`, whatever it is. A link is not followed.
fn remove(path: &Path) -> io::Result<()> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_dir() => fs::remove_dir_all(path),
        Ok(_) => fs::remove_file(path),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e),
    }
}

/// A manifest of a package whose requirements by path are exactly those of its configurations.
struct Resolution {
    manifest: serde_json::Map<String, Value>,
    /// Canonical directory of each package required by path, without the package itself.
    paths: BTreeMap<String, PathBuf>,
    remotes: Vec<Remote>,
}

fn validate_path_requirements(root: &Path, paths: &BTreeMap<String, PathBuf>) -> io::Result<()> {
    for name in paths.keys() {
        if !is_safe_package_name(name) {
            return Err(Error::other(format!(
                "{}: required package `{name}` has an unsupported name",
                root.display()
            )));
        }
    }
    for dir in std::iter::once(root).chain(paths.values().map(PathBuf::as_path)) {
        if inputs::has_overrides(dir) {
            return Err(Error::other(format!(
                "{} redirects required packages",
                inputs::overrides(dir).display()
            )));
        }
    }
    Ok(())
}

/// Check that Lake resolves the package in `root` from its configurations alone.
///
/// Lake takes the kind, the directory and the configuration file of a required package from the
/// manifest, and lets `.lake/package-overrides.json` replace each manifest entry.
/// It only warns when these contradict the configuration.
fn resolve(root: &Path) -> io::Result<Resolution> {
    let inputs::Requirements { mut paths, fetched } = inputs::requirements(root)?;
    paths.retain(|_, dir| dir != root);
    validate_path_requirements(root, &paths)?;
    let file = root.join("lake-manifest.json");
    let reject = |name: &str, reason: String| {
        Error::other(format!("{}: package `{name}` {reason}", file.display()))
    };
    let manifest: serde_json::Map<String, Value> =
        serde_json::from_slice(&fs::read(&file)?).map_err(Error::other)?;
    let mut listed = BTreeSet::new();
    let mut remotes = Vec::new();
    let entries = match manifest.get("packages") {
        None => &[][..],
        Some(Value::Array(entries)) => entries,
        Some(_) => return Err(Error::other(format!("{}: malformed packages", file.display()))),
    };
    for entry in entries {
        let text = |field: &str| entry.get(field).and_then(Value::as_str);
        let name = inputs::bare_name(text("name").unwrap_or_default());
        if !is_safe_package_name(name) {
            return Err(reject(name, "has an unsupported name".to_owned()));
        }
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
            (None, "git") if !fetched.is_empty() => {
                remotes.push(Remote::parse(name, entry).map_err(|reason| reject(name, reason))?);
                config.is_none_or(|config| {
                    ["lakefile", "lakefile.lean", "lakefile.toml"]
                        .iter()
                        .any(|name| config == Path::new(name))
                })
            }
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
    Ok(Resolution {
        manifest,
        paths,
        remotes,
    })
}

/// Top-level modules of the pinned toolchain.
fn toolchain_roots() -> io::Result<BTreeSet<String>> {
    let library = toolchain_bin()?.with_file_name("lib").join("lean");
    let mut roots = BTreeSet::new();
    for entry in fs::read_dir(&library)? {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if let Some(module) = name.strip_suffix(".olean") {
            roots.insert(module.to_owned());
        } else if entry.path().is_dir() {
            roots.insert(name);
        }
    }
    if !roots.contains("Init") {
        return Err(Error::other(format!("{} has no module `Init`", library.display())));
    }
    Ok(roots)
}

/// The packages that `root` requires by path: those that its audit covers, and those that Kayo
/// ships.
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
) -> io::Result<(Vec<Dependency>, Vec<Dependency>)> {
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
    let (mut found, mut trusted) = (Vec::new(), Vec::new());
    for dir in required.iter().copied() {
        let ships = shipped.contains(dir);
        let modules = if ships {
            library_modules(dir)?
        } else {
            module_files(dir, &nested)?
        };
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
            if !ships && policy.in_kore_lean_root(module) {
                return Err(Error::other(format!(
                    "`{module}` of the required package {} cannot be under an allowed KoreLean root",
                    dir.display()
                )));
            }
        }
        let list = if ships { &mut trusted } else { &mut found };
        list.push(Dependency {
            dir: dir.to_owned(),
            modules,
        });
    }
    Ok((found, trusted))
}

/// The modules of the package in `dir` that another package can import: all but the roots of
/// executables.
fn library_modules(dir: &Path) -> io::Result<ModuleFiles> {
    let mut modules = module_files(dir, &|_| Ok(()))?;
    for root in inputs::executable_roots(dir)? {
        modules.remove(&root);
    }
    Ok(modules)
}

/// Modules that the header of the Lean source `src` imports.
fn imports(src: &str) -> Vec<String> {
    let code = lean_code(src, false);
    let mut words = code.split_whitespace();
    let mut found = Vec::new();
    while let Some(word) = words.next() {
        match word {
            "module" | "prelude" | "public" | "private" | "meta" => {}
            "import" => match words.next() {
                Some("all") => found.extend(words.next().map(str::to_owned)),
                Some(module) => found.push(module.to_owned()),
                None => {}
            },
            _ => break,
        }
    }
    found
}

/// The first token of `src` that runs code while Lean builds the module.
///
/// A keyword is an identifier only between `«»` or after a dot.
fn metaprogram(src: &str) -> Option<String> {
    // `lean_code` drops the quotes that tell an identifier from a keyword. A quoted plain name
    // means the same inside a string or a comment, so no other token changes.
    let mut code = String::new();
    let mut rest = src;
    while let Some((before, quoted)) = rest.split_once('«') {
        code.push_str(before);
        let name = quoted.split_once('»').map_or("", |(name, _)| name);
        let plain = !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_');
        code.push_str(if plain { "_" } else { "«" });
        rest = if plain { &quoted[name.len()..] } else { quoted };
        if plain {
            code.push_str(name);
            rest = rest.strip_prefix('»').unwrap_or(rest);
        }
    }
    code.push_str(rest);
    let code = lean_code(&code, true);
    for list in code.split("@[").skip(1) {
        let list = list.split(']').next().unwrap_or(list);
        for attribute in list.split(',') {
            let mut words = attribute.split_whitespace();
            let name = words.find(|word| !["scoped", "local"].contains(word));
            let name = name.unwrap_or_default();
            if !ATTRIBUTES.contains(&name.split('(').next().unwrap_or(name)) {
                return Some(format!("@[{}]", attribute.trim()));
            }
        }
    }
    let mut before = ' ';
    let mut at = 0;
    while let Some(first) = code[at..].chars().next() {
        let word = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '%');
        let tail = &code[at + first.len_utf8()..];
        let len = tail.find(|c| !word(c)).unwrap_or(tail.len());
        let command = first == '#' && tail.starts_with(|c: char| c.is_ascii_alphabetic());
        if !word(first) && !command {
            before = first;
            at += first.len_utf8();
            continue;
        }
        let token = &code[at..at + first.len_utf8() + len];
        if command || (before != '.' && METAPROGRAMS.contains(&token)) {
            return Some(token.to_owned());
        }
        before = 'x';
        at += token.len();
    }
    None
}

/// Every regular file under `dir`.
///
/// # Errors
/// Fails for a link and for a special file.
fn regular_files(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    for entry in entries {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_dir() {
            regular_files(&entry.path(), out)?;
        } else if kind.is_file() {
            out.push(entry.path());
        } else {
            return Err(Error::other(format!(
                "the build entry {} is not a regular file",
                entry.path().display()
            )));
        }
    }
    Ok(())
}

fn digest(path: &Path) -> io::Result<blake3::Hash> {
    let mut hasher = blake3::Hasher::new();
    io::copy(&mut fs::File::open(path)?, &mut hasher)?;
    Ok(hasher.finalize())
}

/// Files that a build of the module `module` can leave in the library directory `library`.
fn artifacts(library: &Path, module: &str) -> impl Iterator<Item = PathBuf> {
    let stem = library.join(module.replace('.', "/"));
    ["olean", "olean.server", "olean.private"]
        .into_iter()
        .map(move |suffix| PathBuf::from(format!("{}.{suffix}", stem.display())))
}

/// `path` without `.` and `..`. The parents of a sealed input are never links.
pub(super) fn normalized(path: &Path) -> PathBuf {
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
    /// Packages that Kayo ships, in place.
    shipped: Vec<Dependency>,
    /// Packages that the stage cloned.
    remotes: Vec<Dependency>,
    /// Directory that Lake uses for each required package, by name.
    packages: BTreeMap<String, PathBuf>,
    manifest: serde_json::Map<String, Value>,
    built: OnceLock<Build>,
}

/// A finished build of a stage.
struct Build {
    /// Search path of Lean in the stage.
    lean_path: String,
    /// Digests of the artifacts that no handwritten module may change.
    sealed: BTreeMap<PathBuf, blake3::Hash>,
}

/// Modules that are built and sealed, and the digests of all sealed artifacts.
struct Trusted {
    modules: BTreeSet<String>,
    sealed: BTreeMap<PathBuf, blake3::Hash>,
}

/// The build of one package that Kayo ships.
struct ShippedBuild {
    dir: PathBuf,
    /// Modules to build.
    modules: Vec<String>,
    /// Directories of the package and of all packages that it requires.
    members: BTreeSet<PathBuf>,
    /// Those of the members that Kayo does not ship.
    audited: Vec<PathBuf>,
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
            remotes,
        } = resolve(&original)?;
        // The package may contain examples with their own configuration. Lake builds none of their
        // modules for it, and the export rejects a module that no audited package provides.
        let modules = module_files(&original, &|_| Ok(()))?;
        let (dependencies, shipped) = dependencies(&original, &modules, &paths, policy)?;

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
            shipped,
            remotes: Vec::new(),
            packages: BTreeMap::new(),
            manifest: serde_json::Map::new(),
            built: OnceLock::new(),
        };
        stage.package = stage.mirror(&stage.original);
        fs::create_dir_all(stage.cache())?;
        for package in stage.audited_packages().map(|(dir, _)| dir) {
            for file in inputs::sealed_inputs(package)? {
                if file.file_name().is_some_and(|name| name == "lakefile.lean") {
                    continue;
                }
                let target = stage.mirror(&file);
                fs::create_dir_all(target.parent().unwrap_or(&stage.workspace))?;
                if !target.exists() {
                    fs::write(&target, fs::read(&file)?)?;
                }
            }
        }

        let mut packages: BTreeMap<String, PathBuf> = paths
            .iter()
            .map(|(name, dir)| (name.clone(), stage.resolved(dir)))
            .collect();
        fs::create_dir_all(stage.fetched())?;
        for remote in &remotes {
            let dir = remote.fetch(&stage.fetched(), &stage.original)?;
            let modules = library_modules(&dir)?;
            stage.refuse_shadows(&remote.name, &modules)?;
            packages.insert(remote.name.clone(), dir.clone());
            stage.remotes.push(Dependency { dir, modules });
        }
        stage.write_configurations(&packages)?;

        if let Some(Value::Array(entries)) = manifest.get_mut("packages") {
            for entry in entries {
                let name = entry.get("name").and_then(Value::as_str).unwrap_or_default();
                if let Some(dir) = packages.get(inputs::bare_name(name)) {
                    *entry = path_entry(name, dir);
                }
            }
        }
        for (field, value) in [("packagesDir", ".lake/packages"), ("lakeDir", ".lake")] {
            manifest.insert(field.to_owned(), value.into());
        }
        write_manifest(&stage.package, &manifest)?;
        stage.manifest = manifest;
        stage.packages = packages;
        Ok(stage)
    }

    /// Give each staged package a declarative configuration that requires `packages`.
    fn write_configurations(&self, packages: &BTreeMap<String, PathBuf>) -> io::Result<()> {
        let package = |name: &str| packages.get(name).cloned();
        for (dir, _) in self.audited_packages() {
            let mut options = Vec::new();
            if *dir == self.original && uses_sources_config(dir) && !self.modules.is_empty() {
                options.push(format!("-Ksources={}", self.module_names().join(",")));
            }
            let placement = config::Placement {
                source: &|source| self.mirror(source),
                package: &package,
            };
            let text = config::declarative(dir, &options, &placement)?;
            fs::write(self.mirror(dir).join("lakefile.toml"), text)?;
        }
        for remote in &self.remotes {
            let placement = config::Placement {
                source: &Path::to_owned,
                package: &package,
            };
            let text = config::declarative(&remote.dir, &[], &placement)?;
            for name in ["lakefile.lean", "lakefile.toml", ".lake"] {
                remove(&remote.dir.join(name))?;
            }
            fs::write(remote.dir.join("lakefile.toml"), text)?;
        }
        Ok(())
    }

    /// Fail when a module of the package `name`, fetched to `fetched`, is also one of an audited or
    /// shipped package.
    fn refuse_shadows(&self, name: &str, modules: &ModuleFiles) -> io::Result<()> {
        let shipped = self.shipped.iter().map(|package| (&package.dir, &package.modules));
        for (dir, own) in self.audited_packages().chain(shipped) {
            if let Some(module) = modules.keys().find(|module| own.contains_key(*module)) {
                return Err(Error::other(format!(
                    "the packages {} and `{name}` both provide the module `{module}`",
                    dir.display()
                )));
            }
        }
        Ok(())
    }

    /// Original directory and modules of each audited package, the package itself first.
    fn audited_packages(&self) -> impl Iterator<Item = (&PathBuf, &ModuleFiles)> {
        let dependencies = self
            .dependencies
            .iter()
            .map(|dependency| (&dependency.dir, &dependency.modules));
        std::iter::once((&self.original, &self.modules)).chain(dependencies)
    }

    /// Directory in the stage and modules of each package that the stage contains.
    fn staged_packages(&self) -> impl Iterator<Item = (PathBuf, &ModuleFiles)> {
        let remotes = self
            .remotes
            .iter()
            .map(|remote| (remote.dir.clone(), &remote.modules));
        self.audited_packages()
            .map(|(dir, modules)| (self.mirror(dir), modules))
            .chain(remotes)
    }

    /// Directory of an artifact cache that stays empty.
    fn cache(&self) -> PathBuf {
        self.workspace.join(".cache")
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

    /// Environment in which Lake uses no artifact from outside the stage.
    fn lake_env(&self) -> Vec<(String, OsString)> {
        let threads = kayo_process::env_config::lean_num_threads();
        let mut env = private_cache(self.cache());
        env.extend(threads.map(|threads| ("LEAN_NUM_THREADS".to_owned(), threads)));
        env
    }

    /// Lake command in the directory `dir` of the stage, outside the sandbox.
    ///
    /// Only `lake check` and `lake comparator` may run so: they load no configuration, and have
    /// their own sandbox.
    pub(super) fn lake(&self, dir: &Path) -> kayo_process::ProcessSpec {
        self.lake_env()
            .into_iter()
            .fold(lake_command().current_dir(dir), |spec, (name, value)| spec.env(name, value))
    }

    /// [`Self::lake`] for a command that reads the artifacts of the build, after a check of those
    /// with trusted statements.
    pub(super) fn sealed_lake(&self, dir: &Path) -> io::Result<kayo_process::ProcessSpec> {
        self.verify_sealed("before a check by Lake")?;
        Ok(self.lake(dir))
    }

    /// Run Lake in the directory `dir` of the stage in the sandbox, where only `writable` can
    /// change, and not `sealed` inside it. Returns the standard output.
    fn sandboxed(
        &self,
        dir: &Path,
        label: &str,
        args: &[String],
        writable: Vec<PathBuf>,
        sealed: Vec<PathBuf>,
    ) -> io::Result<String> {
        for dir in &writable {
            fs::create_dir_all(dir)?;
        }
        let mounts = refine::LakeMounts {
            readable: self.readable(),
            writable,
            sealed,
            env: self.lake_env(),
            ..refine::LakeMounts::default()
        };
        let lake = toolchain_bin()?.join("lake");
        let (spec, _) = refine::sandboxed_command(dir, &lake, args, &[], &self.cache(), &mounts)?;
        let out = spec.timeout(BUILD_TIMEOUT).run().map_err(proc_err)?;
        checked_output(&out, label)?;
        Ok(out.stdout_lossy())
    }

    /// Directories that a command for the stage reads.
    fn readable(&self) -> Vec<PathBuf> {
        let shipped = self.shipped.iter().map(|package| package.dir.clone());
        std::iter::once(self.workspace.clone()).chain(shipped).collect()
    }

    /// Command of the toolchain executable `tool` that reads the artifacts of the build, in the
    /// sandbox with nothing writable, after a check of those with trusted statements. It can also
    /// read `inputs`, and has the environment `env`.
    pub(super) fn exporter(
        &self,
        tool: &str,
        args: &[String],
        inputs: &[&Path],
        env: Vec<(String, OsString)>,
    ) -> io::Result<kayo_process::ProcessSpec> {
        self.verify_sealed("before the export")?;
        let mut readable = self.readable();
        readable.extend(inputs.iter().filter(|input| input.exists()).map(|&input| input.to_owned()));
        let mounts = refine::LakeMounts {
            readable,
            env,
            ..refine::LakeMounts::default()
        };
        let tool = toolchain_bin()?.join(tool);
        let (spec, _) =
            refine::sandboxed_command(&self.package, &tool, args, &[], &self.cache(), &mounts)?;
        Ok(spec)
    }

    /// Copies of the Lean sources of the audited packages.
    pub(super) fn lean_files(&self) -> io::Result<Vec<PathBuf>> {
        let mut files = BTreeSet::new();
        for (package, _) in self.audited_packages() {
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
        self.audited_packages()
            .flat_map(|(_, modules)| modules.keys())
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
    /// Fails for a failed build, when Lake or Lean takes a module from another file than the one
    /// that the audit covers, and when a handwritten module changes an artifact that is not its
    /// own.
    pub(super) fn build(&self) -> io::Result<()> {
        self.build_steps(None)
    }

    /// [`Self::build`] for a comparison of the module `solution` with the module `challenge`.
    /// The challenge and its imports are built and sealed before any other handwritten module.
    ///
    /// # Errors
    /// Fails for the reasons of [`Self::build`], when one of the two is not an audited module, and
    /// when the challenge imports the solution.
    pub(super) fn build_against(&self, challenge: &str, solution: &str) -> io::Result<()> {
        self.build_steps(Some((challenge, solution)))?;
        self.require_sealed(challenge)
    }

    fn build_steps(&self, comparison: Option<(&str, &str)>) -> io::Result<()> {
        if self.built.get().is_some() {
            return Ok(());
        }
        let modules = self.audited_modules();
        if modules.is_empty() {
            return Err(Error::other("no Lean modules found to audit"));
        }
        let generated = self.generated_modules()?;
        let challenge = match comparison {
            Some((challenge, solution)) => self.challenge_modules(challenge, solution)?,
            None => BTreeSet::new(),
        };
        let shipped = self.shipped_modules()?;
        self.check_providers(&shipped, &generated, &challenge)?;
        let lean_path = self.locate()?;

        let mut packages = self.shipped_packages(&shipped)?;
        let mixed = packages.split_off(packages.partition_point(|package| package.audited.is_empty()));
        let mut shipped_index = 0usize;
        for package in &packages {
            self.build_shipped(shipped_index, package)?;
            shipped_index += 1;
        }
        let ready: Vec<String> =
            packages.into_iter().flat_map(|package| package.modules).collect();
        let mut trusted = Trusted {
            modules: BTreeSet::new(),
            sealed: self.seal(&ready)?,
        };
        if !mixed.is_empty() {
            let support = self.shipped_support(&mixed, &generated)?;
            self.build_trusted("generated", support, &ready, &mut trusted)?;
            for package in &mixed {
                self.build_shipped(shipped_index, package)?;
                shipped_index += 1;
            }
            self.reseal("shipped", &shipped, &mut trusted)?;
        }
        self.build_trusted("generated", generated, &shipped, &mut trusted)?;
        self.build_trusted("challenge", challenge, &shipped, &mut trusted)?;
        self.build_staged("audited", &modules, &trusted)?;

        let build = Build {
            lean_path,
            sealed: trusted.sealed,
        };
        build.verify("the build of the handwritten modules")?;
        self.verify_artifacts(&build.lean_path, &shipped)?;
        let _ = self.built.set(build);
        Ok(())
    }

    /// Build `modules` in the stage, where the artifacts in `trusted` and all shipped packages are
    /// read-only.
    fn build_staged(&self, step: &str, modules: &[String], trusted: &Trusted) -> io::Result<()> {
        if modules.is_empty() {
            return Ok(());
        }
        let mut args = vec!["build".to_owned()];
        args.extend(super::module_targets(modules));
        let writable = self.staged_packages().map(|(dir, _)| dir.join(BUILD)).collect();
        let sealed = self.sealed_mounts(&trusted.modules, trusted.sealed.keys());
        let label = format!("lake build ({step} modules)");
        self.sandboxed(&self.package, &label, &args, writable, sealed)?;
        Ok(())
    }

    /// Build those of `modules` that `trusted` lacks, and add them to it. `shipped` are the
    /// shipped modules that are already built.
    fn build_trusted(
        &self,
        step: &str,
        modules: BTreeSet<String>,
        shipped: &[String],
        trusted: &mut Trusted,
    ) -> io::Result<()> {
        let names: Vec<String> = modules.difference(&trusted.modules).cloned().collect();
        self.build_staged(step, &names, trusted)?;
        self.reseal(step, shipped, trusted)?;
        trusted.modules.extend(modules);
        Ok(())
    }

    /// Seal the artifacts that the step `step` added.
    ///
    /// # Errors
    /// Fails when the step changed an artifact that was already sealed.
    fn reseal(&self, step: &str, shipped: &[String], trusted: &mut Trusted) -> io::Result<()> {
        let now = self.seal(shipped)?;
        if let Some((path, _)) =
            trusted.sealed.iter().find(|(path, hash)| now.get(*path) != Some(hash))
        {
            return Err(Error::other(format!(
                "the build of the {step} modules changed {}",
                path.display()
            )));
        }
        trusted.sealed = now;
        Ok(())
    }

    /// The packages that provide the shipped modules `needed`, each after those that it requires,
    /// and those with a requirement that Kayo does not ship last.
    fn shipped_packages(&self, needed: &[String]) -> io::Result<Vec<ShippedBuild>> {
        let mut builds = Vec::new();
        for package in &self.shipped {
            let modules: Vec<String> =
                needed.iter().filter(|name| package.modules.contains_key(*name)).cloned().collect();
            if modules.is_empty() {
                continue;
            }
            let required = inputs::requirements(&package.dir)?;
            if let Some(name) = required.fetched.first() {
                return Err(Error::other(format!(
                    "the shipped package {} requires the remote package `{name}`",
                    package.dir.display()
                )));
            }
            let mut members: BTreeSet<PathBuf> =
                required.paths.values().map(|dir| self.resolved(dir)).collect();
            members.insert(package.dir.clone());
            let ships = |dir: &PathBuf| self.shipped.iter().any(|package| package.dir == *dir);
            let audited = members.iter().filter(|dir| !ships(dir)).cloned().collect();
            builds.push(ShippedBuild {
                dir: package.dir.clone(),
                modules,
                members,
                audited,
            });
        }
        builds.sort_by_key(|build| (!build.audited.is_empty(), build.members.len()));
        Ok(builds)
    }

    /// The generated modules that the shipped packages `builds` import, directly or through
    /// others.
    ///
    /// # Errors
    /// Fails when they import another module that Kayo does not ship: its code would run while the
    /// artifacts of a shipped package are writable.
    fn shipped_support(
        &self,
        builds: &[ShippedBuild],
        generated: &BTreeSet<String>,
    ) -> io::Result<BTreeSet<String>> {
        let mut support = BTreeSet::new();
        for package in &self.shipped {
            let built = builds.iter().filter(|build| build.dir == package.dir);
            for module in built.flat_map(|build| &build.modules) {
                let Some(file) = package.modules.get(module) else {
                    continue;
                };
                for import in imports(&fs::read_to_string(file)?) {
                    support.extend(self.import_closure(&import)?.into_keys());
                }
            }
        }
        if let Some(module) = support.iter().find(|module| !generated.contains(*module)) {
            return Err(Error::other(format!(
                "a shipped package imports `{module}`, which is not generated"
            )));
        }
        Ok(support)
    }

    /// Build a shipped package in place, from a workspace with only the package and its
    /// requirements, where no other package is writable.
    fn build_shipped(&self, index: usize, build: &ShippedBuild) -> io::Result<()> {
        let names = self.packages.iter().filter(|(_, dir)| build.members.contains(*dir));
        let members: Vec<(&String, &PathBuf)> = names.collect();
        let name = members
            .iter()
            .find(|(_, dir)| **dir == build.dir)
            .map(|(name, _)| name.as_str())
            .ok_or_else(|| Error::other(format!("{} is not required", build.dir.display())))?;
        let workspace = self.workspace.join("shipped").join(format!("pkg-{index}"));
        fs::create_dir_all(&workspace)?;
        fs::write(workspace.join("lean-toolchain"), format!("{TOOLCHAIN}\n"))?;
        let requirements: Vec<Value> = members
            .iter()
            .map(|(name, dir)| serde_json::json!({ "name": name, "path": dir }))
            .collect();
        let config = serde_json::json!({ "name": "kayo-shipped", "require": requirements });
        let config = toml::to_string(&config).map_err(Error::other)?;
        fs::write(workspace.join("lakefile.toml"), config)?;
        let packages: Vec<Value> =
            members.iter().map(|(name, dir)| path_entry(name, dir)).collect();
        let manifest = serde_json::json!({
            "version": "1.3.0",
            "packagesDir": ".lake/packages",
            "packages": packages,
            "name": "«kayo-shipped»",
            "lakeDir": ".lake",
            "fixedToolchain": false,
        });
        fs::write(workspace.join("lake-manifest.json"), manifest.to_string())?;

        let mut args = vec!["build".to_owned()];
        args.extend(super::module_targets(&build.modules));
        let writable = vec![workspace.join(".lake"), build.dir.join(BUILD)];
        let label = format!("lake build (shipped package `{name}`)");
        self.sandboxed(&workspace, &label, &args, writable, Vec::new())?;
        Ok(())
    }

    /// Check that the staged configurations give each module one provider, which builds it from
    /// the file that the audit covers.
    ///
    /// # Errors
    /// Fails when a target can own a module under a root of the toolchain, or under a root of the
    /// trusted modules `shipped`, `generated` and `challenge` that its package does not own.
    /// Fails when a module has two providers, with two exceptions. Two libraries of one package can
    /// provide it from the same file: the library `Spec` that Kayo emits has every module of
    /// `-Ksources` as a root. Two executables of different packages can have the same root, because
    /// no module can import it.
    fn check_providers(
        &self,
        shipped: &[String],
        generated: &BTreeSet<String>,
        challenge: &BTreeSet<String>,
    ) -> io::Result<()> {
        let reserved = toolchain_roots()?;
        let top = |module: &str| module.split('.').next().unwrap_or(module).to_owned();
        let trusted_roots: BTreeSet<String> =
            shipped.iter().chain(generated).chain(challenge).map(|module| top(module)).collect();
        let mut packages = Vec::new();
        let mut names = BTreeSet::new();
        for (dir, modules) in self.staged_packages() {
            let providers = providers::read(&dir)?;
            let owned: BTreeSet<String> = modules
                .keys()
                .filter(|module| generated.contains(*module) || challenge.contains(*module))
                .map(|module| top(module))
                .collect();
            let declared = providers.iter().flat_map(providers::Provider::top_levels);
            let present = modules.keys().map(|module| top(module));
            for root in declared.map(str::to_owned).chain(present) {
                if reserved.contains(&root) {
                    return Err(Error::other(format!(
                        "the package {} and the Lean toolchain both provide the module root `{root}`",
                        dir.display()
                    )));
                }
                if trusted_roots.contains(&root) && !owned.contains(&root) {
                    return Err(Error::other(format!(
                        "the package {} provides the module root `{root}` of trusted modules in \
                         another package",
                        dir.display()
                    )));
                }
            }
            for provider in &providers {
                provider.sources(&mut names)?;
            }
            names.extend(modules.keys().cloned());
            packages.push((dir, modules, providers));
        }
        names.extend(self.shipped.iter().flat_map(|package| package.modules.keys().cloned()));

        for module in &names {
            let mut found: Vec<(&Path, &providers::Provider)> = Vec::new();
            for (dir, _, providers) in &packages {
                let own = providers.iter().filter(|provider| provider.provides(module));
                found.extend(own.map(|provider| (dir.as_path(), provider)));
            }
            let ships = self.shipped.iter().find(|package| package.modules.contains_key(module));
            if let (Some(package), Some((dir, provider))) = (ships, found.first()) {
                return Err(Error::other(format!(
                    "{} of {} and the shipped package {} both provide the module `{module}`",
                    provider.label(),
                    dir.display(),
                    package.dir.display()
                )));
            }
            for (at, (dir, provider)) in found.iter().enumerate() {
                let clash = found[at + 1..].iter().find(|(other_dir, other)| {
                    match (provider.executable, other.executable) {
                        (true, true) => dir == other_dir,
                        _ => dir != other_dir || provider.source(module) != other.source(module),
                    }
                });
                if let Some((other_dir, other)) = clash {
                    return Err(Error::other(format!(
                        "{} of {} and {} of {} both provide the module `{module}`",
                        provider.label(),
                        dir.display(),
                        other.label(),
                        other_dir.display()
                    )));
                }
            }
            for (dir, modules, _) in &packages {
                let Some(file) = modules.get(module).map(|file| self.staged_file(file)) else {
                    continue;
                };
                // The executable of another package does not provide the module of this one.
                let foreign = |owner: &Path, provider: &providers::Provider| {
                    provider.executable && owner != dir.as_path()
                };
                let sources = found
                    .iter()
                    .filter(|(owner, provider)| !foreign(owner, provider))
                    .map(|(_, provider)| provider.source(module));
                if let Some(source) = sources.into_iter().find(|source| *source != file) {
                    return Err(misplaced(module, &source, &file));
                }
            }
        }
        Ok(())
    }

    /// Location in the stage of the source `file` of a module: that of its copy, or `file` itself
    /// in a fetched package.
    fn staged_file(&self, file: &Path) -> PathBuf {
        if file.starts_with(&self.workspace) {
            file.to_owned()
        } else {
            self.mirror(file)
        }
    }

    /// The finished build.
    fn finished(&self) -> io::Result<&Build> {
        self.built
            .get()
            .ok_or_else(|| Error::other("the stage is not built"))
    }

    /// Check that the artifacts with trusted statements are those that the build sealed. `before`
    /// names the step that uses them.
    pub(super) fn verify_sealed(&self, before: &str) -> io::Result<()> {
        self.finished()?.verify(before)
    }

    /// Check that the build sealed the artifact of `root` and of each module of a staged package
    /// that it imports, directly or through others.
    ///
    /// # Errors
    /// Fails for a module that was built in the same step as untrusted handwritten modules.
    pub(super) fn require_sealed(&self, root: &str) -> io::Result<()> {
        let build = self.finished()?;
        let closure = self.import_closure(root)?;
        for (dir, modules) in self.staged_packages() {
            let library = dir.join(LIBRARY);
            for module in modules.keys().filter(|module| closure.contains_key(*module)) {
                let olean = library.join(format!("{}.olean", module.replace('.', "/")));
                if !build.sealed.contains_key(&olean) {
                    return Err(Error::other(format!(
                        "the challenge imports `{module}`, which was not sealed before the \
                         handwritten modules were built"
                    )));
                }
            }
        }
        Ok(())
    }

    /// Staged source of the module `root` and of each module of a staged package that it imports,
    /// directly or through others.
    fn import_closure(&self, root: &str) -> io::Result<ModuleFiles> {
        let remotes = self.remotes.iter().flat_map(|remote| remote.modules.clone());
        let provided: ModuleFiles = self
            .audited_packages()
            .flat_map(|(_, modules)| modules)
            .map(|(module, file)| (module.clone(), self.mirror(file)))
            .chain(remotes)
            .collect();
        let mut found = ModuleFiles::new();
        let mut pending = vec![root.to_owned()];
        while let Some(module) = pending.pop() {
            if let Some(file) = provided.get(&module)
                && !found.contains_key(&module)
            {
                pending.extend(imports(&fs::read_to_string(file)?));
                found.insert(module, file.clone());
            }
        }
        Ok(found)
    }

    /// The module `challenge` and the modules that it imports, without `solution` among them.
    fn challenge_modules(&self, challenge: &str, solution: &str) -> io::Result<BTreeSet<String>> {
        for module in [challenge, solution] {
            if !self.audited_packages().any(|(_, modules)| modules.contains_key(module)) {
                return Err(Error::other(format!(
                    "the compared module `{module}` is not a module of an audited package"
                )));
            }
        }
        let closure = self.import_closure(challenge)?;
        if closure.contains_key(solution) {
            return Err(Error::other(format!(
                "the challenge `{challenge}` contains the solution module `{solution}`"
            )));
        }
        Ok(closure.into_keys().collect())
    }

    /// Search path of Lean for the modules of the built stage.
    pub(super) fn lean_path(&self) -> io::Result<&str> {
        Ok(&self.finished()?.lean_path)
    }

    /// The generated modules of the audited packages.
    ///
    /// Without manifests, use the default root and its imports.
    ///
    /// # Errors
    /// Fails when a generated module runs code while Lean builds it, or imports a module that is
    /// neither generated nor shipped: the artifacts of the generated modules would then depend on
    /// handwritten code.
    fn generated_modules(&self) -> io::Result<BTreeSet<String>> {
        let mut generated = BTreeMap::new();
        for (dir, modules) in self.audited_packages() {
            let staged = self.mirror(dir);
            let roots = SpecRoot::detect_all(dir)?;
            if roots.is_empty() {
                let root = SpecRoot::default().module().to_owned();
                if modules.contains_key(&root) {
                    generated.extend(self.import_closure(&root)?);
                }
            }
            for root in roots {
                let listed = fs::read_to_string(staged.join(root.module()).join(GENERATED))?;
                let listed = listed
                    .lines()
                    .filter_map(|path| path.strip_suffix(".lean"))
                    .map(|path| path.replace('/', "."))
                    .filter(|module| super::module_in_root(module, root.module()));
                for module in listed.chain([root.module().to_owned()]) {
                    if let Some(file) = modules.get(&module) {
                        generated.insert(module, self.mirror(file));
                    }
                }
            }
        }
        for (module, file) in &generated {
            let source = fs::read_to_string(file)?;
            if let Some(token) = metaprogram(&source) {
                return Err(Error::other(format!(
                    "the generated module `{module}` contains `{token}`, which runs code"
                )));
            }
            let trusted = |import: &String| {
                let root = import.split('.').next().unwrap_or(import);
                generated.contains_key(import)
                    || self.shipped.iter().any(|package| package.modules.contains_key(import))
                    || ["Init", "Std"].contains(&root)
            };
            if let Some(import) = imports(&source).iter().find(|import| !trusted(import)) {
                return Err(Error::other(format!(
                    "the generated module `{module}` imports `{import}`, which is not generated"
                )));
            }
        }
        Ok(generated.into_keys().collect())
    }

    /// The modules of shipped packages that the audited modules import, directly or through
    /// shipped modules.
    fn shipped_modules(&self) -> io::Result<Vec<String>> {
        let provided: BTreeMap<&String, &PathBuf> = self
            .shipped
            .iter()
            .flat_map(|package| &package.modules)
            .collect();
        let mut pending: Vec<PathBuf> = self
            .audited_packages()
            .flat_map(|(_, modules)| modules.values().map(|file| self.mirror(file)))
            .collect();
        let mut found = BTreeSet::new();
        while let Some(file) = pending.pop() {
            for import in imports(&fs::read_to_string(&file)?) {
                if let Some(file) = provided.get(&import)
                    && found.insert(import)
                {
                    pending.push((*file).clone());
                }
            }
        }
        Ok(found.into_iter().collect())
    }

    /// Digests of all that Lake has written in the staged packages, and of the artifacts of the
    /// shipped modules `shipped`.
    fn seal(&self, shipped: &[String]) -> io::Result<BTreeMap<PathBuf, blake3::Hash>> {
        let mut files = Vec::new();
        for (dir, _) in self.staged_packages() {
            regular_files(&dir.join(BUILD), &mut files)?;
        }
        regular_files(&self.package.join(".lake/config"), &mut files)?;
        for package in &self.shipped {
            let library = package.dir.join(LIBRARY);
            let modules = shipped.iter().filter(|module| package.modules.contains_key(*module));
            files.extend(
                modules
                    .flat_map(|module| artifacts(&library, module))
                    .filter(|file| file.exists()),
            );
        }
        files.into_iter().map(|file| Ok((file.clone(), digest(&file)?))).collect()
    }

    /// The mounts that make the staged files among `sealed` read-only: a directory where no
    /// module outside `generated` has an artifact, and the file itself elsewhere.
    fn sealed_mounts<'f>(
        &self,
        generated: &BTreeSet<String>,
        sealed: impl Iterator<Item = &'f PathBuf>,
    ) -> Vec<PathBuf> {
        let mut shared = BTreeSet::new();
        for (dir, modules) in self.staged_packages() {
            for module in modules.keys().filter(|module| !generated.contains(*module)) {
                for library in [LIBRARY, ".lake/build/ir"] {
                    let artifact = dir.join(library).join(module.replace('.', "/"));
                    let parents = artifact.ancestors().skip(1);
                    shared.extend(parents.take_while(|p| p.starts_with(&dir)).map(Path::to_owned));
                }
            }
            shared.insert(dir.join(BUILD));
        }
        let mounts: BTreeSet<PathBuf> = sealed
            .filter(|file| file.starts_with(&self.workspace))
            .map(|file| {
                let mut mount = file.as_path();
                while let Some(parent) = mount.parent()
                    && !shared.contains(parent)
                    && parent.components().any(|part| part.as_os_str() == "build")
                {
                    mount = parent;
                }
                mount.to_owned()
            })
            .collect();
        mounts.into_iter().collect()
    }

    /// Check that Lake builds each audited module from its staged source, and return the search
    /// path of Lean. No module is built.
    fn locate(&self) -> io::Result<String> {
        let expected: Vec<(&String, &PathBuf)> = self
            .audited_packages()
            .flat_map(|(_, modules)| modules)
            .collect();
        let mut args = vec!["query".to_owned()];
        args.extend(expected.iter().map(|(module, _)| format!("+{module}:lean")));
        // Lake compiles the configuration of a shipped package into the workspace.
        let writable = || vec![self.package.join(".lake")];
        let located =
            self.sandboxed(&self.package, "lake query (audited modules)", &args, writable(), Vec::new())?;
        let lines: Vec<&str> = located.lines().collect();
        if lines.len() != expected.len() {
            return Err(Error::other(format!(
                "lake query located {} files of {} modules",
                lines.len(),
                expected.len()
            )));
        }
        for ((module, file), lean) in expected.into_iter().zip(lines) {
            let source = Path::new(lean).canonicalize()?;
            if source != self.mirror(file) {
                return Err(misplaced(module, &source, file));
            }
        }
        let args = ["env", "printenv", "LEAN_PATH"].map(str::to_owned);
        let printed = self.sandboxed(&self.package, "lake env", &args, writable(), Vec::new())?;
        Ok(printed.lines().last().unwrap_or_default().to_owned())
    }

    /// Check that the stage holds artifacts of its own modules only, and that Lean loads each
    /// audited module and each of the shipped modules `shipped` from the package that provides it.
    fn verify_artifacts(&self, lean_path: &str, shipped: &[String]) -> io::Result<()> {
        for (dir, modules) in self.staged_packages() {
            let library = dir.join(LIBRARY);
            let mut files = Vec::new();
            regular_files(&library, &mut files)?;
            for file in files {
                let relative = file.strip_prefix(&library).map_err(Error::other)?;
                let mut parts: Vec<String> = relative
                    .components()
                    .map(|part| part.as_os_str().to_string_lossy().into_owned())
                    .collect();
                if let Some(name) = parts.last_mut()
                    && let Some(end) = name.find('.')
                {
                    name.truncate(end);
                }
                let module = parts.join(".");
                if !modules.contains_key(&module) {
                    return Err(Error::other(format!(
                        "the build left {}, but `{module}` is not a module of an audited package",
                        file.display()
                    )));
                }
            }
        }
        let search_path: Vec<PathBuf> = std::env::split_paths(lean_path).collect();
        let audited = self.audited_packages().flat_map(|(dir, modules)| {
            modules.keys().map(|module| (module, self.mirror(dir)))
        });
        let shipped = self.shipped.iter().flat_map(|package| {
            let own = shipped.iter().filter(|module| package.modules.contains_key(*module));
            own.map(|module| (module, package.dir.clone()))
        });
        for (module, dir) in audited.chain(shipped) {
            let relative = format!("{}.olean", module.replace('.', "/"));
            let loaded = search_path
                .iter()
                .map(|library| library.join(&relative))
                .find(|candidate| candidate.exists())
                .ok_or_else(|| {
                    Error::other(format!("`{module}` is not on the Lean search path"))
                })?
                .canonicalize()?;
            if loaded != dir.join(LIBRARY).join(&relative) {
                return Err(Error::other(format!(
                    "{} shadows the module `{module}` of the package {}",
                    loaded.display(),
                    dir.display()
                )));
            }
        }
        Ok(())
    }

    /// Library directory of the `KoreLean` that Kayo ships, or of its copy when the stage audits
    /// that package.
    pub(super) fn kore_lean_library(&self) -> io::Result<PathBuf> {
        let dir = kayo_process::find_repo_resource(None, "kore-in-lean")
            .ok_or_else(|| Error::other("cannot locate kore-in-lean"))?
            .canonicalize()?;
        let dir = if dir == self.original { self.package.clone() } else { dir };
        Ok(dir.join(LIBRARY))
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

impl Build {
    fn verify(&self, step: &str) -> io::Result<()> {
        for (path, expected) in &self.sealed {
            if !digest(path).is_ok_and(|now| now == *expected) {
                return Err(Error::other(format!(
                    "the trusted build artifact {} changed ({step})",
                    path.display()
                )));
            }
        }
        Ok(())
    }
}

fn misplaced(module: &str, source: &Path, expected: &Path) -> Error {
    Error::other(format!(
        "Lake builds the module `{module}` from {} instead of {}",
        source.display(),
        expected.display()
    ))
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
