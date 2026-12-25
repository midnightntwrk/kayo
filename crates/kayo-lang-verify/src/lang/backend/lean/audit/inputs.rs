//! Source inputs shared by Lean policy scans and Lake package fingerprints.

use super::super::layout::GENERATED;
use super::{checked_output, lean_code, proc_err, refine, toolchain_bin};
use kayo_cas_core::update_len_prefixed;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Error};
use std::path::{Component, Path, PathBuf};
use std::sync::{Mutex, OnceLock};

/// Translations by package directory, digest of the configuration and options.
type TranslateConfigMemo = Mutex<BTreeMap<(PathBuf, [u8; 32], Vec<String>), String>>;

#[derive(Deserialize)]
struct Lakefile {
    #[serde(default)]
    name: String,
    #[serde(rename = "srcDir", default)]
    src_dir: PathBuf,
    #[serde(rename = "lean_lib", default)]
    libraries: Vec<Library>,
    #[serde(rename = "lean_exe", default)]
    executables: Vec<Library>,
    #[serde(default)]
    require: Vec<Requirement>,
}

impl Lakefile {
    /// First component of each module name and glob that a library declares.
    ///
    /// Lake matches an import against these alone, whatever source files exist.
    fn library_roots(&self) -> BTreeSet<String> {
        let mut modules = Vec::new();
        for library in &self.libraries {
            modules.push(library.name.as_str());
            for patterns in [&library.roots, &library.globs] {
                strings(patterns, &mut modules);
            }
        }
        modules
            .into_iter()
            .map(|module| bare_name(module.split('.').next().unwrap_or(module)).to_owned())
            .collect()
    }

    /// Source directories of the package and of each library and executable, relative to the
    /// directory of the configuration.
    fn source_dirs(&self) -> impl Iterator<Item = PathBuf> + '_ {
        let targets = self.libraries.iter().chain(&self.executables);
        std::iter::once(self.src_dir.clone())
            .chain(targets.map(|target| self.src_dir.join(&target.src_dir)))
    }
}

/// Package directory that holds scripts unless a library owns modules in it.
const TOOLS: &str = "tools";

/// Every string in `value`, at any depth.
fn strings<'v>(value: &'v toml::Value, out: &mut Vec<&'v str>) {
    match value {
        toml::Value::String(text) => out.push(text),
        toml::Value::Array(items) => items.iter().for_each(|item| strings(item, out)),
        toml::Value::Table(fields) => fields.values().for_each(|field| strings(field, out)),
        _ => {}
    }
}

/// A Lean name of one component without its `«»` quotes.
pub(super) fn bare_name(name: &str) -> &str {
    name.trim_matches(['«', '»'])
}

fn no_patterns() -> toml::Value {
    toml::Value::Array(Vec::new())
}

#[derive(Deserialize)]
struct Library {
    #[serde(default)]
    name: String,
    #[serde(default = "no_patterns")]
    roots: toml::Value,
    #[serde(default = "no_patterns")]
    globs: toml::Value,
    #[serde(rename = "srcDir", default)]
    src_dir: PathBuf,
    /// Root module of an executable, when it is not its name.
    root: Option<String>,
}

/// Local inputs outside a package tree that its configuration and sources name.
#[derive(Debug, Default, PartialEq, Eq)]
struct Edges {
    /// Lake packages required by path.
    packages: BTreeSet<PathBuf>,
    /// Source directories that leave the package tree, such as `srcDir = "../shared"`.
    sources: BTreeSet<PathBuf>,
}

/// Whether a relative path can name a location outside the directory it is resolved against.
/// A linked directory inside the tree is rejected by [`collect_tree`], so the test is lexical.
pub(super) fn leaves_package(path: &Path) -> bool {
    let mut depth = 0_usize;
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::Normal(_) => depth += 1,
            Component::ParentDir if depth > 0 => depth -= 1,
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => return true,
        }
    }
    false
}

#[derive(Deserialize)]
struct Requirement {
    #[serde(default)]
    name: String,
    path: Option<PathBuf>,
    source: Option<Source>,
}

impl Requirement {
    /// Directory of a requirement by path, relative to the package that states it.
    fn dir(&self) -> Option<&Path> {
        match (&self.path, &self.source) {
            (Some(path), _) => Some(path),
            (None, Some(Source::Path { dir })) => Some(dir),
            (None, _) => None,
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "type", rename_all = "lowercase")]
enum Source {
    Path { dir: PathBuf },
    Git,
    #[serde(other)]
    Remote,
}

#[derive(Deserialize)]
struct Manifest {
    #[serde(default)]
    packages: Vec<Source>,
}

#[derive(Default)]
struct PackageInputs {
    edges: Edges,
    tools_roots: BTreeSet<PathBuf>,
    external_roots: BTreeSet<PathBuf>,
    /// First component of each module name that a library can own.
    library_roots: BTreeSet<String>,
    /// Requirements by name, with the directory of each requirement by path.
    requirements: Vec<(String, Option<PathBuf>)>,
    /// Name of the package, as its configuration writes it.
    name: String,
    /// Root modules of the executables.
    executable_roots: BTreeSet<String>,
}

fn config_edges(config: Lakefile, edges: &mut Edges) {
    edges
        .sources
        .extend(config.source_dirs().filter(|dir| leaves_package(dir)));
    for req in config.require {
        if let Some(path) = req.path {
            edges.packages.insert(path);
        }
        if let Some(Source::Path { dir }) = req.source {
            edges.packages.insert(dir);
        }
    }
}

fn toml_edges(src: &str, edges: &mut Edges) -> io::Result<()> {
    config_edges(toml::from_str(src).map_err(Error::other)?, edges);
    Ok(())
}

impl PackageInputs {
    fn add_toml(&mut self, root: &Path, src: &str) -> io::Result<()> {
        let config: Lakefile = toml::from_str(src).map_err(Error::other)?;
        let tools = root.join(TOOLS);
        self.library_roots.extend(config.library_roots());
        self.name.clone_from(&config.name);
        self.executable_roots.extend(config.executables.iter().map(|exe| {
            let root = exe.root.as_ref().unwrap_or(&exe.name);
            root.split('.').map(bare_name).collect::<Vec<_>>().join(".")
        }));
        self.requirements.extend(config.require.iter().map(|req| {
            let dir = req.dir().map(Path::to_owned);
            (bare_name(&req.name).to_owned(), dir)
        }));
        for relative in config.source_dirs() {
            let dir = root.join(relative);
            if dir.try_exists()? {
                let resolved = dir.canonicalize()?;
                if dir.starts_with(&tools) || resolved.starts_with(&tools) {
                    self.tools_roots.insert(resolved);
                } else if !resolved.starts_with(root) {
                    self.external_roots.insert(resolved);
                }
            }
        }
        config_edges(config, &mut self.edges);
        Ok(())
    }

    fn load(dir: &Path) -> io::Result<Self> {
        let root = dir.canonicalize()?;
        let mut inputs = Self::default();
        let toml = root.join("lakefile.toml");
        if toml.try_exists()? {
            inputs
                .add_toml(&root, &fs::read_to_string(&toml)?)
                .map_err(|e| at(&toml, &e))?;
        }
        if root.join("lakefile.lean").try_exists()? {
            inputs.add_toml(&root, &lean_config(&root)?)?;
        }
        Ok(inputs)
    }

    /// Whether the package reserves its directory `tools` for scripts, which no audited module can
    /// import.
    fn reserves_tools(&self) -> bool {
        self.tools_roots.is_empty() && !self.library_roots.contains(TOOLS)
    }
}

fn translate_config_memo() -> &'static TranslateConfigMemo {
    static MEMO: OnceLock<TranslateConfigMemo> = OnceLock::new();
    MEMO.get_or_init(|| Mutex::new(BTreeMap::new()))
}

fn lean_config(root: &Path) -> io::Result<String> {
    translate_config(root, &fs::read(root.join("lakefile.lean"))?, &[])
}

/// Fail when the `lakefile.lean` at `file` declares a facet.
///
/// The staged configuration has no facet either way. The check reports a package that relies on
/// one, instead of building something else.
fn refuse_facets(file: &Path, source: &str) -> io::Result<()> {
    let code = lean_code(source, true);
    let facet = code
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .find(|word| {
            word.ends_with("_facet")
                || ["FacetDecl", "FacetConfig", "FacetAttr"]
                    .iter()
                    .any(|part| word.contains(part))
        });
    facet.map_or(Ok(()), |word| {
        Err(Error::other(format!(
            "{} declares a custom Lake facet (`{word}`)",
            file.display()
        )))
    })
}

/// TOML translation of `dir/lakefile.lean` under the Lake options `options`, memoized per process
/// on the directory, the digest of the file and the options under the pinned toolchain.
///
/// The configuration is Lean code, so Lake elaborates it in the sandbox, where only the
/// directory of the translation is writable.
///
/// # Errors
/// Fails for a configuration that declares a facet or that Lake rejects.
pub(super) fn translate_config(
    dir: &Path,
    lakefile: &[u8],
    options: &[String],
) -> io::Result<String> {
    let key = (
        dir.to_owned(),
        *blake3::hash(lakefile).as_bytes(),
        options.to_vec(),
    );
    if let Some(hit) = translate_config_memo()
        .lock()
        .ok()
        .and_then(|memo| memo.get(&key).cloned())
    {
        return Ok(hit);
    }
    refuse_facets(&dir.join("lakefile.lean"), &String::from_utf8_lossy(lakefile))?;
    // A Lake path is a Lean term. Ask the pinned Lake to elaborate the local
    // configuration without resolving packages or updating the manifest.
    let tmp = tempfile::tempdir()?;
    let out_dir = tmp.path().canonicalize()?;
    let config = out_dir.join("lakefile.toml");
    let cache = out_dir.join("cache");
    let dir = dir.canonicalize()?;
    let dot_lake = dir.join(".lake");
    fs::create_dir_all(&dot_lake)?;
    let mut args: Vec<String> = ["-R", "-f", "lakefile.lean"].map(str::to_owned).to_vec();
    args.extend_from_slice(options);
    args.extend(["translate-config".to_owned(), "toml".to_owned()]);
    args.push(config.to_string_lossy().into_owned());
    let mounts = refine::LakeMounts {
        writable: vec![out_dir],
        scratch: vec![dot_lake],
        ..refine::LakeMounts::default()
    };
    let lake = toolchain_bin()?.join("lake");
    let (spec, _) = refine::sandboxed_command(&dir, &lake, &args, &[], &cache, &mounts)?;
    let out = spec
        .timeout(std::time::Duration::from_secs(60))
        .run()
        .map_err(proc_err)?;
    checked_output(&out, "lake translate-config")?;
    if !fs::symlink_metadata(&config)?.is_file() {
        return Err(Error::other("lake translate-config wrote no regular file"));
    }
    let translated = fs::read_to_string(config)?;
    if let Ok(mut memo) = translate_config_memo().lock() {
        memo.insert(key, translated.clone());
    }
    Ok(translated)
}

/// Manifest of the package in `dir`, whose requirements are all by path, as `lake update` writes
/// it. No Lean code of the package runs.
///
/// # Errors
/// Fails for an unreadable Lake configuration, and when Lake has to fetch a package.
pub(super) fn path_manifest(dir: &Path) -> io::Result<String> {
    let root = dir.canonicalize().map_err(|e| at(dir, &e))?;
    let found = requirements(&root)?;
    if let Some(name) = found.fetched.first() {
        return Err(Error::other(format!(
            "{} has no lake-manifest.json and requires the remote package `{name}`; \
             run `lake update` first",
            dir.display()
        )));
    }
    let inputs = PackageInputs::load(&root).map_err(|e| at(&root, &e))?;
    let direct: BTreeSet<&str> = inputs.requirements.iter().map(|(name, _)| name.as_str()).collect();
    let packages: Vec<serde_json::Value> = found
        .paths
        .iter()
        .filter(|(_, path)| **path != root)
        .map(|(name, path)| {
            let config = if path.join("lakefile.lean").exists() {
                "lakefile.lean"
            } else {
                "lakefile.toml"
            };
            serde_json::json!({
                "type": "path",
                "scope": "",
                "name": format!("«{name}»"),
                "manifestFile": "lake-manifest.json",
                "inherited": !direct.contains(name.as_str()),
                "dir": relative_path(&root, path),
                "copy": false,
                "configFile": config,
            })
        })
        .collect();
    let manifest = serde_json::json!({
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": packages,
        "name": format!("«{}»", bare_name(&inputs.name)),
        "lakeDir": ".lake",
        "fixedToolchain": false,
    });
    serde_json::to_string_pretty(&manifest).map_err(Error::other)
}

/// Path of `target` from the directory `base`. Both are canonical.
fn relative_path(base: &Path, target: &Path) -> PathBuf {
    let shared = base
        .components()
        .zip(target.components())
        .take_while(|(a, b)| a == b)
        .count();
    let up = base.components().skip(shared).map(|_| Component::ParentDir);
    let path: PathBuf = up.chain(target.components().skip(shared)).collect();
    if path.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        path
    }
}

/// Root modules of the executables of the package in `dir`.
pub(super) fn executable_roots(dir: &Path) -> io::Result<BTreeSet<String>> {
    Ok(PackageInputs::load(dir)?.executable_roots)
}

/// First component of each module name that a library of the package in `dir` can own.
pub(super) fn library_roots(dir: &Path) -> io::Result<BTreeSet<String>> {
    Ok(PackageInputs::load(dir)?.library_roots)
}

/// Records the local inputs declared by the Lake input at `rel` (relative to `root`).
///
/// Nested subpackage configurations resolve their paths against their own directory, so every
/// recorded path is relative to `root`.
fn dependencies(root: &Path, rel: &Path, bytes: &[u8], edges: &mut Edges) -> io::Result<()> {
    let base = rel.parent().unwrap_or_else(|| Path::new(""));
    let mut local = Edges::default();
    match rel.file_name().and_then(|name| name.to_str()) {
        Some("lakefile.toml") => {
            toml_edges(std::str::from_utf8(bytes).map_err(Error::other)?, &mut local)?;
        }
        Some("lakefile.lean") => {
            toml_edges(&translate_config(&root.join(base), bytes, &[])?, &mut local)?;
        }
        Some("lake-manifest.json") => {
            let manifest: Manifest = serde_json::from_slice(bytes).map_err(Error::other)?;
            for package in manifest.packages {
                if let Source::Path { dir } = package {
                    local.packages.insert(dir);
                }
            }
        }
        _ => {}
    }
    for dep in local.packages {
        if dep.as_os_str().is_empty() {
            return Err(Error::other(format!(
                "empty Lake dependency path in {}",
                root.join(base).display()
            )));
        }
        edges.packages.insert(base.join(dep));
    }
    for dir in local.sources {
        edges.sources.insert(base.join(dir));
    }
    Ok(())
}

/// String literals that follow `include_str` in Lean source, including occurrences in comments.
///
/// `include_str` reads its file while Lean elaborates, relative to the including source, so the
/// file is a build input that no Lake configuration names.
/// A literal with an escape sequence is rejected instead of being resolved incorrectly.
fn included_paths(src: &str) -> io::Result<Vec<String>> {
    const KEYWORD: &str = "include_str";
    let mut paths = Vec::new();
    let mut rest = src;
    while let Some(at) = rest.find(KEYWORD) {
        rest = skip_trivia(&rest[at + KEYWORD.len()..]);
        let Some(literal) = rest.strip_prefix('"') else {
            continue;
        };
        let end = literal
            .find('"')
            .ok_or_else(|| Error::other("unterminated include_str path"))?;
        let path = &literal[..end];
        if path.contains('\\') {
            return Err(Error::other(format!(
                "unsupported escape in include_str path \"{path}\""
            )));
        }
        paths.push(path.to_owned());
        rest = &literal[end + 1..];
    }
    Ok(paths)
}

/// Skip Lean whitespace, line comments and nested block comments.
fn skip_trivia(mut src: &str) -> &str {
    loop {
        src = src.trim_start();
        if let Some(comment) = src.strip_prefix("--") {
            src = comment.find('\n').map_or("", |end| &comment[end..]);
        } else if let Some(mut body) = src.strip_prefix("/-") {
            let mut depth = 1_usize;
            while depth > 0 {
                let (open, close) = (body.find("/-"), body.find("-/"));
                match (open, close) {
                    (Some(open), Some(close)) if open < close => {
                        depth += 1;
                        body = &body[open + 2..];
                    }
                    (_, Some(close)) => {
                        depth -= 1;
                        body = &body[close + 2..];
                    }
                    (_, None) => return "",
                }
            }
            src = body;
        } else {
            return src;
        }
    }
}

/// Fingerprint the files that `source` at `file` includes: a missing file hashes differently
/// from every present file, so creating it later changes the digest.
fn hash_included(h: &mut blake3::Hasher, file: &Path, source: &[u8]) -> io::Result<()> {
    let paths = included_paths(&String::from_utf8_lossy(source))?;
    h.update(&(paths.len() as u64).to_le_bytes());
    let base = file.parent().unwrap_or_else(|| Path::new(""));
    for path in paths {
        update_len_prefixed(h, path.as_bytes());
        let target = base.join(&path);
        match fs::read(&target) {
            Ok(bytes) => {
                h.update(&[1]);
                update_len_prefixed(h, &bytes);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                h.update(&[0]);
            }
            Err(e) => return Err(at(&target, &e)),
        }
    }
    Ok(())
}

/// Source roots of the package in `dir` that the walk of its tree does not reach under their own
/// module names: roots under the package `tools` directory and roots outside the package.
pub(super) fn extra_source_roots(dir: &Path) -> io::Result<BTreeSet<PathBuf>> {
    Ok(source_roots(dir)?.extra)
}

/// Directories that hold the modules of a package.
pub(super) struct SourceRoots {
    /// Whether `tools` under the package directory holds only scripts.
    pub(super) reserves_tools: bool,
    pub(super) extra: BTreeSet<PathBuf>,
}

pub(super) fn source_roots(dir: &Path) -> io::Result<SourceRoots> {
    let inputs = PackageInputs::load(dir)?;
    // A library that owns `tools.*` reads the directory from the package root.
    let reserves_tools = !inputs.library_roots.contains(TOOLS);
    let mut extra = inputs.tools_roots;
    extra.extend(inputs.external_roots);
    Ok(SourceRoots {
        reserves_tools,
        extra,
    })
}

/// Lake packages that a package requires, directly or through a package required by path.
#[derive(Default)]
pub(super) struct Requirements {
    /// Canonical directory of each package required by path.
    pub(super) paths: BTreeMap<String, PathBuf>,
    /// Packages that Lake fetches.
    pub(super) fetched: BTreeSet<String>,
}

/// Requirements of the package in `dir` by package name.
///
/// # Errors
/// Fails for an unreadable Lake configuration, for a required directory that is missing, and for
/// two requirements of one name that differ: Lake then takes only one of the packages.
pub(super) fn requirements(dir: &Path) -> io::Result<Requirements> {
    let root = dir.canonicalize().map_err(|e| at(dir, &e))?;
    let mut found = Requirements::default();
    let mut visited = BTreeSet::from([root.clone()]);
    let mut pending = vec![root];
    while let Some(package) = pending.pop() {
        let inputs = PackageInputs::load(&package).map_err(|e| at(&package, &e))?;
        for (name, path) in inputs.requirements {
            let Some(path) = path else {
                found.fetched.insert(name);
                continue;
            };
            let joined = package.join(path);
            let target = joined.canonicalize().map_err(|e| at(&joined, &e))?;
            if let Some(other) = found.paths.insert(name.clone(), target.clone())
                && other != target
            {
                return Err(Error::other(format!(
                    "the package `{name}` is required from both {} and {}",
                    other.display(),
                    target.display()
                )));
            }
            if visited.insert(target.clone()) {
                pending.push(target);
            }
        }
    }
    if let Some(name) = found.fetched.iter().find(|name| found.paths.contains_key(*name)) {
        return Err(Error::other(format!(
            "the package `{name}` is required both by path and from a remote source"
        )));
    }
    Ok(found)
}

/// Canonical directories of the Lake packages that the package in `dir` requires by path, directly
/// or through such a package. The packages of `stop` are included, and their requirements are not
/// followed.
///
/// # Errors
/// Fails for an unreadable Lake configuration and for a required directory that is missing.
pub(super) fn path_requirements(
    dir: &Path,
    stop: &BTreeSet<PathBuf>,
) -> io::Result<BTreeSet<PathBuf>> {
    let root = dir.canonicalize().map_err(|e| at(dir, &e))?;
    let mut found = BTreeSet::new();
    let mut pending = vec![root.clone()];
    while let Some(package) = pending.pop() {
        let inputs = PackageInputs::load(&package).map_err(|e| at(&package, &e))?;
        for path in inputs.edges.packages {
            let joined = package.join(path);
            let target = joined.canonicalize().map_err(|e| at(&joined, &e))?;
            if target != root && found.insert(target.clone()) && !stop.contains(&target) {
                pending.push(target);
            }
        }
    }
    Ok(found)
}

/// File that makes Lake replace manifest entries of the package in `dir`.
pub(super) fn overrides(dir: &Path) -> PathBuf {
    dir.join(".lake/package-overrides.json")
}

pub(super) fn has_overrides(dir: &Path) -> bool {
    fs::symlink_metadata(overrides(dir)).is_ok()
}

/// Whether `config_file` in a manifest entry is the configuration that Lake reads by default for
/// the package in `dir`.
pub(super) fn is_default_config(dir: &Path, config_file: Option<&Path>) -> bool {
    let default = if dir.join("lakefile.lean").exists() {
        "lakefile.lean"
    } else {
        "lakefile.toml"
    };
    config_file.is_none_or(|file| file == Path::new("lakefile") || file == Path::new(default))
}

pub(super) fn collect_inputs(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    let inputs = PackageInputs::load(dir)?;
    collect_tree(dir, inputs.reserves_tools(), out)?;
    for root in &inputs.external_roots {
        collect_tree(root, false, out)?;
    }
    Ok(())
}

/// The files that [`package_digest`] covers for the package in `dir`, without its requirements.
pub(super) fn sealed_inputs(dir: &Path) -> io::Result<BTreeSet<PathBuf>> {
    let mut files = Vec::new();
    collect_inputs(dir, &mut files)?;
    let mut sealed = BTreeSet::new();
    for file in files {
        if file.extension().is_some_and(|ext| ext == "lean") {
            let source = fs::read(&file).map_err(|e| at(&file, &e))?;
            let base = file.parent().unwrap_or(dir);
            for path in included_paths(&String::from_utf8_lossy(&source))? {
                let target = base.join(path);
                if target.is_file() {
                    sealed.insert(target);
                }
            }
        }
        sealed.insert(file);
    }
    Ok(sealed)
}

fn collect_tree(dir: &Path, skip_tools: bool, out: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == ".lake" || name == ".git" || (skip_tools && name == TOOLS) {
            continue;
        }
        let path = entry.path();
        let ty = entry.file_type().map_err(|e| at(&path, &e))?;
        let target = if ty.is_symlink() {
            fs::metadata(&path).map_err(|e| at(&path, &e))?.file_type()
        } else {
            ty
        };
        if target.is_dir() {
            if ty.is_symlink() {
                return Err(Error::other(format!(
                    "unsupported linked Lean directory {}",
                    path.display()
                )));
            }
            collect_tree(&path, false, out)?;
        } else if path.extension().is_some_and(|e| e == "lean" || e == "toml")
            || name == "lean-toolchain"
            || name == "lake-manifest.json"
            || name == GENERATED
        {
            if !target.is_file() {
                return Err(Error::other(format!(
                    "expected a regular Lean input at {}",
                    path.display()
                )));
            }
            out.push(path);
        }
    }
    Ok(())
}

/// Placeholder for the trusted `kayo-prelude` directory in a templated Lake configuration.
pub const PRELUDE_SLOT: &str = "{{KAYO_PRELUDE}}";
/// Placeholder for the trusted `kayo-plausible` directory in a templated Lake configuration.
pub const PLAUSIBLE_SLOT: &str = "{{KAYO_PLAUSIBLE}}";

/// Canonical checkout paths of the trusted Lean libraries, paired with their placeholders.
fn trusted_library_slots() -> &'static [(String, &'static str)] {
    static SLOTS: OnceLock<Vec<(String, &'static str)>> = OnceLock::new();
    SLOTS.get_or_init(|| {
        let lean = kayo_process::find_repo_resource(Some("KAYO_LEAN_DIR"), "lean");
        let prelude = kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude");
        [
            (prelude, PRELUDE_SLOT),
            (lean.map(|l| l.join("kayo-plausible")), PLAUSIBLE_SLOT),
        ]
        .into_iter()
        .filter_map(|(dir, slot)| {
            let dir = dir?.canonicalize().ok()?;
            Some((dir.to_str()?.to_owned(), slot))
        })
        .collect()
    })
}

/// `contents` with every quoted occurrence of a `slots` path replaced by its quoted placeholder.
#[must_use]
pub fn template_paths(contents: &[u8], slots: &[(String, &str)]) -> Vec<u8> {
    let Ok(text) = std::str::from_utf8(contents) else {
        return contents.to_vec();
    };
    let mut out = text.to_owned();
    for (path, slot) in slots {
        out = out.replace(&format!("\"{path}\""), &format!("\"{slot}\""));
    }
    out.into_bytes()
}

/// Whether `name` is a Lake configuration whose path literals are templated before hashing.
fn is_lake_config(name: &Path) -> bool {
    matches!(
        name.to_str(),
        Some("lakefile.lean" | "lakefile.toml" | "lake-manifest.json")
    )
}

/// Fingerprint the package and every local input it names, including cycles: required
/// packages, source directories outside the package tree and files read by `include_str`.
///
/// A Lean source can still read a file through its own elaboration-time code.
/// Such a file is outside this fingerprint.
///
/// # Errors
/// Returns an error for unreadable inputs or unresolved Lake configurations.
pub fn package_digest(dir: &Path) -> io::Result<kayo_kore::ContentDigest> {
    // Every node is named by its discovery index and every edge by the index of its target, so
    // the digest depends on the dependency graph and file contents, never on where it is checked
    // out or how a lakefile spells a path to the same directory.
    let root = dir.canonicalize().map_err(|e| at(dir, &e))?;
    let mut visited: BTreeMap<(PathBuf, bool), u64> = BTreeMap::from([((root.clone(), false), 0)]);
    let mut pending = vec![(root, false, 0_u64)];
    let mut h = blake3::Hasher::new();
    while let Some((root, source_root, id)) = pending.pop() {
        h.update(&id.to_le_bytes());
        h.update(&[u8::from(source_root)]);
        let mut files = Vec::new();
        let inputs = PackageInputs::load(&root).map_err(|e| at(&root, &e))?;
        // Only a package root reserves `tools` for scripts. Every file of a source root is a module.
        collect_tree(&root, !source_root && inputs.reserves_tools(), &mut files)
            .map_err(|e| at(&root, &e))?;
        let mut edges = inputs.edges;
        if !source_root {
            // An audit rejects the file, so a verdict from before it was there does not apply.
            h.update(&[u8::from(has_overrides(&root))]);
        }
        files.sort();
        h.update(&(files.len() as u64).to_le_bytes());
        for file in files {
            let rel = file.strip_prefix(&root).map_err(Error::other)?;
            let bytes = fs::read(&file).map_err(|e| at(&file, &e))?;
            update_len_prefixed(&mut h, rel.as_os_str().as_encoded_bytes());
            if file.file_name().is_some_and(|n| is_lake_config(Path::new(n))) {
                // The trusted libraries are hashed as dependency nodes; their checkout path is not.
                update_len_prefixed(&mut h, &template_paths(&bytes, trusted_library_slots()));
            } else {
                update_len_prefixed(&mut h, &bytes);
            }
            if file.extension().is_some_and(|ext| ext == "lean") {
                hash_included(&mut h, &file, &bytes).map_err(|e| at(&file, &e))?;
            }
            dependencies(&root, rel, &bytes, &mut edges).map_err(|e| at(&file, &e))?;
        }
        for (is_source_root, paths) in [(false, edges.packages), (true, edges.sources)] {
            h.update(&(paths.len() as u64).to_le_bytes());
            for dep in paths {
                if dep.as_os_str().is_empty() {
                    return Err(Error::other(format!(
                        "empty Lake dependency path in {}",
                        root.display()
                    )));
                }
                let joined = root.join(&dep);
                let target = joined.canonicalize().map_err(|e| at(&joined, &e))?;
                let next = visited.len() as u64;
                let dep_id = *visited.entry((target.clone(), is_source_root)).or_insert(next);
                h.update(&dep_id.to_le_bytes());
                if dep_id == next {
                    pending.push((target, is_source_root, dep_id));
                }
            }
        }
    }
    Ok(kayo_kore::ContentDigest::from_bytes(
        *h.finalize().as_bytes(),
    ))
}

fn at(path: &Path, error: &Error) -> Error {
    Error::new(error.kind(), format!("{}: {error}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scan(dir: &Path) -> io::Result<()> {
        let mut files = Vec::new();
        super::super::collect_lean_files(dir, &mut files)?;
        super::super::scan_implemented_by(&files)
    }

    #[test]
    fn package_digest_is_independent_of_the_checkout_location() -> io::Result<()> {
        let digest_at = |checkout: &str, helper_text: &str| -> io::Result<_> {
            let tmp = tempfile::tempdir()?;
            let base = tmp.path().join(checkout);
            let (root, helper) = (base.join("pkg"), base.join("helper"));
            fs::create_dir_all(&root)?;
            fs::create_dir_all(&helper)?;
            fs::write(
                root.join("lakefile.toml"),
                "[[require]]\nname='helper'\npath='../helper'",
            )?;
            fs::write(root.join("Main.lean"), "def main := 0")?;
            fs::write(helper.join("Helper.lean"), helper_text)?;
            package_digest(&root)
        };
        let here = digest_at("a", "def h := 0")?;
        assert_eq!(here, digest_at("deeper/checkout/b", "def h := 0")?);
        assert_ne!(here, digest_at("a", "def h := 1")?);
        Ok(())
    }

    #[test]
    fn lake_configs_template_trusted_library_paths() {
        let slots = [("/w1/lean/kayo-prelude".to_owned(), PRELUDE_SLOT)];
        let lakefile = r#"require «kayo-prelude» from "/w1/lean/kayo-prelude""#;
        assert_eq!(
            template_paths(lakefile.as_bytes(), &slots),
            r#"require «kayo-prelude» from "{{KAYO_PRELUDE}}""#.as_bytes()
        );
        let other = r#"require x from "/w1/lean/kayo-prelude-fork""#;
        assert_eq!(template_paths(other.as_bytes(), &slots), other.as_bytes());
    }

    #[test]
    fn only_root_tools_are_excluded_from_package_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        fs::create_dir(root.join("tools"))?;
        fs::create_dir_all(root.join("Proofs/tools"))?;
        fs::write(root.join("lakefile.toml"), "srcDir='Proofs/tools'")?;
        let extra = root.join("Proofs/tools/Extra.lean");
        fs::write(&extra, "def x := 1")?;
        let before = package_digest(root)?;
        fs::write(root.join("tools/Extra.lean"), "def x := 2")?;
        assert_eq!(before, package_digest(root)?);
        fs::write(extra, "def x := 3")?;
        assert_ne!(before, package_digest(root)?);
        Ok(())
    }

    #[test]
    fn a_package_override_invalidates_the_digest_of_every_dependent() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let (root, dep) = (tmp.path().join("root"), tmp.path().join("dep"));
        for dir in [&root, &dep] {
            fs::create_dir_all(dir.join(".lake"))?;
        }
        fs::write(root.join("lakefile.toml"), "[[require]]\nname='dep'\npath='../dep'")?;
        let clean = package_digest(&root)?;
        for dir in [&root, &dep] {
            fs::write(overrides(dir), "{}")?;
            assert_ne!(clean, package_digest(&root)?, "{}", dir.display());
            fs::remove_file(overrides(dir))?;
        }
        assert_eq!(clean, package_digest(&root)?);
        Ok(())
    }

    #[test]
    fn dependency_tools_source_roots_invalidate_package_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        let dep = tmp.path().join("dep");
        fs::create_dir(&root)?;
        fs::create_dir_all(dep.join("tools"))?;
        fs::write(
            root.join("lakefile.toml"),
            "[[require]]\nname='dep'\npath='../dep'",
        )?;
        let source = dep.join("tools/Proof.lean");
        for (file, config) in [
            (
                "lakefile.toml",
                "name='dep'\nsrcDir='tools'\n[[lean_lib]]\nname='Proof'",
            ),
            (
                "lakefile.toml",
                "name='dep'\n[[lean_lib]]\nname='Proof'\nsrcDir='./tools'",
            ),
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\npackage dep\nlean_lib Proof where\n  srcDir := \"tools\"\n",
            ),
        ] {
            fs::write(dep.join(file), config)?;
            fs::write(&source, "def proof := 1")?;
            let modules = super::super::collect_modules(&dep)?;
            assert_eq!(modules, ["Proof"]);
            let warm = package_digest(&root)?;
            assert_eq!(warm, package_digest(&root)?);
            fs::write(&source, "def proof := 2")?;
            assert_ne!(warm, package_digest(&root)?);
            fs::remove_file(dep.join(file))?;
        }
        Ok(())
    }

    #[test]
    fn transitive_lake_sources_invalidate_an_unchanged_manifest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        let middle = tmp.path().join("middle");
        let helper = tmp.path().join("helper");
        let leaf = tmp.path().join("leaf");
        for dir in [&root, &middle, &helper, &leaf] {
            fs::create_dir(dir)?;
        }
        fs::write(
            root.join("lakefile.toml"),
            "[[require]]\nname='middle'\npath='../middle'",
        )?;
        fs::write(root.join("lake-manifest.json"), r#"{"packages":[]}"#)?;
        fs::write(
            middle.join("lakefile.lean"),
            r#"import Lake
open Lake DSL
package middle
-- require absent from "../absent"
require helper from
  ".." / "helper"
"#,
        )?;
        fs::write(
            helper.join("lake-manifest.json"),
            r#"{"packages":[
            {"type":"git","name":"remote"},
            {"type":"path","name":"leaf","dir":"../leaf"}
        ]}"#,
        )?;
        fs::write(
            leaf.join("lakefile.toml"),
            "[[require]]\nname='root'\nsource={type='path', dir='../root/.'}",
        )?;
        let proof = helper.join("Proof.lean");
        fs::write(&proof, "def n := 1")?;
        let initial = package_digest(&root)?;
        assert_eq!(initial, package_digest(&root)?);
        fs::write(&proof, "def n := 2")?;
        let changed = package_digest(&root)?;
        assert_ne!(initial, changed);
        fs::create_dir(leaf.join("target"))?;
        fs::write(leaf.join("target/Proof.lean"), "def m := 3")?;
        assert_ne!(changed, package_digest(&root)?);
        fs::remove_dir_all(&leaf)?;
        let err = package_digest(&root).expect_err("missing transitive dependency");
        assert!(err.to_string().contains("leaf"), "{err}");
        Ok(())
    }

    #[test]
    fn nested_subpackage_dependencies_resolve_against_their_parent() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        let helper = tmp.path().join("helper");
        let leaf = tmp.path().join("leaf");
        for dir in [&root, &root.join("Spec"), &helper, &leaf] {
            fs::create_dir_all(dir)?;
        }
        fs::write(root.join("lakefile.toml"), "name='root'")?;
        fs::write(
            root.join("Spec/lakefile.toml"),
            "[[require]]\nname='helper'\npath='../../helper'",
        )?;
        fs::write(
            root.join("Spec/lake-manifest.json"),
            r#"{"packages":[{"type":"path","name":"leaf","dir":"../../leaf"},{"type":"reservoir","name":"remote"}]}"#,
        )?;
        let helper_proof = helper.join("Proof.lean");
        let leaf_proof = leaf.join("Proof.lean");
        fs::write(&helper_proof, "def n := 1")?;
        fs::write(&leaf_proof, "def m := 1")?;
        let initial = package_digest(&root)?;
        assert_eq!(initial, package_digest(&root)?);
        fs::write(&helper_proof, "def n := 2")?;
        let helper_changed = package_digest(&root)?;
        assert_ne!(initial, helper_changed);
        fs::write(&leaf_proof, "def m := 2")?;
        assert_ne!(helper_changed, package_digest(&root)?);

        let mut edges = Edges::default();
        dependencies(
            &root,
            Path::new("Spec/lakefile.toml"),
            b"srcDir='../../shared'\n[[require]]\nname='helper'\npath='../../helper'",
            &mut edges,
        )?;
        assert_eq!(
            edges,
            Edges {
                packages: BTreeSet::from([PathBuf::from("Spec/../../helper")]),
                sources: BTreeSet::from([PathBuf::from("Spec/../../shared")]),
            }
        );
        Ok(())
    }

    #[test]
    fn external_source_dirs_invalidate_package_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        let shared = tmp.path().join("shared");
        fs::create_dir_all(root.join("src"))?;
        fs::create_dir_all(shared.join("tools"))?;
        let sources = [shared.join("Shared.lean"), shared.join("tools/Hidden.lean")];
        for config in [
            "srcDir='../shared'",
            "[[lean_lib]]\nname='Shared'\nsrcDir='../shared'",
            "[[lean_exe]]\nname='tool'\nsrcDir='../shared'",
            "srcDir='src'\n[[lean_lib]]\nname='Shared'\nsrcDir='../../shared'",
        ] {
            fs::write(root.join("lakefile.toml"), config)?;
            for source in &sources {
                fs::write(source, "def n := 1")?;
                let warm = package_digest(&root)?;
                assert_eq!(warm, package_digest(&root)?);
                fs::write(source, "def n := 2")?;
                assert_ne!(warm, package_digest(&root)?, "{config}: {}", source.display());
            }
        }

        let mut inputs = Vec::new();
        collect_inputs(&root, &mut inputs)?;
        assert!(inputs.iter().any(|path| path.ends_with("shared/Shared.lean")));
        fs::write(&sources[0], "namespace Lean")?;
        assert!(scan(&root).is_err());
        fs::write(&sources[0], "def n := 3")?;
        let modules = super::super::collect_modules(&root)?;
        assert_eq!(modules, ["Shared", "tools.Hidden"]);

        fs::write(root.join("lakefile.toml"), "srcDir='src'")?;
        let internal = package_digest(&root)?;
        fs::write(&sources[0], "def n := 4")?;
        assert_eq!(internal, package_digest(&root)?);

        fs::write(root.join("lakefile.toml"), "srcDir='../shared'")?;
        fs::remove_dir_all(&shared)?;
        let err = package_digest(&root).expect_err("missing external source directory");
        assert!(err.to_string().contains("shared"), "{err}");
        Ok(())
    }

    #[test]
    fn included_files_invalidate_package_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        fs::create_dir(&root)?;
        let proof = root.join("Proof.lean");
        fs::write(
            &proof,
            "def law : String := include_str \"../data/law.txt\"\ndef note : String := include_str\n  -- kept beside the proof\n  /- nested /- comment -/ -/ \"note.txt\"\n-- mentions include_str. without a path\n",
        )?;
        assert_eq!(
            included_paths(&fs::read_to_string(&proof)?)?,
            ["../data/law.txt", "note.txt"]
        );
        let absent = package_digest(&root)?;
        assert_eq!(absent, package_digest(&root)?);
        fs::create_dir(tmp.path().join("data"))?;
        fs::write(tmp.path().join("data/law.txt"), "a")?;
        let present = package_digest(&root)?;
        assert_ne!(absent, present);
        fs::write(tmp.path().join("data/law.txt"), "b")?;
        let changed = package_digest(&root)?;
        assert_ne!(present, changed);
        fs::write(root.join("note.txt"), "n")?;
        assert_ne!(changed, package_digest(&root)?);

        fs::write(&proof, "def law : String := include_str \"..\\x2fdata\"")?;
        assert!(package_digest(&root).is_err());
        fs::write(&proof, "def law : String := include_str \"data")?;
        assert!(package_digest(&root).is_err());
        Ok(())
    }

    #[test]
    fn only_paths_that_leave_the_package_are_external() {
        for inside in ["", ".", "src", "src/../lib", "./a/b/../.."] {
            assert!(!leaves_package(Path::new(inside)), "{inside}");
        }
        for outside in ["..", "../shared", "src/../../shared", "/abs", "a/../../b"] {
            assert!(leaves_package(Path::new(outside)), "{outside}");
        }
    }

    #[test]
    fn translate_config_is_memoized_on_directory_and_lakefile_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path().join("pkg");
        fs::create_dir(&dir)?;
        let lakefile = b"import Lake\nopen Lake DSL\npackage pkg\n";
        let seeded = "[[require]]\nname='seeded'\npath='../seeded'\n".to_owned();
        translate_config_memo()
            .lock()
            .expect("memo")
            .insert(
                (dir.clone(), *blake3::hash(lakefile).as_bytes(), Vec::new()),
                seeded.clone(),
            );
        assert_eq!(translate_config(&dir, lakefile, &[])?, seeded);
        let mut edges = Edges::default();
        dependencies(tmp.path(), Path::new("pkg/lakefile.lean"), lakefile, &mut edges)?;
        assert_eq!(
            edges.packages,
            BTreeSet::from([PathBuf::from("pkg/../seeded")])
        );
        assert!(edges.sources.is_empty());
        Ok(())
    }

    #[test]
    fn invalid_dependency_or_source_never_yields_a_partial_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path();
        let manifest = dir.join("lake-manifest.json");
        fs::write(&manifest, r#"{"packages":[{"type":"path"}]}"#)?;
        assert!(package_digest(dir).is_err());
        fs::write(&manifest, r#"{"packages":[{"type":"path","dir":"dep"}]}"#)?;
        assert!(package_digest(dir).is_err());
        fs::write(dir.join("dep"), "")?;
        assert!(package_digest(dir).is_err());
        fs::remove_file(dir.join("dep"))?;
        fs::create_dir(dir.join("dep"))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let dep = dir.join("dep");
            fs::set_permissions(&dep, fs::Permissions::from_mode(0o000))?;
            if fs::read_dir(&dep).is_err() {
                assert_eq!(
                    package_digest(dir)
                        .expect_err("unreadable dependency")
                        .kind(),
                    io::ErrorKind::PermissionDenied
                );
            }
            fs::set_permissions(&dep, fs::Permissions::from_mode(0o700))?;
            std::os::unix::fs::symlink("missing", dir.join("dep/Broken.lean"))?;
            assert!(package_digest(dir).is_err());
        }
        Ok(())
    }

    #[test]
    fn policy_and_digest_include_target_and_hidden_sources() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path();
        let empty = package_digest(dir)?;
        for ignored in [".lake", ".git", "tools"] {
            fs::create_dir(dir.join(ignored))?;
            fs::write(dir.join(ignored).join("Ignore.lean"), "namespace Lean")?;
        }
        assert_eq!(empty, package_digest(dir)?);
        scan(dir)?;
        for included in ["target", ".hidden"] {
            let child = dir.join(included);
            fs::create_dir(&child)?;
            fs::write(child.join("Policy.lean"), "namespace Lean")?;
            assert_ne!(empty, package_digest(dir)?);
            assert!(scan(dir).is_err());
            fs::remove_dir_all(child)?;
        }
        Ok(())
    }
}
