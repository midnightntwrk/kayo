#![forbid(unsafe_code)]
//! Pure `kayo.toml` package manifest parser (zero WASM/hook runtime dependencies).

use crate::lang::span::LangError;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawKayoManifest {
    package: RawKayoPackage,
    #[serde(default)]
    hooks: BTreeMap<String, RawHookLinkSpec>,
    #[serde(default)]
    check: RawKayoCheckSection,
    #[serde(default)]
    grammar: Vec<RawKayoGrammarDecl>,
    #[serde(default)]
    dependencies: BTreeMap<String, RawDepSpec>,
    #[serde(default)]
    ide: Option<RawIdeSection>,
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawIdeSection {
    #[serde(default)]
    entry: Option<PathBuf>,
    #[serde(default)]
    grammar: Option<String>,
    #[serde(default)]
    extensions: Vec<String>,
    #[serde(default)]
    diag: Option<String>,
    #[serde(default)]
    symbols: Option<String>,
    #[serde(default)]
    refs: Option<String>,
    #[serde(default)]
    hover: Option<String>,
}

#[derive(Debug, Deserialize)]
#[serde(untagged)]
enum RawDepSpec {
    Version(String),
    Table(RawDepTable),
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawDepTable {
    #[serde(default)]
    path: Option<PathBuf>,
    #[serde(default)]
    version: Option<String>,
    #[serde(default)]
    rev: Option<String>,
    #[serde(default)]
    package: Option<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawKayoGrammarDecl {
    name: String,
    #[serde(default)]
    extensions: Vec<String>,
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawKayoCheckSection {
    /// Rules intentionally resolved by declaration order (e.g. catch-all fallback or guard rules),
    /// written as `"Machine::rule"`.
    #[serde(default)]
    ordered_rules: Vec<String>,
    /// Exact rule pairs intentionally resolved by declaration order, written in the unresolved
    /// overlap format `"Machine: a <-> b"`. Supersedes the over-waiving `ordered_rules`.
    #[serde(default)]
    ordered_pairs: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawKayoPackage {
    #[serde(default)]
    name: String,
    #[serde(default = "default_pkg_version")]
    version: String,
    #[serde(default)]
    edition: Option<String>,
    entry: PathBuf,
}

fn default_pkg_version() -> String {
    "0.1.0".to_owned()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawHookLinkSpec {
    #[serde(default)]
    wasm: Option<PathBuf>,
    #[serde(default, rename = "crate")]
    crate_dir: Option<PathBuf>,
}

/// Hook implementation linkage declared under `[hooks.<Name>]` in `kayo.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HookLinkSpec {
    /// Optional compiled WASM guest module path (relative to `kayo.toml`).
    pub wasm: Option<PathBuf>,
    /// Optional Rust guest crate directory (relative to `kayo.toml`).
    pub crate_dir: Option<PathBuf>,
}

/// Dependency declared under `[dependencies]` in `kayo.toml`
/// (`name = "1.2.0"` or `name = { path = "../name", version = "..", rev = "..", package = ".." }`).
///
/// The dependency key is imported as its identifier form ([`import_ident`]: `kayo-regex` is
/// imported as `kayo_regex`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DepSpec {
    /// Package name when it differs from the dependency key (`rx = { package = "kayo-regex" }`).
    pub package: Option<String>,
    /// Local source directory, relative to the declaring `kayo.toml`.
    pub path: Option<PathBuf>,
    /// Required package version.
    pub version: Option<String>,
    /// Pinned source revision.
    pub rev: Option<String>,
}

impl DepSpec {
    /// Package name this dependency must resolve to: [`Self::package`], else the dependency key.
    #[must_use]
    pub fn package_name<'a>(&'a self, key: &'a str) -> &'a str {
        self.package.as_deref().unwrap_or(key)
    }
}

/// Identifier form of a package name or dependency key (`kayo-regex` -> `kayo_regex`): the
/// spelling of the package in `import pkg::mod::{..};` and in loaded module identifiers.
#[must_use]
pub fn import_ident(name: &str) -> String {
    name.replace('-', "_")
}

fn is_ident(s: &str) -> bool {
    let mut chars = s.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Declarative grammar-to-file-extension mapping (`[[grammar]]` in `kayo.toml`, `FMT-28a`)
/// enabling zero-flag polyglot `kayo fmt` routing.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GrammarManifestDecl {
    /// Name of a `grammar <Name>` declared in this package.
    pub name: String,
    /// File extensions (normalized lowercase without leading `.`, e.g. `["core"]`).
    pub extensions: Vec<String>,
}

/// Declarative IDE semantic provider configuration (`[ide]` in `kayo.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct IdeManifestSpec {
    /// Optional `grammar <Name>` declared in this package for target documents.
    pub grammar: Option<String>,
    /// Target document file extensions (normalized lowercase without leading `.`, e.g. `["toy"]`).
    pub extensions: Vec<String>,
    /// Optional World-2 query/function entrypoint returning target diagnostics.
    pub diag: Option<String>,
    /// Optional World-2 query/function entrypoint returning target symbols.
    pub symbols: Option<String>,
    /// Optional World-2 query/function entrypoint returning target references.
    pub refs: Option<String>,
    /// Optional World-2 query/function entrypoint returning target hover information.
    pub hover: Option<String>,
}

fn ide_manifest_spec(section: RawIdeSection) -> IdeManifestSpec {
    IdeManifestSpec {
        grammar: section.grammar,
        extensions: section
            .extensions
            .into_iter()
            .map(|e| e.trim().trim_start_matches('.').to_ascii_lowercase())
            .filter(|e| !e.is_empty())
            .collect(),
        diag: section.diag,
        symbols: section.symbols,
        refs: section.refs,
        hover: section.hover,
    }
}

/// Parsed `kayo.toml` package manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KayoManifest {
    /// Package name (`[package] name`).
    pub name: String,
    /// Package version (`[package] version`).
    pub version: String,
    /// Language edition (`[package] edition`).
    pub edition: Option<String>,
    /// Entry `.kayo` file path relative to the manifest directory.
    pub entry: PathBuf,
    /// Entry `.kayo` file of the `[ide]` hooks relative to the manifest directory, when the
    /// package entry does not import them.
    pub ide_entry: Option<PathBuf>,
    /// Directory containing `kayo.toml`.
    pub root_dir: PathBuf,
    /// External hook bindings (`[hooks.<Name>]`).
    pub hooks: BTreeMap<String, HookLinkSpec>,
    /// Rules explicitly declared as priority-ordered (`[check] ordered_rules = ["Machine::rule"]`).
    /// Deprecated: waives every pair touching the rule; prefer [`Self::ordered_pairs`].
    pub ordered_rules: Vec<String>,
    /// Exact overlap pairs waived as priority-ordered
    /// (`[check] ordered_pairs = ["Machine: a <-> b"]`, the unresolved-overlap entry format).
    pub ordered_pairs: Vec<String>,
    /// Optional polyglot grammar file-extension mappings (`[[grammar]]`).
    pub grammars: Vec<GrammarManifestDecl>,
    /// Package dependencies (`[dependencies]`) importable as `import pkg::mod::{..};`.
    pub dependencies: BTreeMap<String, DepSpec>,
    /// Optional IDE semantic provider configuration (`[ide]`).
    pub ide: Option<IdeManifestSpec>,
}

impl KayoManifest {
    /// Parse a `kayo.toml` file from disk.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] on I/O failure or malformed manifest.
    pub fn load(path: &Path) -> Result<Self, LangError> {
        let manifest_path = if path.is_dir() {
            path.join("kayo.toml")
        } else {
            path.to_path_buf()
        };
        let root_dir = manifest_path
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let raw = std::fs::read_to_string(&manifest_path).map_err(|e| LangError::Io {
            context: manifest_path.display().to_string(),
            detail: e.to_string(),
        })?;
        Self::parse(&raw, root_dir)
    }

    /// Parse `kayo.toml` text given its root directory (rejecting unknown sections/fields).
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if TOML parsing fails, unknown fields exist, or `[package] entry` is missing.
    pub fn parse(src: &str, root_dir: PathBuf) -> Result<Self, LangError> {
        let context = root_dir.join("kayo.toml").display().to_string();
        let raw: RawKayoManifest = toml::from_str(src).map_err(|e| LangError::Io {
            context,
            detail: format!("kayo.toml parse error: {e}"),
        })?;
        let hooks = raw
            .hooks
            .into_iter()
            .map(|(k, v)| {
                (
                    k,
                    HookLinkSpec {
                        wasm: v.wasm.map(|p| root_dir.join(p)),
                        crate_dir: v.crate_dir.map(|p| root_dir.join(p)),
                    },
                )
            })
            .collect();
        let grammars = raw
            .grammar
            .into_iter()
            .map(|g| GrammarManifestDecl {
                name: g.name,
                extensions: g
                    .extensions
                    .into_iter()
                    .map(|e| e.trim().trim_start_matches('.').to_ascii_lowercase())
                    .filter(|e| !e.is_empty())
                    .collect(),
            })
            .collect();
        let mut dependencies = BTreeMap::new();
        let mut idents: BTreeMap<String, String> = BTreeMap::new();
        let dep_error = |detail: String| LangError::Io {
            context: format!("{} [dependencies]", root_dir.join("kayo.toml").display()),
            detail,
        };
        for (name, spec) in raw.dependencies {
            let spec = match spec {
                RawDepSpec::Version(version) => DepSpec {
                    version: Some(version),
                    ..DepSpec::default()
                },
                RawDepSpec::Table(t) => DepSpec {
                    package: t.package,
                    path: t.path,
                    version: t.version,
                    rev: t.rev,
                },
            };
            let ident = import_ident(&name);
            if !is_ident(&ident) {
                return Err(dep_error(format!(
                    "dependency key `{name}` is not importable: its identifier form `{ident}` \
                     must match `[a-zA-Z_][a-zA-Z0-9_]*`"
                )));
            }
            if let Some(package) = &spec.package
                && !is_ident(&import_ident(package))
            {
                return Err(dep_error(format!(
                    "dependency `{name}` names package `{package}`, whose identifier form `{}` \
                     must match `[a-zA-Z_][a-zA-Z0-9_]*`",
                    import_ident(package)
                )));
            }
            if let Some(prior) = idents.insert(ident.clone(), name.clone()) {
                return Err(dep_error(format!(
                    "dependencies `{prior}` and `{name}` are both imported as `{ident}`"
                )));
            }
            dependencies.insert(name, spec);
        }
        let ide_entry = raw.ide.as_ref().and_then(|section| section.entry.clone());
        let ide = raw.ide.map(ide_manifest_spec);
        Ok(Self {
            name: raw.package.name,
            version: raw.package.version,
            edition: raw.package.edition,
            entry: raw.package.entry,
            ide_entry,
            root_dir,
            hooks,
            ordered_rules: raw.check.ordered_rules,
            ordered_pairs: raw.check.ordered_pairs,
            grammars,
            dependencies,
            ide,
        })
    }

    /// Source directory of dependency `name`, resolved against [`Self::root_dir`].
    #[must_use]
    pub fn dependency_dir(&self, name: &str) -> Option<PathBuf> {
        let path = self.dependencies.get(name)?.path.as_ref()?;
        Some(self.root_dir.join(path))
    }

    /// Dependency key imported as `ident` (`kayo_regex` names the key `kayo-regex`).
    #[must_use]
    pub fn dependency_key(&self, ident: &str) -> Option<&str> {
        self.dependencies
            .keys()
            .find(|key| import_ident(key) == ident)
            .map(String::as_str)
    }

    /// Directory holding this package's modules (the directory of [`Self::entry_path`]).
    #[must_use]
    pub fn module_dir(&self) -> PathBuf {
        let entry = self.entry_path();
        entry
            .parent()
            .map_or_else(|| self.root_dir.clone(), Path::to_path_buf)
    }

    /// Split unresolved overlap entries (`"Machine: a <-> b"`) into those still unresolved after
    /// the exact per-pair `ordered_pairs` waivers, and the waivers that matched no entry (stale
    /// waivers, to be reported as `stale-ordered-pair`).
    #[must_use]
    pub fn apply_ordered_pairs(&self, unresolved: &[String]) -> (Vec<String>, Vec<String>) {
        let remaining = unresolved
            .iter()
            .filter(|e| !self.ordered_pairs.contains(e))
            .cloned()
            .collect();
        let stale = self
            .ordered_pairs
            .iter()
            .filter(|w| !unresolved.contains(w))
            .cloned()
            .collect();
        (remaining, stale)
    }

    /// Absolute/resolved path to the entry `.kayo` file.
    #[must_use]
    pub fn entry_path(&self) -> PathBuf {
        self.root_dir.join(&self.entry)
    }

    /// Resolved path to the `.kayo` file that declares or imports the `[ide]` hooks.
    #[must_use]
    pub fn ide_entry_path(&self) -> PathBuf {
        self.root_dir.join(self.ide_entry.as_ref().unwrap_or(&self.entry))
    }
}

/// A package of a resolved [`KayoWorkspace`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedPackage {
    /// The package manifest.
    pub manifest: KayoManifest,
    /// Canonical directory of `kayo.toml`.
    pub canonical_root: PathBuf,
    /// Direct dependencies: import identifier of each dependency key to the package identifier
    /// ([`import_ident`] of its package name) it resolves to.
    pub dependencies: BTreeMap<String, String>,
}

/// Failure while resolving the `[dependencies]` graph of a workspace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorkspaceError {
    /// The package dependency graph has a cycle (`chain` starts and ends with the same package).
    Cycle {
        /// Package identifiers along the cycle.
        chain: Vec<String>,
    },
    /// A dependency has no local `path` (registry and `rev`-only sources are not resolvable).
    UnsupportedSource {
        /// Declaring package.
        package: String,
        /// Dependency name.
        dependency: String,
    },
    /// A dependency's `kayo.toml` declares a `[package] name` other than the package its
    /// dependency entry names (its `package`, else its key), up to `-`/`_` spelling.
    NameMismatch {
        /// Dependency key.
        dependency: String,
        /// Package name the dependency entry names.
        expected: String,
        /// Name in the dependency's manifest.
        found: String,
    },
    /// One package identifier resolves to two different directories.
    Conflict {
        /// Package identifier.
        package: String,
        /// First resolved directory.
        first: PathBuf,
        /// Second resolved directory.
        second: PathBuf,
    },
    /// A dependency manifest failed to load.
    Manifest(LangError),
}

impl WorkspaceError {
    /// Converts this error into a [`LangError`] attributed to `span` in the importing module.
    #[must_use]
    pub fn into_lang_error(self, span: crate::lang::span::Span) -> LangError {
        match self {
            Self::Cycle { chain } => LangError::refusal(
                "import-cycle",
                span,
                format!("circular package dependency `{}`", chain.join(" -> ")),
            ),
            Self::UnsupportedSource {
                package,
                dependency,
            } => LangError::Io {
                context: format!("kayo.toml [dependencies] of `{package}`"),
                detail: format!("dependency `{dependency}` has no local `path`"),
            },
            Self::NameMismatch {
                dependency,
                expected,
                found,
            } => LangError::Io {
                context: "kayo.toml [dependencies]".to_owned(),
                detail: format!(
                    "dependency `{dependency}` names package `{expected}` but resolves to package `{found}`"
                ),
            },
            Self::Conflict {
                package,
                first,
                second,
            } => LangError::Io {
                context: "kayo.toml [dependencies]".to_owned(),
                detail: format!(
                    "package `{package}` resolves to both `{}` and `{}`",
                    first.display(),
                    second.display()
                ),
            },
            Self::Manifest(err) => err,
        }
    }
}

/// Resolved, acyclic package graph rooted at one `kayo.toml`: one directory per package
/// identifier ([`import_ident`] of the package name).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KayoWorkspace {
    /// Root package identifier.
    pub root: String,
    /// Every package of the workspace (including the root) by package identifier.
    pub packages: BTreeMap<String, ResolvedPackage>,
    /// Package identifiers in dependency order (every package after all of its dependencies).
    pub order: Vec<String>,
}

impl KayoWorkspace {
    /// Resolves the transitive `[dependencies]` of `root` through local `path` sources.
    ///
    /// # Errors
    ///
    /// Returns [`WorkspaceError`] on a dependency cycle, a non-`path` source, a package-name
    /// mismatch or conflict, or an unreadable dependency manifest.
    pub fn load(root: KayoManifest) -> Result<Self, WorkspaceError> {
        Self::load_confined(root, None)
    }

    /// Same as [`Self::load`], rejecting any dependency directory, manifest, or entry path whose
    /// canonical path escapes `confined_root` before reading from disk.
    ///
    /// # Errors
    ///
    /// Returns [`WorkspaceError`] on confinement escape, dependency cycle, non-`path` source,
    /// package-name mismatch or conflict, or unreadable dependency manifest.
    pub fn load_confined(
        root: KayoManifest,
        confined_root: Option<&Path>,
    ) -> Result<Self, WorkspaceError> {
        let canon_confined = confined_root.map(canonical);
        let root_id = import_ident(&root.name);
        let canonical_root = canonical(&root.root_dir);
        let mut ws = Self {
            root: root_id.clone(),
            packages: BTreeMap::new(),
            order: Vec::new(),
        };
        ws.packages.insert(
            root_id.clone(),
            ResolvedPackage {
                manifest: root,
                canonical_root,
                dependencies: BTreeMap::new(),
            },
        );
        let mut stack = vec![root_id.clone()];
        ws.visit(&root_id, &mut stack, canon_confined.as_deref())?;
        Ok(ws)
    }

    fn visit(
        &mut self,
        id: &str,
        stack: &mut Vec<String>,
        confined_root: Option<&Path>,
    ) -> Result<(), WorkspaceError> {
        let Some(pkg) = self.packages.get(id) else {
            return Ok(());
        };
        let manifest = pkg.manifest.clone();
        for (key, spec) in &manifest.dependencies {
            let expected = spec.package_name(key);
            let dep = import_ident(expected);
            if let Some(pos) = stack.iter().position(|p| *p == dep) {
                let mut chain = stack[pos..].to_vec();
                chain.push(dep);
                return Err(WorkspaceError::Cycle { chain });
            }
            let dir =
                manifest
                    .dependency_dir(key)
                    .ok_or_else(|| WorkspaceError::UnsupportedSource {
                        package: manifest.name.clone(),
                        dependency: key.clone(),
                    })?;
            if let Some(root) = confined_root {
                check_manifest_path_confined(&dir, root)?;
                check_manifest_path_confined(&dir.join("kayo.toml"), root)?;
            }
            let canonical_root = canonical(&dir);
            if let Some(existing) = self.packages.get(&dep) {
                if existing.canonical_root != canonical_root {
                    return Err(WorkspaceError::Conflict {
                        package: dep,
                        first: existing.canonical_root.clone(),
                        second: canonical_root,
                    });
                }
            } else {
                let dep_manifest = KayoManifest::load(&dir).map_err(WorkspaceError::Manifest)?;
                if let Some(root) = confined_root {
                    check_manifest_path_confined(&dep_manifest.entry_path(), root)?;
                }
                if import_ident(&dep_manifest.name) != dep {
                    return Err(WorkspaceError::NameMismatch {
                        dependency: key.clone(),
                        expected: expected.to_owned(),
                        found: dep_manifest.name,
                    });
                }
                self.packages.insert(
                    dep.clone(),
                    ResolvedPackage {
                        manifest: dep_manifest,
                        canonical_root,
                        dependencies: BTreeMap::new(),
                    },
                );
            }
            if let Some(pkg) = self.packages.get_mut(id) {
                pkg.dependencies.insert(import_ident(key), dep.clone());
            }
            if self.order.contains(&dep) {
                continue;
            }
            stack.push(dep.clone());
            self.visit(&dep, stack, confined_root)?;
            stack.pop();
        }
        if !self.order.iter().any(|p| p == id) {
            self.order.push(id.to_owned());
        }
        Ok(())
    }

    /// Resolves the dependency imported as `ident` from package `from`, returning its package
    /// identifier and package.
    #[must_use]
    pub fn dependency_of(&self, from: &str, ident: &str) -> Option<(&str, &ResolvedPackage)> {
        let id = self.packages.get(from)?.dependencies.get(ident)?;
        self.packages.get_key_value(id).map(|(id, pkg)| (id.as_str(), pkg))
    }
}

fn canonical(dir: &Path) -> PathBuf {
    std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf())
}

fn check_manifest_path_confined(path: &Path, canon_root: &Path) -> Result<(), WorkspaceError> {
    let canon = std::fs::canonicalize(path).map_err(|e| {
        WorkspaceError::Manifest(LangError::Io {
            context: path.display().to_string(),
            detail: e.to_string(),
        })
    })?;
    if !canon.starts_with(canon_root) {
        return Err(WorkspaceError::Manifest(LangError::refusal(
            crate::lang::WORKSPACE_ROOT_ESCAPE_CODE,
            crate::lang::span::Span::new(0, 0, 1, 1),
            format!(
                "path `{}` escapes configured `--workspace-root`",
                path.display()
            ),
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    fn write_pkg(dir: &Path, name: &str, deps: &[(&str, &str)]) {
        std::fs::create_dir_all(dir).expect("mkdir");
        let mut toml = format!("[package]\nname = \"{name}\"\nentry = \"main.kayo\"\n");
        if !deps.is_empty() {
            toml.push_str("\n[dependencies]\n");
            for (dep, path) in deps {
                writeln!(toml, "{dep} = {{ path = \"{path}\" }}").expect("format");
            }
        }
        std::fs::write(dir.join("kayo.toml"), toml).expect("write kayo.toml");
    }

    #[test]
    fn parses_dependencies_and_edition() {
        let m = KayoManifest::parse(
            "[package]\nname = \"app\"\nedition = \"2026\"\nentry = \"main.kayo\"\n\n\
             [dependencies]\nstdlib = { path = \"../stdlib\", version = \"0.1.0\" }\n\
             remote = \"1.2.3\"\npinned = { rev = \"abc123\" }\n",
            PathBuf::from("/ws/app"),
        )
        .expect("manifest");
        assert_eq!(m.edition.as_deref(), Some("2026"));
        assert_eq!(
            m.dependencies["stdlib"],
            DepSpec {
                package: None,
                path: Some(PathBuf::from("../stdlib")),
                version: Some("0.1.0".to_owned()),
                rev: None,
            }
        );
        assert_eq!(m.dependencies["remote"].version.as_deref(), Some("1.2.3"));
        assert_eq!(m.dependencies["pinned"].rev.as_deref(), Some("abc123"));
        assert_eq!(
            m.dependency_dir("stdlib"),
            Some(PathBuf::from("/ws/app/../stdlib"))
        );
        assert_eq!(m.dependency_dir("remote"), None);
        assert!(
            KayoManifest::parse(
                "[package]\nentry = \"m.kayo\"\n[dependencies]\nx = { git = \"u\" }\n",
                PathBuf::from("/ws")
            )
            .is_err(),
            "unknown dependency fields are rejected"
        );
    }

    #[test]
    fn dependency_keys_import_as_identifiers_and_reject_collisions() {
        let parse = |deps: &str| {
            KayoManifest::parse(
                &format!("[package]\nname = \"app\"\nentry = \"m.kayo\"\n[dependencies]\n{deps}"),
                PathBuf::from("/ws/app"),
            )
        };
        let m = parse(
            "kayo-regex = { path = \"../kayo-regex\" }\n\
             rx = { package = \"kayo-regex\", path = \"../kayo-regex\" }\n",
        )
        .expect("manifest");
        assert_eq!(m.dependency_key("kayo_regex"), Some("kayo-regex"));
        assert_eq!(m.dependency_key("kayo-regex"), None);
        assert_eq!(m.dependency_key("rx"), Some("rx"));
        assert_eq!(m.dependencies["rx"].package_name("rx"), "kayo-regex");
        for (deps, want) in [
            (
                "foo-bar = { path = \"a\" }\nfoo_bar = { path = \"b\" }\n",
                "dependencies `foo-bar` and `foo_bar` are both imported as `foo_bar`",
            ),
            (
                "foo_bar = { path = \"a\" }\n\"foo-bar\" = { package = \"x\", path = \"b\" }\n",
                "dependencies `foo-bar` and `foo_bar` are both imported as `foo_bar`",
            ),
            ("\"1x\" = { path = \"a\" }\n", "dependency key `1x` is not importable"),
            (
                "y = { package = \"a.b\", path = \"a\" }\n",
                "dependency `y` names package `a.b`",
            ),
        ] {
            let err = parse(deps).expect_err(deps).to_string();
            assert!(err.contains(want), "{deps}: {err}");
        }
    }

    #[test]
    fn workspace_keys_packages_by_identifier_and_rejects_spelling_conflicts() {
        let tmp = std::env::temp_dir().join(format!("kayo-ws-ident-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        write_pkg(
            &tmp.join("app"),
            "app",
            &[("left", "../left"), ("foo-bar", "../foo-bar")],
        );
        write_pkg(&tmp.join("left"), "left", &[("foo_bar", "../foo-bar")]);
        write_pkg(&tmp.join("foo-bar"), "foo-bar", &[]);
        let ws = KayoWorkspace::load(KayoManifest::load(&tmp.join("app")).expect("app"))
            .expect("one package under both spellings");
        assert_eq!(ws.order, ["foo_bar", "left", "app"]);
        assert_eq!(
            ws.dependency_of("left", "foo_bar").map(|(id, p)| (id, p.manifest.name.as_str())),
            Some(("foo_bar", "foo-bar"))
        );
        write_pkg(&tmp.join("foo_bar"), "foo_bar", &[]);
        write_pkg(&tmp.join("left"), "left", &[("foo_bar", "../foo_bar")]);
        let err = KayoWorkspace::load(KayoManifest::load(&tmp.join("app")).expect("app"))
            .expect_err("two packages share the identifier `foo_bar`");
        assert!(
            matches!(&err, WorkspaceError::Conflict { package, .. } if package == "foo_bar"),
            "{err:?}"
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn workspace_resolves_diamond_in_dependency_order_and_rejects_cycles() {
        let tmp = std::env::temp_dir().join(format!("kayo-ws-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        write_pkg(
            &tmp.join("app"),
            "app",
            &[("left", "../left"), ("right", "../right")],
        );
        write_pkg(&tmp.join("left"), "left", &[("base", "../base")]);
        write_pkg(&tmp.join("right"), "right", &[("base", "../base")]);
        write_pkg(&tmp.join("base"), "base", &[]);
        let ws = KayoWorkspace::load(KayoManifest::load(&tmp.join("app")).expect("app"))
            .expect("diamond resolves");
        assert_eq!(ws.order, ["base", "left", "right", "app"]);
        assert!(ws.dependency_of("left", "base").is_some());
        assert!(
            ws.dependency_of("app", "base").is_none(),
            "base is not a direct dependency of app"
        );

        write_pkg(&tmp.join("base"), "base", &[("app", "../app")]);
        let err = KayoWorkspace::load(KayoManifest::load(&tmp.join("app")).expect("app"))
            .expect_err("cycle");
        assert_eq!(
            err,
            WorkspaceError::Cycle {
                chain: ["app", "left", "base", "app"].map(str::to_owned).to_vec()
            }
        );
        let lang = err.into_lang_error(crate::lang::span::Span::default());
        assert_eq!(lang.refusal_code(), Some("import-cycle"));
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn parses_ide_section_and_rejects_unknown_fields() {
        let m = KayoManifest::parse(
            "[package]\nname = \"toy\"\nentry = \"main.kayo\"\n\n\
             [ide]\ngrammar = \"ToyLang\"\nextensions = [\".TOY\", \" toy2 \", \"\"]\n\
             diag = \"ide_diag\"\nsymbols = \"ide_symbols\"\nrefs = \"ide_refs\"\n\
             hover = \"ide_hover\"\n",
            PathBuf::from("/ws/toy"),
        )
        .expect("manifest with [ide]");
        assert_eq!(
            m.ide,
            Some(IdeManifestSpec {
                grammar: Some("ToyLang".to_owned()),
                extensions: vec!["toy".to_owned(), "toy2".to_owned()],
                diag: Some("ide_diag".to_owned()),
                symbols: Some("ide_symbols".to_owned()),
                refs: Some("ide_refs".to_owned()),
                hover: Some("ide_hover".to_owned()),
            })
        );

        let minimal = KayoManifest::parse(
            "[package]\nname = \"isa\"\nentry = \"main.kayo\"\n\n\
             [ide]\ndiag = \"isa_diag\"\n",
            PathBuf::from("/ws/isa"),
        )
        .expect("minimal [ide]");
        assert_eq!(
            minimal.ide,
            Some(IdeManifestSpec {
                grammar: None,
                extensions: Vec::new(),
                diag: Some("isa_diag".to_owned()),
                symbols: None,
                refs: None,
                hover: None,
            })
        );

        let absent = KayoManifest::parse(
            "[package]\nname = \"plain\"\nentry = \"main.kayo\"\n",
            PathBuf::from("/ws/plain"),
        )
        .expect("manifest without [ide]");
        assert_eq!(absent.ide, None);

        assert!(
            KayoManifest::parse(
                "[package]\nname = \"bad\"\nentry = \"main.kayo\"\n\n\
                 [ide]\nunknown_key = \"x\"\n",
                PathBuf::from("/ws/bad"),
            )
            .is_err(),
            "unknown [ide] fields must be rejected"
        );
    }
}
