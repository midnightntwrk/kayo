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
    #[expect(dead_code, reason = "validated as known kayo.toml package field")]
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

/// Declarative grammar-to-file-extension mapping (`[[grammar]]` in `kayo.toml`, `FMT-28a`)
/// enabling zero-flag polyglot `kayo fmt` routing.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GrammarManifestDecl {
    /// Name of a `grammar <Name>` declared in this package.
    pub name: String,
    /// File extensions (normalized lowercase without leading `.`, e.g. `["core"]`).
    pub extensions: Vec<String>,
}

/// Parsed `kayo.toml` package manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KayoManifest {
    /// Package name (`[package] name`).
    pub name: String,
    /// Package version (`[package] version`).
    pub version: String,
    /// Entry `.kayo` file path relative to the manifest directory.
    pub entry: PathBuf,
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
        Ok(Self {
            name: raw.package.name,
            version: raw.package.version,
            entry: raw.package.entry,
            root_dir,
            hooks,
            ordered_rules: raw.check.ordered_rules,
            ordered_pairs: raw.check.ordered_pairs,
            grammars,
        })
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
}
