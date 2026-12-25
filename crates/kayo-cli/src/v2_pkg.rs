//! Shared v2 package model for `kayo refine`, `kayo sign-off`, and `kayo resolve`.
//!
//! Elaborates a `.kayo` file, `kayo.toml`, or package directory, selects the slice roots of the
//! root package, computes the per-dependency [`ImportPin`]s, and maps every declaration back to
//! its exact source text so contract diffs stay mechanical.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use kayo_cas_core::ContentDigest;
use kayo_cas_core::v2::{EdgeSet, ImportPin};
use kayo_dsl::lang::ast::{Program, TopItem};
use kayo_dsl::lang::core_hash::{CoreDigestTable, QualKey};
use kayo_dsl::lang::core_ir::{CoreProgram, DeclKey, DeclNamespace};
use kayo_dsl::lang::load_and_elaborate_with_overrides;
use kayo_dsl::lang::manifest::{KayoManifest, KayoWorkspace};
use serde::Serialize;

use crate::CliError;

/// One elaborated v2 package together with its digest table and source map.
pub struct LoadedPackage {
    /// Root package name (`[package] name`, or the entry file stem).
    pub name: String,
    /// Merged surface program.
    pub program: Program,
    /// Sealed Core-IR program.
    pub core: CoreProgram,
    /// Per-declaration digest table.
    pub table: CoreDigestTable,
    /// Loader module identifier to source file.
    pub module_files: BTreeMap<String, PathBuf>,
    /// Package name to its entry directory, in name order.
    pub package_dirs: BTreeMap<String, PathBuf>,
}

/// Stable namespace tag used in stage pins and contract diffs (matches `ImportPin` paths).
#[must_use]
#[deny(clippy::wildcard_enum_match_arm)]
pub const fn ns_tag(ns: DeclNamespace) -> &'static str {
    match ns {
        DeclNamespace::Constant => "const",
        DeclNamespace::Value => "fn",
        DeclNamespace::Query => "query",
        DeclNamespace::Type => "type",
        DeclNamespace::Machine => "machine",
        DeclNamespace::Grammar => "grammar",
        DeclNamespace::Mapping => "mapping",
        DeclNamespace::Law => "law",
        DeclNamespace::Effect => "effect",
        DeclNamespace::Tapes => "tapes",
        DeclNamespace::Tokens => "tokens",
        DeclNamespace::Abi => "abi",
        DeclNamespace::Refinement => "refinement",
        DeclNamespace::LawGroup => "law_group",
        DeclNamespace::Relation => "relation",
    }
}

/// `<tag>:<name>` stage-pin key of `key`.
#[must_use]
pub fn stage_key(key: &DeclKey) -> String {
    format!("{}:{}", ns_tag(key.0), key.1)
}

fn resolve_entry(input: &Path) -> Result<(PathBuf, Option<KayoManifest>), CliError> {
    if (input.is_dir() && input.join("kayo.toml").is_file())
        || input.file_name().is_some_and(|n| n == "kayo.toml")
    {
        let manifest = KayoManifest::load(input)?;
        Ok((manifest.entry_path(), Some(manifest)))
    } else if input.is_dir() {
        Ok((input.join("main.kayo"), None))
    } else {
        Ok((input.to_path_buf(), None))
    }
}

fn file_stem(path: &Path) -> String {
    path.file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("main")
        .to_owned()
}

/// Elaborates the package at `input`.
///
/// # Errors
/// Returns [`CliError`] on manifest, workspace, parse, or elaboration failure.
pub fn load_package(input: &Path) -> Result<Box<LoadedPackage>, CliError> {
    let (entry, manifest) = resolve_entry(input)?;
    let (program, core) = load_and_elaborate_with_overrides(&entry, &BTreeMap::new())?;
    let table = core.digest_table();
    let root_id = file_stem(&entry);
    let root_dir = entry.parent().map(Path::to_path_buf).unwrap_or_default();
    let mut package_dirs = BTreeMap::new();
    let name = if let Some(manifest) = manifest {
        let name = manifest.name.clone();
        let ws = KayoWorkspace::load(manifest)
            .map_err(|e| CliError::InvalidArgument(format!("kayo workspace: {e:?}")))?;
        for (pkg, resolved) in &ws.packages {
            let dir = resolved
                .manifest
                .entry_path()
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_default();
            package_dirs.insert(pkg.clone(), dir);
        }
        name
    } else {
        package_dirs.insert(root_id.clone(), root_dir.clone());
        root_id.clone()
    };
    let mut module_files = BTreeMap::new();
    for module in &program.modules {
        let (pkg, m) = QualKey::split_module_id(&module.id);
        let path = if pkg == QualKey::ROOT_PKG {
            if module.id == root_id {
                entry.clone()
            } else {
                root_dir.join(format!("{m}.kayo"))
            }
        } else if let Some(dir) = package_dirs.get(pkg) {
            dir.join(format!("{m}.kayo"))
        } else {
            continue;
        };
        module_files.insert(module.id.clone(), path);
    }
    Ok(Box::new(LoadedPackage {
        name,
        program,
        core,
        table,
        module_files,
        package_dirs,
    }))
}

impl LoadedPackage {
    /// Display package of `qual` (`""` is the root package).
    #[must_use]
    pub fn pkg_label<'a>(&'a self, qual: &'a QualKey) -> &'a str {
        if qual.pkg == QualKey::ROOT_PKG {
            &self.name
        } else {
            &qual.pkg
        }
    }

    /// `pkg::module::name` display path of `key`.
    #[must_use]
    pub fn display_path(&self, key: &DeclKey) -> String {
        self.table.qual_key(key).map_or_else(
            || format!("{}::?::{}", self.name, key.1),
            |q| format!("{}::{}::{}", self.pkg_label(q), q.module, q.name),
        )
    }

    /// Whether `key` is owned by the root package.
    #[must_use]
    pub fn is_root(&self, key: &DeclKey) -> bool {
        self.table
            .qual_key(key)
            .is_some_and(|q| q.pkg == QualKey::ROOT_PKG)
    }

    /// Slice roots: the named refinement or law, or every root-package declaration except `effect`
    /// interfaces (a hook only enters the ledger when something executes it).
    ///
    /// # Errors
    /// Returns [`CliError::InvalidArgument`] for an unknown refinement or law, or when both are
    /// specified.
    pub fn roots_for(
        &self,
        refinement: Option<&str>,
        law: Option<&str>,
    ) -> Result<Vec<DeclKey>, CliError> {
        if refinement.is_some() && law.is_some() {
            return Err(CliError::InvalidArgument(
                "cannot pass both --refinement and --law".to_owned(),
            ));
        }
        if let Some(name) = refinement {
            let key = (DeclNamespace::Refinement, name.to_owned());
            if !self.table.defs.contains_key(&key) {
                return Err(CliError::InvalidArgument(format!(
                    "unknown refinement `{name}` in package `{}`",
                    self.name
                )));
            }
            return Ok(vec![key]);
        }
        if let Some(name) = law {
            if let Some((group, member)) = name.split_once("::") {
                let has_member = self
                    .core
                    .law_groups
                    .iter()
                    .find(|g| g.name == group)
                    .is_some_and(|g| g.laws.iter().any(|l| l.name == member));
                if has_member {
                    return Err(CliError::InvalidArgument(format!(
                        "law `{group}::{member}` belongs to `law_group {group}`; slice roots are whole declarations, so pass `--law {group}`"
                    )));
                }
                return Err(CliError::InvalidArgument(format!(
                    "unknown law `{name}` in package `{}`",
                    self.name
                )));
            }
            let key = (DeclNamespace::Law, name.to_owned());
            let gkey = (DeclNamespace::LawGroup, name.to_owned());
            let has_law = self.table.defs.contains_key(&key) && self.is_root(&key);
            let has_group = self.table.defs.contains_key(&gkey) && self.is_root(&gkey);
            if has_law && has_group {
                return Err(CliError::InvalidArgument(format!(
                    "`{name}` is ambiguous between standalone `law {name}` and `law_group {name}` in package `{}`",
                    self.name
                )));
            }
            if has_law {
                return Ok(vec![key]);
            }
            if has_group {
                return Ok(vec![gkey]);
            }
            for dep_key in [&key, &gkey] {
                if let Some(q) = self.table.qual_key(dep_key)
                    && self.table.defs.contains_key(dep_key)
                    && !self.is_root(dep_key)
                {
                    return Err(CliError::InvalidArgument(format!(
                        "`{name}` belongs to dependency package `{}`; pass `--law` on that package or select a root law of `{}`",
                        self.pkg_label(q),
                        self.name
                    )));
                }
            }
            return Err(CliError::InvalidArgument(format!(
                "unknown law `{name}` in package `{}`",
                self.name
            )));
        }
        Ok(self
            .table
            .defs
            .keys()
            .filter(|k| k.0 != DeclNamespace::Effect && self.is_root(k))
            .cloned()
            .collect())
    }

    /// Slice roots: the named refinement, or every root-package declaration except `effect`
    /// interfaces (a hook only enters the ledger when something executes it).
    ///
    /// # Errors
    /// Returns [`CliError::InvalidArgument`] for an unknown refinement.
    pub fn roots(&self, refinement: Option<&str>) -> Result<Vec<DeclKey>, CliError> {
        self.roots_for(refinement, None)
    }

    /// Dependency packages that own at least one declaration, in name order.
    #[must_use]
    pub fn dependency_packages(&self) -> BTreeSet<String> {
        self.table
            .qual_keys
            .values()
            .filter(|q| q.pkg != QualKey::ROOT_PKG)
            .map(|q| q.pkg.clone())
            .collect()
    }

    /// Import pins of every dependency package used by `roots`, sorted by package and path.
    #[must_use]
    pub fn import_pins(&self, roots: &[DeclKey]) -> Vec<ImportPin> {
        let mut pins: Vec<ImportPin> = self
            .dependency_packages()
            .iter()
            .flat_map(|pkg| self.table.import_pins_for(roots, pkg))
            .collect();
        pins.sort_by(|a, b| (&a.pkg_id, &a.decl_path).cmp(&(&b.pkg_id, &b.decl_path)));
        pins
    }

    /// Declaration key of an import pin.
    #[must_use]
    pub fn pin_key(&self, pin: &ImportPin) -> Option<DeclKey> {
        self.table
            .qual_keys
            .iter()
            .find(|(_, q)| q.pkg == pin.pkg_id && q.decl_path() == pin.decl_path)
            .map(|(k, _)| k.clone())
    }

    /// Stage pins (`world1` plus the transitive digest of every root-package declaration).
    #[must_use]
    pub fn stage_pins(&self) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        out.insert("world1".to_owned(), b3(&self.table.world1_digest));
        for (key, digest) in &self.table.defs {
            if self.is_root(key) {
                out.insert(stage_key(key), b3(&digest.transitive));
            }
        }
        out
    }

    /// Current pin of a stage key (`world1`, or `<tag>:<name>` of any declaration).
    #[must_use]
    pub fn stage_pin(&self, stage: &str) -> Option<String> {
        if stage == "world1" {
            return Some(b3(&self.table.world1_digest));
        }
        self.table
            .defs
            .iter()
            .find(|(key, _)| stage_key(key) == stage)
            .map(|(_, d)| b3(&d.transitive))
    }

    /// Exact source text of every surface declaration, keyed by declaration.
    #[must_use]
    pub fn sources(&self) -> BTreeMap<DeclKey, String> {
        let mut texts: BTreeMap<&str, Option<String>> = BTreeMap::new();
        let mut out = BTreeMap::new();
        for module in &self.program.modules {
            let Some(path) = self.module_files.get(&module.id) else {
                continue;
            };
            let text = texts
                .entry(module.id.as_str())
                .or_insert_with(|| fs::read_to_string(path).ok());
            let Some(text) = text.as_deref() else {
                continue;
            };
            for item in self.program.items.get(module.items.clone()).unwrap_or_default() {
                if let Some((key, start, end)) = item_span(item)
                    && let Some(src) = slice_item(text, start, end)
                {
                    out.insert(key, src);
                }
            }
        }
        out
    }
}

fn item_span(item: &TopItem) -> Option<(DeclKey, usize, usize)> {
    let (ns, name, span) = match item {
        TopItem::Const { name, span, .. } => (DeclNamespace::Constant, name, span),
        TopItem::Struct(d) => (DeclNamespace::Type, &d.name, &d.span),
        TopItem::Enum(d) => (DeclNamespace::Type, &d.name, &d.span),
        TopItem::Fn(d) => (DeclNamespace::Value, &d.name, &d.span),
        TopItem::Effect(d) => (DeclNamespace::Effect, &d.name, &d.span),
        TopItem::Abi(d) => (DeclNamespace::Abi, &d.name, &d.span),
        TopItem::Law(d) => (DeclNamespace::Law, &d.name, &d.span),
        TopItem::LawGroup(d) => (DeclNamespace::LawGroup, &d.name, &d.span),
        TopItem::Relation(d) => (DeclNamespace::Relation, &d.name, &d.span),
        TopItem::Refinement(d) => (DeclNamespace::Refinement, &d.name, &d.span),
        TopItem::Machine(d) => (DeclNamespace::Machine, &d.name, &d.span),
        _ => return None,
    };
    Some(((ns, name.clone()), span.start, span.end))
}

const MODIFIERS: [&str; 4] = ["pub", "transparent", "partial", "#[proof_only]"];

/// Source text of `[start, end)` extended back over leading modifiers on the same line.
fn slice_item(text: &str, start: usize, end: usize) -> Option<String> {
    let body = text.get(start..end)?;
    let line_start = text.get(..start)?.rfind('\n').map_or(0, |i| i + 1);
    let prefix = text.get(line_start..start)?;
    let modifiers_only = prefix
        .split_whitespace()
        .all(|tok| MODIFIERS.contains(&tok));
    let mut out = String::new();
    if modifiers_only {
        let joined: Vec<&str> = prefix.split_whitespace().collect();
        if !joined.is_empty() {
            out.push_str(&joined.join(" "));
            out.push(' ');
        }
    }
    out.push_str(body.trim_end());
    Some(out)
}

/// `blake3:<hex>` rendering of a BLAKE3 content digest (the CAS textual form).
#[must_use]
pub fn b3(digest: &ContentDigest) -> String {
    format!("blake3:{digest}")
}

/// Edge-name list of an [`EdgeSet`].
#[must_use]
pub fn edge_names(edges: EdgeSet) -> Vec<String> {
    edges.names().map(str::to_owned).collect()
}

/// Serializable import pin.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct PinView {
    /// Dependency package.
    pub pkg_id: String,
    /// Package-relative declaration path.
    pub decl_path: String,
    /// Interface digest.
    pub def_interface: String,
    /// Semantic digest (present when a non-interface edge reaches the declaration).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub def_semantic: Option<String>,
    /// Typed edge names.
    pub edges: Vec<String>,
    /// `kayo/v2/ImportPin/1` digest.
    pub digest: String,
}

impl From<&ImportPin> for PinView {
    fn from(pin: &ImportPin) -> Self {
        Self {
            pkg_id: pin.pkg_id.clone(),
            decl_path: pin.decl_path.clone(),
            def_interface: b3(&pin.def_interface),
            def_semantic: pin.def_semantic.as_ref().map(b3),
            edges: edge_names(pin.edges),
            digest: b3(&pin.digest()),
        }
    }
}

/// Whether `c` reorders or hides text: bidirectional controls, invisible formatting
/// characters, and control characters other than tab and newline.
#[must_use]
pub fn is_deceptive_char(c: char) -> bool {
    matches!(
        c,
        '\u{200B}'..='\u{200F}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2060}'..='\u{2069}'
            | '\u{061C}'
            | '\u{FEFF}'
    ) || (c.is_control() && c != '\n' && c != '\t')
}

/// HTML-escapes `s`, rendering every [`is_deceptive_char`] visibly as `[U+XXXX]`.
#[must_use]
pub fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c if is_deceptive_char(c) => {
                use std::fmt::Write as _;
                let _ = write!(out, "[U+{:04X}]", u32::from(c));
            }
            _ => out.push(c),
        }
    }
    out
}

/// `blake3:<hex>` digest of raw bytes.
#[must_use]
pub fn b3_bytes(bytes: &[u8]) -> String {
    format!("blake3:{}", blake3::hash(bytes).to_hex())
}
