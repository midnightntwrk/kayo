#![forbid(unsafe_code)]
//! Directory-cached `driver = "source"` corpus exclusion checker for `kayo fmt`.
//!
//! Isolates all `std::fs` / `hillclimb.toml` lookups from pure CST formatting modules.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Callback type for resolving source-driver corpus files from a `hillclimb.toml` / `FLOW.toml`.
pub type CorpusFilesResolver = fn(&Path) -> Option<Vec<PathBuf>>;

static CORPUS_FILES_RESOLVER: OnceLock<CorpusFilesResolver> = OnceLock::new();

/// Registers an external manifest corpus-file resolver (injected by `kayo-lang-flow` / `kayo-cli`).
pub fn register_corpus_files_resolver(resolver: CorpusFilesResolver) {
    let _ = CORPUS_FILES_RESOLVER.set(resolver);
}

/// Cached manifest exclusion checker eliminating repeated `hillclimb.toml` reads and per-file
/// `canonicalize` / ancestor `stat` syscalls when formatting directories in `kayo fmt`.
#[derive(Debug, Default)]
pub struct SourceCorpusExclusionCache {
    /// Ancestor directory containing `hillclimb.toml` -> cached excluded canonical files & dirs.
    manifests: BTreeMap<PathBuf, Option<ManifestExclusions>>,
    /// Raw parent directory -> `(canonical_dir, nearest_manifest_dir)` so repeated files in the
    /// same directory do zero `canonicalize` or `hillclimb.toml` `stat` syscalls.
    dir_lookup: BTreeMap<PathBuf, (PathBuf, Option<PathBuf>)>,
}

#[derive(Debug, Clone)]
struct ManifestExclusions {
    files: BTreeSet<PathBuf>,
    dirs: Vec<PathBuf>,
}

impl SourceCorpusExclusionCache {
    /// Creates an empty exclusion cache.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            manifests: BTreeMap::new(),
            dir_lookup: BTreeMap::new(),
        }
    }

    /// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
    /// `hillclimb.toml` manifest, reusing both directory canonicalization and parsed manifests.
    pub fn is_excluded(&mut self, path: &Path) -> bool {
        let Some(raw_parent) = path.parent() else {
            return false;
        };
        let Some(file_name) = path.file_name() else {
            return false;
        };
        let parent_key = if raw_parent.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            raw_parent.to_path_buf()
        };

        let (canon_parent, manifest_dir) = if let Some(hit) = self.dir_lookup.get(&parent_key) {
            (hit.0.clone(), hit.1.clone())
        } else {
            let canon = std::fs::canonicalize(&parent_key)
                .or_else(|_| std::path::absolute(&parent_key))
                .unwrap_or_else(|_| parent_key.clone());
            let mut found = None;
            let mut cur = Some(canon.as_path());
            while let Some(dir) = cur {
                let candidate = dir.join("hillclimb.toml");
                if candidate.is_file() {
                    found = Some(dir.to_path_buf());
                    break;
                }
                cur = dir.parent();
            }
            self.dir_lookup
                .insert(parent_key, (canon.clone(), found.clone()));
            (canon, found)
        };

        let Some(mdir) = manifest_dir else {
            return false;
        };
        let abs_path = canon_parent.join(file_name);
        let manifest_path = mdir.join("hillclimb.toml");
        let entry = self
            .manifests
            .entry(mdir.clone())
            .or_insert_with(|| load_manifest_exclusions(&manifest_path, &mdir));
        entry.as_ref().is_some_and(|ex| {
            ex.files.contains(&abs_path) || ex.dirs.iter().any(|d| abs_path.starts_with(d))
        })
    }
}

fn load_manifest_exclusions(
    manifest_path: &Path,
    manifest_dir: &Path,
) -> Option<ManifestExclusions> {
    if let Some(resolver) = CORPUS_FILES_RESOLVER.get()
        && let Some(files) = resolver(manifest_path)
    {
        let mut set = BTreeSet::new();
        for f in files {
            if let Ok(c) = std::fs::canonicalize(&f) {
                set.insert(c);
            }
            set.insert(f);
        }
        return Some(ManifestExclusions {
            files: set,
            dirs: Vec::new(),
        });
    }
    let raw = std::fs::read_to_string(manifest_path).ok()?;
    let table = raw.parse::<toml::Table>().ok()?;
    let is_source_driver = table
        .get("spec")
        .and_then(toml::Value::as_table)
        .and_then(|s| s.get("driver"))
        .and_then(toml::Value::as_str)
        == Some("source");
    if !is_source_driver {
        return None;
    }
    let programs = table.get("program").and_then(toml::Value::as_array)?;
    let mut files = BTreeSet::new();
    let mut dirs = Vec::new();
    for prog in programs {
        let Some(ptbl) = prog.as_table() else {
            continue;
        };
        if let Some(rel) = ptbl.get("file").and_then(toml::Value::as_str) {
            let candidate = manifest_dir.join(rel);
            let norm = std::fs::canonicalize(&candidate).unwrap_or(candidate);
            if let Some(parent) = norm.parent()
                && parent != manifest_dir
            {
                dirs.push(parent.to_path_buf());
            }
            files.insert(norm);
        }
        if let Some(rel_dir) = ptbl.get("dir").and_then(toml::Value::as_str) {
            let candidate = manifest_dir.join(rel_dir);
            let norm = std::fs::canonicalize(&candidate).unwrap_or(candidate);
            dirs.push(norm);
        }
    }
    Some(ManifestExclusions { files, dirs })
}

/// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
/// `hillclimb.toml` manifest, where raw source bytes are semantic test data and must be excluded
/// from `kayo fmt` writes by default.
#[must_use]
pub fn is_source_corpus_excluded(path: &Path) -> bool {
    let mut cache = SourceCorpusExclusionCache::new();
    cache.is_excluded(path)
}
