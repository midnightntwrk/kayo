#![forbid(unsafe_code)]
//! Directory-cached `driver = "source"` corpus exclusion checker for `kayo fmt`.
//!
//! Isolates all `std::fs` / `hillclimb.toml` lookups from pure CST formatting modules.

#[cfg(not(target_arch = "wasm32"))]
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
    #[cfg(not(target_arch = "wasm32"))]
    manifests: BTreeMap<PathBuf, Option<ManifestExclusions>>,
    /// Raw parent directory -> `(canonical_dir, ancestor_manifests)` so repeated non-symlink files
    /// in the same directory do zero `canonicalize` or `hillclimb.toml` `stat` syscalls.
    #[cfg(not(target_arch = "wasm32"))]
    dir_lookup: BTreeMap<PathBuf, (PathBuf, Vec<PathBuf>)>,
}

#[cfg(not(target_arch = "wasm32"))]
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
            #[cfg(not(target_arch = "wasm32"))]
            manifests: BTreeMap::new(),
            #[cfg(not(target_arch = "wasm32"))]
            dir_lookup: BTreeMap::new(),
        }
    }

    /// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
    /// `hillclimb.toml` (or legacy `FLOW.toml`) manifest, reusing both directory canonicalization
    /// and parsed manifests.
    #[cfg(target_arch = "wasm32")]
    pub fn is_excluded(&mut self, _path: &Path) -> bool {
        false
    }

    /// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
    /// `hillclimb.toml` (or legacy `FLOW.toml`) manifest, reusing both directory canonicalization
    /// and parsed manifests.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn is_excluded(&mut self, path: &Path) -> bool {
        // Resolve symlinks to their target path so a symlink outside a source corpus cannot
        // bypass exclusion and overwrite a corpus file; regular files avoid per-file canonicalize.
        let is_symlink = std::fs::symlink_metadata(path)
            .is_ok_and(|meta| meta.file_type().is_symlink());
        let resolved_symlink = if is_symlink {
            std::fs::canonicalize(path).ok()
        } else {
            None
        };
        match resolved_symlink {
            Some(canon) => self.is_excluded_resolved(&canon, Some(canon.clone())),
            None => self.is_excluded_resolved(path, None),
        }
    }

    /// Fast path for callers that already hold the canonical target path (eliminating redundant
    /// per-file `symlink_metadata` / `canonicalize` syscalls during directory walks).
    #[cfg(target_arch = "wasm32")]
    pub fn is_excluded_canonical(&mut self, _canonical_path: &Path) -> bool {
        false
    }

    /// Fast path for callers that already hold the canonical target path (eliminating redundant
    /// per-file `symlink_metadata` / `canonicalize` syscalls during directory walks).
    #[cfg(not(target_arch = "wasm32"))]
    pub fn is_excluded_canonical(&mut self, canonical_path: &Path) -> bool {
        self.is_excluded_resolved(canonical_path, Some(canonical_path.to_path_buf()))
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn is_excluded_resolved(
        &mut self,
        effective_path: &Path,
        resolved_canonical: Option<PathBuf>,
    ) -> bool {
        let Some(raw_parent) = effective_path.parent() else {
            return false;
        };
        let Some(file_name) = effective_path.file_name().map(std::ffi::OsStr::to_os_string) else {
            return false;
        };
        let parent_key = if raw_parent.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            raw_parent.to_path_buf()
        };

        let (canon_parent, manifest_paths) = if let Some(hit) = self.dir_lookup.get(&parent_key) {
            (hit.0.clone(), hit.1.clone())
        } else {
            let canon = std::fs::canonicalize(&parent_key)
                .or_else(|_| std::path::absolute(&parent_key))
                .unwrap_or_else(|_| parent_key.clone());
            let mut found = Vec::new();
            let mut cur = Some(canon.as_path());
            while let Some(dir) = cur {
                let hc = dir.join("hillclimb.toml");
                if hc.is_file() {
                    found.push(hc);
                }
                let flow = dir.join("FLOW.toml");
                if flow.is_file() {
                    found.push(flow);
                }
                cur = dir.parent();
            }
            self.dir_lookup
                .insert(parent_key, (canon.clone(), found.clone()));
            (canon, found)
        };

        if manifest_paths.is_empty() {
            return false;
        }
        let abs_path = resolved_canonical.unwrap_or_else(|| canon_parent.join(file_name));
        for manifest_path in manifest_paths {
            let mdir = manifest_path
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf();
            let entry = self
                .manifests
                .entry(manifest_path.clone())
                .or_insert_with(|| load_manifest_exclusions(&manifest_path, &mdir));
            if entry.as_ref().is_some_and(|ex| {
                ex.files.contains(&abs_path) || ex.dirs.iter().any(|d| abs_path.starts_with(d))
            }) {
                return true;
            }
        }
        false
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn load_manifest_exclusions(
    manifest_path: &Path,
    manifest_dir: &Path,
) -> Option<ManifestExclusions> {
    let mut files = BTreeSet::new();
    let mut dirs = Vec::new();
    if let Some(resolver) = CORPUS_FILES_RESOLVER.get()
        && let Some(resolved_files) = resolver(manifest_path)
    {
        for f in resolved_files {
            if let Ok(c) = std::fs::canonicalize(&f) {
                files.insert(c);
            }
            files.insert(f);
        }
        return if files.is_empty() {
            None
        } else {
            Some(ManifestExclusions { files, dirs })
        };
    }
    if let Ok(raw) = std::fs::read_to_string(manifest_path)
        && let Ok(table) = raw.parse::<toml::Table>()
    {
        let is_source_driver = table
            .get("spec")
            .and_then(toml::Value::as_table)
            .and_then(|s| s.get("driver"))
            .and_then(toml::Value::as_str)
            == Some("source");
        if is_source_driver
            && let Some(programs) = table.get("program").and_then(toml::Value::as_array)
        {
            for prog in programs {
                let Some(ptbl) = prog.as_table() else {
                    continue;
                };
                if let Some(rel) = ptbl.get("file").and_then(toml::Value::as_str) {
                    let candidate = manifest_dir.join(rel);
                    if let Ok(norm) = std::fs::canonicalize(&candidate) {
                        files.insert(norm);
                    }
                    files.insert(candidate);
                }
                if let Some(arr) = ptbl.get("files").and_then(toml::Value::as_array) {
                    for item in arr {
                        if let Some(rel) = item.as_str() {
                            let candidate = manifest_dir.join(rel);
                            if let Ok(norm) = std::fs::canonicalize(&candidate) {
                                files.insert(norm);
                            }
                            files.insert(candidate);
                        }
                    }
                }
                if let Some(rel_dir) = ptbl.get("dir").and_then(toml::Value::as_str) {
                    let candidate = manifest_dir.join(rel_dir);
                    let norm = std::fs::canonicalize(&candidate).unwrap_or(candidate);
                    dirs.push(norm);
                }
                if let Some(rel_proj) = ptbl.get("project").and_then(toml::Value::as_str) {
                    let candidate = manifest_dir.join(rel_proj);
                    let proj_dir = if candidate.is_file()
                        || candidate.extension().is_some_and(|e| e == "toml")
                    {
                        candidate
                            .parent()
                            .map_or_else(|| candidate.clone(), Path::to_path_buf)
                    } else {
                        candidate
                    };
                    let norm = std::fs::canonicalize(&proj_dir).unwrap_or(proj_dir);
                    dirs.push(norm);
                }
            }
        }
        // Fallback when no external corpus resolver is registered: exclude negative
        // `[hillclimb] compiler_cases` (or legacy `[audit] compiler_cases`) fixtures.
        for section in ["hillclimb", "audit"] {
            if let Some(cases) = table
                .get(section)
                .and_then(toml::Value::as_table)
                .and_then(|t| t.get("compiler_cases"))
                .and_then(toml::Value::as_array)
            {
                for cc in cases {
                    if let Some(rel) = cc
                        .as_table()
                        .and_then(|t| t.get("file"))
                        .and_then(toml::Value::as_str)
                    {
                        let candidate = manifest_dir.join(rel);
                        if let Ok(norm) = std::fs::canonicalize(&candidate) {
                            files.insert(norm);
                        }
                        files.insert(candidate);
                    }
                }
            }
        }
    }
    if files.is_empty() && dirs.is_empty() {
        return None;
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
