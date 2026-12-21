#![forbid(unsafe_code)]
//! Directory-cached `driver = "source"` corpus exclusion checker for `kayo fmt`.
//!
//! Isolates all `std::fs` / `hillclimb.toml` lookups from pure CST formatting modules.

#[cfg(not(target_arch = "wasm32"))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(target_arch = "wasm32"))]
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::FileStat;

/// Callback type for resolving source-driver corpus files from a `hillclimb.toml` / `FLOW.toml`.
pub type CorpusFilesResolver = fn(&Path) -> Option<Vec<PathBuf>>;

/// Return payload `(excluded_files, excluded_dirs)` for lazy external manifest cache lookups.
#[cfg(not(target_arch = "wasm32"))]
pub type CachedExclusionLists = (Vec<PathBuf>, Vec<PathBuf>);

/// Callback type for lazy stat-validated manifest exclusion lookups.
#[cfg(not(target_arch = "wasm32"))]
pub type ManifestExclusionLookup<'a> = &'a dyn Fn(&Path) -> Option<CachedExclusionLists>;

/// Freshly parsed manifest exclusion snapshot `(manifest_path, fstat, files, dirs)`.
#[cfg(not(target_arch = "wasm32"))]
pub type LoadedManifestExclusion = (PathBuf, FileStat, Vec<PathBuf>, Vec<PathBuf>);

static CORPUS_FILES_RESOLVER: OnceLock<CorpusFilesResolver> = OnceLock::new();

/// Registers an external manifest corpus-file resolver (injected by `kayo-lang-flow` / `kayo-cli`).
pub fn register_corpus_files_resolver(resolver: CorpusFilesResolver) {
    let _ = CORPUS_FILES_RESOLVER.set(resolver);
}

/// Cached manifest exclusion checker eliminating repeated `hillclimb.toml` reads and per-file
/// `canonicalize` / ancestor `stat` syscalls when formatting directories in `kayo fmt`.
#[derive(Debug, Default)]
pub struct SourceCorpusExclusionCache {
    /// Ancestor manifest path -> cached excluded canonical files & dirs.
    #[cfg(not(target_arch = "wasm32"))]
    manifests: BTreeMap<PathBuf, Option<ManifestExclusions>>,
    /// Raw parent directory -> `(canonical_dir, ancestor_manifests)` so repeated non-symlink files
    /// in the same directory do zero `canonicalize` or `hillclimb.toml` `stat` syscalls.
    #[cfg(not(target_arch = "wasm32"))]
    dir_lookup: BTreeMap<PathBuf, (PathBuf, Vec<PathBuf>)>,
    /// Manifests freshly opened and parsed during this session, paired with their post-open
    /// `fstat` [`FileStat`] (for zero-TOCTOU lazy persistence in CLI clean-index stores).
    #[cfg(not(target_arch = "wasm32"))]
    newly_loaded: Vec<(PathBuf, FileStat, Vec<PathBuf>, Vec<PathBuf>)>,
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
            #[cfg(not(target_arch = "wasm32"))]
            newly_loaded: Vec::new(),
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
            Some(canon) => self.is_excluded_resolved(&canon, Some(canon.clone()), &|_| None),
            None => self.is_excluded_resolved(path, None, &|_| None),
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
        self.is_excluded_resolved(canonical_path, Some(canonical_path.to_path_buf()), &|_| None)
    }

    /// Canonical fast path backed by a lazy external cache lookup (invoked only for ancestor
    /// manifests actually encountered on this run, avoiding `stat()` syscalls on unrelated repos).
    #[cfg(not(target_arch = "wasm32"))]
    pub fn is_excluded_canonical_with_cache(
        &mut self,
        canonical_path: &Path,
        lookup_cached: ManifestExclusionLookup<'_>,
    ) -> bool {
        self.is_excluded_resolved(
            canonical_path,
            Some(canonical_path.to_path_buf()),
            lookup_cached,
        )
    }

    /// Drains all manifests freshly opened and parsed during this session, each paired with the
    /// post-open `fstat` [`FileStat`] captured before reading its bytes.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn take_newly_loaded(&mut self) -> Vec<LoadedManifestExclusion> {
        std::mem::take(&mut self.newly_loaded)
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn is_excluded_resolved(
        &mut self,
        effective_path: &Path,
        resolved_canonical: Option<PathBuf>,
        lookup_cached: ManifestExclusionLookup<'_>,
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
                for name in ["hillclimb.toml", "HILLCLIMB.toml", "FLOW.toml"] {
                    let cand = dir.join(name);
                    if cand.is_file() {
                        found.push(cand);
                        // Stop at the first matching manifest name per directory (matches
                        // `resolve_hillclimb_manifest` and avoids double-loading on case-insensitive FS).
                        break;
                    }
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
            if !self.manifests.contains_key(&manifest_path) {
                let loaded = if let Some((c_files, c_dirs)) = lookup_cached(&manifest_path) {
                    if c_files.is_empty() && c_dirs.is_empty() {
                        None
                    } else {
                        Some(ManifestExclusions {
                            files: c_files.into_iter().collect(),
                            dirs: c_dirs,
                        })
                    }
                } else {
                    let mdir = manifest_path
                        .parent()
                        .unwrap_or_else(|| Path::new("."))
                        .to_path_buf();
                    let (fstat, ex) = load_manifest_exclusions_with_stat(&manifest_path, &mdir);
                    if let Some(st) = fstat {
                        let (files_vec, dirs_vec) = match &ex {
                            Some(e) => (e.files.iter().cloned().collect(), e.dirs.clone()),
                            None => (Vec::new(), Vec::new()),
                        };
                        self.newly_loaded
                            .push((manifest_path.clone(), st, files_vec, dirs_vec));
                    }
                    ex
                };
                self.manifests.insert(manifest_path.clone(), loaded);
            }
            if self
                .manifests
                .get(&manifest_path)
                .and_then(Option::as_ref)
                .is_some_and(|ex| {
                    ex.files.contains(&abs_path) || ex.dirs.iter().any(|d| abs_path.starts_with(d))
                })
            {
                return true;
            }
        }
        false
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(serde::Deserialize, Default)]
struct MinimalExclusionManifest {
    #[serde(default)]
    spec: MinimalExclusionSpec,
    #[serde(default)]
    program: Vec<MinimalExclusionProgram>,
    #[serde(default)]
    hillclimb: MinimalExclusionCases,
    #[serde(default)]
    audit: MinimalExclusionCases,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(serde::Deserialize, Default)]
struct MinimalExclusionSpec {
    #[serde(default)]
    driver: Option<String>,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(serde::Deserialize, Default)]
struct MinimalExclusionProgram {
    #[serde(default)]
    file: Option<String>,
    #[serde(default)]
    files: Vec<String>,
    #[serde(default)]
    dir: Option<String>,
    #[serde(default)]
    project: Option<String>,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(serde::Deserialize, Default)]
struct MinimalExclusionCases {
    #[serde(default)]
    compiler_cases: Vec<MinimalCompilerCase>,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(serde::Deserialize)]
#[serde(untagged)]
enum MinimalCompilerCase {
    Path(String),
    Table { file: String },
}

#[cfg(not(target_arch = "wasm32"))]
fn resolve_manifest_member(manifest_dir: &Path, rel: &str) -> PathBuf {
    let joined = manifest_dir.join(rel);
    // Canonicalize on cold manifest load so symlinked relative corpus files or parent dirs always
    // match `file.canonical` (persisted in the CLI clean index, so warm runs do zero syscalls).
    std::fs::canonicalize(&joined).unwrap_or(joined)
}

#[cfg(not(target_arch = "wasm32"))]
fn load_manifest_exclusions_with_stat(
    manifest_path: &Path,
    manifest_dir: &Path,
) -> (Option<FileStat>, Option<ManifestExclusions>) {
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
        let ex = if files.is_empty() {
            None
        } else {
            Some(ManifestExclusions { files, dirs })
        };
        return (FileStat::from_path(manifest_path), ex);
    }
    // Single open + post-open `fstat` BEFORE reading bytes (zero read-then-late-stat TOCTOU).
    let Ok(mut f) = std::fs::File::open(manifest_path) else {
        return (None, None);
    };
    let fstat = f.metadata().ok().and_then(|m| FileStat::from_metadata(&m));
    let mut raw = String::new();
    if f.read_to_string(&mut raw).is_err() {
        return (fstat, None);
    }
    if let Ok(parsed) = toml::from_str::<MinimalExclusionManifest>(&raw) {
        if parsed.spec.driver.as_deref() == Some("source") {
            for prog in &parsed.program {
                if let Some(rel) = &prog.file {
                    files.insert(resolve_manifest_member(manifest_dir, rel));
                }
                for rel in &prog.files {
                    files.insert(resolve_manifest_member(manifest_dir, rel));
                }
                if let Some(rel_dir) = &prog.dir {
                    dirs.push(resolve_manifest_member(manifest_dir, rel_dir));
                }
                if let Some(rel_proj) = &prog.project {
                    let candidate = resolve_manifest_member(manifest_dir, rel_proj);
                    let proj_dir = if candidate.is_file()
                        || candidate.extension().is_some_and(|e| e == "toml")
                    {
                        candidate
                            .parent()
                            .map_or_else(|| candidate.clone(), Path::to_path_buf)
                    } else {
                        candidate
                    };
                    if proj_dir == manifest_dir {
                        // Avoid excluding `spec/` when `project = "kayo.toml"` sits in `manifest_dir`.
                        if let Ok(rd) = std::fs::read_dir(&proj_dir) {
                            for item in rd.flatten() {
                                let p = item.path();
                                if p.extension().is_some_and(|e| e == "kayo") {
                                    files.insert(std::fs::canonicalize(&p).unwrap_or(p));
                                }
                            }
                        }
                    } else {
                        dirs.push(proj_dir);
                    }
                }
            }
        }
        for cc in parsed
            .hillclimb
            .compiler_cases
            .iter()
            .chain(parsed.audit.compiler_cases.iter())
        {
            let rel = match cc {
                MinimalCompilerCase::Path(p) => p.as_str(),
                MinimalCompilerCase::Table { file } => file.as_str(),
            };
            files.insert(resolve_manifest_member(manifest_dir, rel));
        }
    }
    let ex = if files.is_empty() && dirs.is_empty() {
        None
    } else {
        Some(ManifestExclusions { files, dirs })
    };
    (fstat, ex)
}

/// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
/// `hillclimb.toml` manifest, where raw source bytes are semantic test data and must be excluded
/// from `kayo fmt` writes by default.
#[must_use]
pub fn is_source_corpus_excluded(path: &Path) -> bool {
    let mut cache = SourceCorpusExclusionCache::new();
    cache.is_excluded(path)
}
