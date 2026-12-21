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

    /// Pre-seeds a manifest's exclusion sets (e.g. from a persisted stat-validated CLI cache)
    /// so warm invocations never re-read or re-parse `hillclimb.toml`.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn seed_manifest(
        &mut self,
        manifest_path: PathBuf,
        files: BTreeSet<PathBuf>,
        dirs: Vec<PathBuf>,
    ) {
        let entry = if files.is_empty() && dirs.is_empty() {
            None
        } else {
            Some(ManifestExclusions { files, dirs })
        };
        self.manifests.insert(manifest_path, entry);
    }

    /// Exports all manifests loaded during this session so callers can persist them in an
    /// on-disk stat-validated cache.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn loaded_manifests(&self) -> Vec<(&Path, Vec<PathBuf>, Vec<PathBuf>)> {
        self.manifests
            .iter()
            .map(|(path, opt)| match opt {
                Some(ex) => (
                    path.as_path(),
                    ex.files.iter().cloned().collect(),
                    ex.dirs.clone(),
                ),
                None => (path.as_path(), Vec::new(), Vec::new()),
            })
            .collect()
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
                for name in ["hillclimb.toml", "HILLCLIMB.toml", "FLOW.toml"] {
                    let cand = dir.join(name);
                    if cand.is_file() {
                        found.push(cand);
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
    use std::path::Component;
    let rel_path = Path::new(rel);
    if rel_path.is_absolute()
        || rel_path
            .components()
            .any(|c| matches!(c, Component::ParentDir))
    {
        let joined = manifest_dir.join(rel_path);
        return std::fs::canonicalize(&joined).unwrap_or(joined);
    }
    let mut out = manifest_dir.to_path_buf();
    for c in rel_path.components() {
        if let Component::Normal(seg) = c {
            out.push(seg);
        }
    }
    out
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
        && let Ok(parsed) = toml::from_str::<MinimalExclusionManifest>(&raw)
    {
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
                    dirs.push(proj_dir);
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
