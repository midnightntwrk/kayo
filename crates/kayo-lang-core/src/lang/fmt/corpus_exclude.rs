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

/// Callback type for resolving source-driver corpus files from a `hillclimb.toml` / `FLOW.toml`.
pub type CorpusFilesResolver = fn(&Path) -> Option<Vec<PathBuf>>;

static CORPUS_FILES_RESOLVER: OnceLock<CorpusFilesResolver> = OnceLock::new();

/// Registers an external manifest corpus-file resolver (injected by `kayo-lang-flow` / `kayo-cli`).
pub fn register_corpus_files_resolver(resolver: CorpusFilesResolver) {
    let _ = CORPUS_FILES_RESOLVER.set(resolver);
}

/// Per-run manifest exclusion checker eliminating repeated `hillclimb.toml` reads and per-file
/// `canonicalize` / ancestor `stat` syscalls when formatting directories in `kayo fmt`.
///
/// Manifests are always read fresh once per run; exclusion snapshots are never persisted, so a
/// manifest edit (or a member file resolved through a changed symlink) can never be masked by a
/// stale cache.
#[derive(Debug, Default)]
pub struct SourceCorpusExclusionCache {
    /// Ancestor manifest path -> cached excluded canonical files & dirs.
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
                let mdir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
                let loaded = load_manifest_exclusions(&manifest_path, mdir);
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
    case: Vec<MinimalExclusionProgram>,
    #[serde(default)]
    corpus: Vec<MinimalExclusionCorpus>,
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
struct MinimalExclusionCorpus {
    #[serde(default)]
    glob: Option<String>,
    #[serde(default)]
    globs: Vec<String>,
}

/// The directories of `pattern` before its first wildcard segment.
#[cfg(not(target_arch = "wasm32"))]
fn literal_glob_dir(pattern: &str) -> String {
    let mut dirs: Vec<&str> = pattern.trim_start_matches("./").split('/').collect();
    dirs.pop();
    dirs.into_iter()
        .take_while(|dir| !dir.contains(['*', '?', '[', ']', '{', '}', '\\']))
        .collect::<Vec<_>>()
        .join("/")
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
    // Canonicalize so symlinked relative corpus files or parent dirs match `file.canonical`.
    std::fs::canonicalize(&joined).unwrap_or(joined)
}

#[cfg(not(target_arch = "wasm32"))]
fn load_manifest_exclusions(manifest_path: &Path, manifest_dir: &Path) -> Option<ManifestExclusions> {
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
        return (!files.is_empty()).then_some(ManifestExclusions { files, dirs });
    }
    let mut raw = String::new();
    if std::fs::File::open(manifest_path)
        .and_then(|mut f| f.read_to_string(&mut raw))
        .is_err()
    {
        return None;
    }
    if let Ok(parsed) = toml::from_str::<MinimalExclusionManifest>(&raw) {
        if parsed.spec.driver.as_deref() == Some("source") {
            // Globs are not expanded here, so the whole literal directory of a corpus is excluded.
            for pattern in parsed.corpus.iter().flat_map(|c| c.glob.iter().chain(&c.globs)) {
                let dir = literal_glob_dir(pattern);
                if !dir.is_empty() {
                    dirs.push(resolve_manifest_member(manifest_dir, &dir));
                }
            }
            for prog in parsed.program.iter().chain(&parsed.case) {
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
    (!files.is_empty() || !dirs.is_empty()).then_some(ManifestExclusions { files, dirs })
}

/// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
/// `hillclimb.toml` manifest, where raw source bytes are semantic test data and must be excluded
/// from `kayo fmt` writes by default.
#[must_use]
pub fn is_source_corpus_excluded(path: &Path) -> bool {
    let mut cache = SourceCorpusExclusionCache::new();
    cache.is_excluded(path)
}
