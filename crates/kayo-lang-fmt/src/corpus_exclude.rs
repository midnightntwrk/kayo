#![forbid(unsafe_code)]
//! Directory-cached `driver = "source"` corpus exclusion checker for `kayo fmt`.
//!
//! Isolates all `std::fs` / `hillclimb.toml` lookups from pure CST formatting modules.

#[cfg(not(target_arch = "wasm32"))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(target_arch = "wasm32"))]
use std::io::Read as _;
use std::path::{Path, PathBuf};

#[cfg(not(target_arch = "wasm32"))]
use kayo_lang_core::lang::corpus::CorpusSource;

/// Callback type for resolving source-driver corpus files from a `hillclimb.toml`.
pub type CorpusFilesResolver = fn(&Path) -> Option<Vec<PathBuf>>;

/// Per-run manifest exclusion checker eliminating repeated `hillclimb.toml` reads and per-file
/// `canonicalize` / ancestor `stat` syscalls when formatting directories in `kayo fmt`.
///
/// Manifests are always read fresh once per run; exclusion snapshots are never persisted, so a
/// manifest edit (or a member file resolved through a changed symlink) can never be masked by a
/// stale cache.
#[derive(Debug, Default)]
pub struct SourceCorpusExclusionCache {
    /// Optional external manifest corpus-file resolver injected directly by caller.
    #[cfg(not(target_arch = "wasm32"))]
    resolver: Option<CorpusFilesResolver>,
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
    /// Creates an empty exclusion cache using the built-in minimal manifest parser.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            #[cfg(not(target_arch = "wasm32"))]
            resolver: None,
            #[cfg(not(target_arch = "wasm32"))]
            manifests: BTreeMap::new(),
            #[cfg(not(target_arch = "wasm32"))]
            dir_lookup: BTreeMap::new(),
        }
    }

    /// Creates an empty exclusion cache backed by an explicit caller-provided manifest resolver.
    #[must_use]
    pub const fn with_resolver(resolver: CorpusFilesResolver) -> Self {
        #[cfg(target_arch = "wasm32")]
        let _ = resolver;
        Self {
            #[cfg(not(target_arch = "wasm32"))]
            resolver: Some(resolver),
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
                for name in ["hillclimb.toml", "HILLCLIMB.toml"] {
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
                let loaded = load_manifest_exclusions(&manifest_path, mdir, self.resolver);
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
    case: Vec<MinimalExclusionCase>,
    #[serde(default)]
    corpus: Vec<CorpusSource>,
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
struct MinimalExclusionCase {
    #[serde(default)]
    file: Option<String>,
    #[serde(default)]
    files: Vec<String>,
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
    // Canonicalize so symlinked relative corpus files or parent dirs match `file.canonical`.
    std::fs::canonicalize(&joined).unwrap_or(joined)
}

#[cfg(not(target_arch = "wasm32"))]
fn load_manifest_exclusions(
    manifest_path: &Path,
    manifest_dir: &Path,
    resolver: Option<CorpusFilesResolver>,
) -> Option<ManifestExclusions> {
    let mut files = BTreeSet::new();
    let mut dirs = Vec::new();
    if let Some(resolver) = resolver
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
            for corpus in &parsed.corpus {
                if let Ok(found) = corpus.discover(manifest_dir) {
                    files.extend(
                        found.keys().map(|rel| resolve_manifest_member(manifest_dir, rel)),
                    );
                    continue;
                }
                // A corpus that cannot be expanded excludes its whole literal directory, so that
                // `kayo fmt` never rewrites a case.
                let roots = corpus.roots().unwrap_or_default();
                for root in roots.iter().filter(|root| !root.is_empty()) {
                    dirs.push(resolve_manifest_member(manifest_dir, root));
                }
            }
            for case in &parsed.case {
                if let Some(rel) = &case.file {
                    files.insert(resolve_manifest_member(manifest_dir, rel));
                }
                for rel in &case.files {
                    files.insert(resolve_manifest_member(manifest_dir, rel));
                }
                if let Some(rel_proj) = &case.project {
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
