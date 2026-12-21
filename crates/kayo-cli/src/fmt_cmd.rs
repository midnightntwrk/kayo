//! `kayo fmt` command: deterministic, self-checking CST-native formatter for `.kayo` files and
//! user-defined `grammar` DSLs (`FMT-21`/`FMT-22`/`FMT-26`).

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::UNIX_EPOCH;

use clap::Args;
use kayo_cas_core::{
    ExeStat, FileStat, atomic_replace_cached, is_lower_hex_digest, pinned_exe_stat,
};
use kayo_dsl::lang::audit::review::unified_diff;
use kayo_dsl::lang::cache::ToolchainId;
use kayo_dsl::lang::core_ir::CoreGrammar;
use kayo_dsl::lang::cst::{
    expand_grammar_smashed_lines, format_grammar_source_cow_with_lints, lint_grammar_smashed_lines,
    parse_grammar_cst_resilient,
};
use kayo_dsl::lang::fmt::{
    FormatError, SmashedLineLint, SourceCorpusExclusionCache, expand_smashed_lines,
    fmt_policy_blake3, format_source_cow_with_lints, lint_kayo_smashed_lines, parse_kayo_cst,
    sort_imports,
};
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::cache_adapter::default_user_cas_dir;

const CLEAN_INDEX_VERSION: u32 = 3;
const CLEAN_INDEX_FILENAME: &str = "fmt_clean_index_v3.json";
const CLEAN_INDEX_LOCK_FILENAME: &str = "fmt_clean_index_v3.lock";

/// Git-based file discovery flags for `kayo fmt`.
#[derive(Debug, Default, Args)]
pub struct GitScopeArgs {
    /// Format only git-staged files (`git diff -z --cached --name-only`).
    #[arg(long)]
    pub staged: bool,
    /// Format only git-changed files (`git diff -z --name-only HEAD`).
    #[arg(long)]
    pub changed: bool,
    /// Include `driver = "source"` corpus files declared in `hillclimb.toml` (excluded by default).
    #[arg(long)]
    pub include_source_corpus: bool,
}

/// Optional compiler-verified cleanup & cache control flags for `kayo fmt`.
#[derive(Debug, Default, Args)]
pub struct CleanupArgs {
    /// Disable local stat+BLAKE3 `O(1)` `--check` memoization.
    #[arg(long)]
    pub no_cache: bool,
    /// Opt-in compiler-verified cleanup: auto-expand `smashed-line` lists.
    #[arg(long)]
    pub expand_smashed: bool,
    /// Opt-in compiler-verified cleanup: sort contiguous top-level `import` blocks.
    #[arg(long)]
    pub sort_imports: bool,
}

/// Command-line arguments for `kayo fmt`.
#[derive(Debug, Default, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "clap CLI flag struct with independent boolean modes (--check/--diff/--stdout/--stdin)"
)]
pub struct FmtArgs {
    /// `.kayo` (or user-DSL) files or directories to format (defaults to current directory `.`).
    pub paths: Vec<PathBuf>,
    /// Check formatting without modifying any files (exits non-zero if any file would change).
    #[arg(long)]
    pub check: bool,
    /// Show unified diffs for files that would change without modifying any files (implies `--check`).
    #[arg(long)]
    pub diff: bool,
    /// Print formatted source for a single file to stdout without writing to disk.
    #[arg(long)]
    pub stdout: bool,
    /// Read source from stdin and write formatted output to stdout (or run `--check`/`--diff`).
    #[arg(long)]
    pub stdin: bool,
    /// Virtual file path reported in diagnostics and diffs when using `--stdin`.
    #[arg(long)]
    pub stdin_filepath: Option<PathBuf>,
    /// Optional `.kayo` specification or `kayo.toml` defining a `grammar` to format files of that user DSL.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations.
    #[arg(long)]
    pub grammar: Option<String>,
    /// Git & corpus-filtering scope flags.
    #[command(flatten)]
    pub scope: GitScopeArgs,
    /// Cache & compiler-verified cleanup flags.
    #[command(flatten)]
    pub cleanups: CleanupArgs,
}

#[derive(Debug, Serialize)]
struct FmtReport {
    check_mode: bool,
    checked: usize,
    formatted: usize,
    unchanged: usize,
    cas_hits: usize,
    skipped_source_corpus: usize,
    would_change: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    diffs: Vec<FmtDiffEntry>,
    #[serde(skip_serializing_if = "Option::is_none")]
    formatted_text: Option<String>,
    lints: Vec<FmtLintEntry>,
    errors: Vec<FmtFileError>,
}

#[derive(Debug, Serialize)]
struct FmtDiffEntry {
    path: String,
    diff: String,
}

#[derive(Debug, Serialize)]
struct FmtLintEntry {
    path: String,
    lint: SmashedLineLint,
}

#[derive(Debug, Serialize)]
struct FmtFileError {
    path: String,
    error: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    col: Option<usize>,
}

#[derive(Debug, Clone)]
struct FmtErrorDetail {
    message: String,
    line: Option<usize>,
    col: Option<usize>,
}

impl FmtErrorDetail {
    fn plain(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            line: None,
            col: None,
        }
    }

    fn from_kayo_err(err: &FormatError) -> Self {
        let (line, col) = match err {
            FormatError::InputParse(lang_err) => lang_err
                .span()
                .map_or((None, None), |sp| (Some(sp.line as usize), Some(sp.col as usize))),
            _ => (None, None),
        };
        Self {
            message: err.to_string(),
            line,
            col,
        }
    }

    fn from_grammar_err(g: &CoreGrammar, src: &str, msg: String) -> Self {
        let parsed = parse_grammar_cst_resilient(g, src);
        let (line, col) = parsed
            .diagnostics
            .first()
            .map_or((None, None), |d| (Some(d.span.line), Some(d.span.col)));
        Self {
            message: msg,
            line,
            col,
        }
    }
}

/// Single-file stat+BLAKE3 clean index (`FMT-22`/`FMT-26`):
/// - Git-style racily-clean guard (`entry.mtime >= index_mtime` falls back to BLAKE3; fails closed
///   when `index_mtime` is unavailable).
/// - Post-open `fstat` avoids pre-read stat TOCTOU on both the index file and formatted targets.
/// - Exclusive lockfile + reload-and-merge on `flush()` prevents concurrent writers clobbering.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct CachedManifestExclusion {
    stat: FileStat,
    files: Vec<PathBuf>,
    dirs: Vec<PathBuf>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CleanIndexFile {
    version: u32,
    toolchain_hash: String,
    #[serde(default)]
    exe_stat: Option<ExeStat>,
    entries: BTreeMap<String, CleanIndexEntry>,
    #[serde(default)]
    manifest_exclusions: BTreeMap<String, CachedManifestExclusion>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct CleanIndexEntry {
    stat: FileStat,
    content_blake3: String,
    lints: Vec<SmashedLineLint>,
}

struct CleanIndexStore {
    path: PathBuf,
    lock_path: PathBuf,
    toolchain_hash: String,
    exe_stat: Option<ExeStat>,
    exe_stat_dirty: bool,
    index_mtime: Option<(u64, u32)>,
    entries: BTreeMap<String, CleanIndexEntry>,
    manifest_exclusions: BTreeMap<String, CachedManifestExclusion>,
    updates: Mutex<Vec<(String, CleanIndexEntry)>>,
    manifest_updates: Mutex<Vec<(String, CachedManifestExclusion)>>,
}

/// Opens `path` once, reads post-open `fstat` mtime and payload bytes together (eliminating
/// `metadata` + `read` TOCTOU and double JSON deserialization).
fn read_clean_index_with_mtime(path: &Path) -> Option<(CleanIndexFile, (u64, u32))> {
    let mut f = fs::File::open(path).ok()?;
    let mtime = f
        .metadata()
        .ok()?
        .modified()
        .ok()?
        .duration_since(UNIX_EPOCH)
        .ok()?;
    let mut bytes = Vec::new();
    f.read_to_end(&mut bytes).ok()?;
    let file = serde_json::from_slice::<CleanIndexFile>(&bytes).ok()?;
    Some((file, (mtime.as_secs(), mtime.subsec_nanos())))
}

impl CleanIndexStore {
    #[cfg(test)]
    fn open(dir: &Path, toolchain_hash: String) -> Self {
        let path = dir.join(CLEAN_INDEX_FILENAME);
        let lock_path = dir.join(CLEAN_INDEX_LOCK_FILENAME);
        let loaded = read_clean_index_with_mtime(&path);
        let index_mtime = loaded.as_ref().map(|(_, m)| *m);
        let matching = loaded
            .map(|(f, _)| f)
            .filter(|f| f.version == CLEAN_INDEX_VERSION && f.toolchain_hash == toolchain_hash);
        let exe_stat = matching.as_ref().and_then(|f| f.exe_stat);
        let (entries, manifest_exclusions) = matching.map_or_else(
            || (BTreeMap::new(), BTreeMap::new()),
            |f| (f.entries, f.manifest_exclusions),
        );
        Self {
            path,
            lock_path,
            toolchain_hash,
            exe_stat,
            exe_stat_dirty: false,
            index_mtime,
            entries,
            manifest_exclusions,
            updates: Mutex::new(Vec::new()),
            manifest_updates: Mutex::new(Vec::new()),
        }
    }

    /// Opens the clean index for the running executable using `fstat` on the pinned executable fd
    /// (`kayo_cas_core::pinned_exe_stat()`, ~0.005 ms): reuses the persisted `toolchain_hash`
    /// whenever `(dev, ino, mtime, ctime, len)` matches, and falls back to full BLAKE3 hashing via
    /// `ToolchainId::current()` on rebuilds or cold starts (reusing the single parsed JSON file).
    fn open_for_current_exe(dir: &Path) -> Option<Self> {
        let path = dir.join(CLEAN_INDEX_FILENAME);
        let lock_path = dir.join(CLEAN_INDEX_LOCK_FILENAME);
        let exe_stat = pinned_exe_stat();
        let loaded = read_clean_index_with_mtime(&path);
        let index_mtime = loaded.as_ref().map(|(_, m)| *m);
        if let Some(cur_stat) = exe_stat
            && let Some((file, _)) = loaded.as_ref()
            && file.version == CLEAN_INDEX_VERSION
            && file.exe_stat == Some(cur_stat)
            && is_lower_hex_digest(&file.toolchain_hash)
        {
            let (file, _) = loaded?;
            return Some(Self {
                path,
                lock_path,
                toolchain_hash: file.toolchain_hash,
                exe_stat: Some(cur_stat),
                exe_stat_dirty: false,
                index_mtime,
                entries: file.entries,
                manifest_exclusions: file.manifest_exclusions,
                updates: Mutex::new(Vec::new()),
                manifest_updates: Mutex::new(Vec::new()),
            });
        }
        let toolchain = ToolchainId::current();
        if !toolchain.is_persistable() {
            return None;
        }
        let toolchain_hash = toolchain.digest().to_string();
        let matching = loaded
            .map(|(f, _)| f)
            .filter(|f| f.version == CLEAN_INDEX_VERSION && f.toolchain_hash == toolchain_hash);
        let exe_stat_dirty =
            exe_stat.is_some() && matching.as_ref().is_some_and(|f| f.exe_stat != exe_stat);
        let (entries, manifest_exclusions) = matching.map_or_else(
            || (BTreeMap::new(), BTreeMap::new()),
            |f| (f.entries, f.manifest_exclusions),
        );
        Some(Self {
            path,
            lock_path,
            toolchain_hash,
            exe_stat,
            exe_stat_dirty,
            index_mtime,
            entries,
            manifest_exclusions,
            updates: Mutex::new(Vec::new()),
            manifest_updates: Mutex::new(Vec::new()),
        })
    }

    fn key(policy_hash: &str, canonical_path: &Path) -> String {
        format!("{policy_hash}\0{}", canonical_path.display())
    }

    /// Zero-read warm stat lookup with fail-closed Git-style racily-clean guard: returns cached
    /// lints only if full `(dev, ino, mtime, ctime, len)` [`FileStat`] matches AND the file's
    /// mtime is strictly older than the index file's post-open `fstat` mtime.
    fn lookup_by_stat(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        stat: Option<FileStat>,
    ) -> Option<Vec<SmashedLineLint>> {
        let cur = stat?;
        let im = self.index_mtime?;
        if (cur.mtime_secs, cur.mtime_nanos) >= im {
            return None;
        }
        let key = Self::key(policy_hash, canonical_path);
        let entry = self.entries.get(&key)?;
        if entry.stat == cur {
            Some(entry.lints.clone())
        } else {
            None
        }
    }

    /// Fallback BLAKE3 content match when metadata changed (or racily clean) without changing bytes.
    fn lookup_by_blake3(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        content_hash: &str,
        stat: Option<FileStat>,
    ) -> Option<Vec<SmashedLineLint>> {
        let key = Self::key(policy_hash, canonical_path);
        let entry = self.entries.get(&key)?;
        if entry.content_blake3 == content_hash {
            if let Some(cur) = stat
                && entry.stat != cur
            {
                self.record_entry(
                    key,
                    CleanIndexEntry {
                        stat: cur,
                        content_blake3: entry.content_blake3.clone(),
                        lints: entry.lints.clone(),
                    },
                );
            }
            Some(entry.lints.clone())
        } else {
            None
        }
    }

    fn record_clean(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        canonical_bytes: &[u8],
        precomputed_hash: Option<String>,
        lints: &[SmashedLineLint],
        stat: Option<FileStat>,
    ) {
        let Some(cur) = stat else {
            return;
        };
        let key = Self::key(policy_hash, canonical_path);
        let content_blake3 = precomputed_hash
            .unwrap_or_else(|| blake3::hash(canonical_bytes).to_hex().to_string());
        let entry = CleanIndexEntry {
            stat: cur,
            content_blake3,
            lints: lints.to_vec(),
        };
        self.record_entry(key, entry);
    }

    fn record_entry(&self, key: String, entry: CleanIndexEntry) {
        if let Ok(mut guard) = self.updates.lock() {
            guard.push((key, entry));
        }
    }

    /// Lazy stat-validated manifest exclusion lookup with fail-closed Git-style racily-clean guard
    /// (`mtime < index_mtime`): only stats ancestor manifests actually encountered on this run.
    fn lookup_manifest_exclusion(&self, manifest_path: &Path) -> Option<(Vec<PathBuf>, Vec<PathBuf>)> {
        let im = self.index_mtime?;
        let key = manifest_path.display().to_string();
        let cached = self.manifest_exclusions.get(&key)?;
        let cur = FileStat::from_path(manifest_path)?;
        if (cur.mtime_secs, cur.mtime_nanos) >= im || cur != cached.stat {
            return None;
        }
        Some((cached.files.clone(), cached.dirs.clone()))
    }

    /// Records manifests freshly opened and parsed during this session using their post-open
    /// `fstat` [`FileStat`] captured before reading bytes (zero read-then-late-stat TOCTOU).
    fn record_loaded_manifest_exclusions(
        &self,
        loaded: Vec<(PathBuf, FileStat, Vec<PathBuf>, Vec<PathBuf>)>,
    ) {
        if loaded.is_empty() {
            return;
        }
        if let Ok(mut guard) = self.manifest_updates.lock() {
            for (manifest_path, stat, files, dirs) in loaded {
                let key = manifest_path.display().to_string();
                let cand = CachedManifestExclusion { stat, files, dirs };
                if self.manifest_exclusions.get(&key) != Some(&cand) {
                    guard.push((key, cand));
                }
            }
        }
    }

    /// Persists recorded updates (or refreshed `exe_stat` / manifest exclusion metadata) under an
    /// exclusive advisory lock, reloading and merging any concurrent process's updates before
    /// atomically replacing the index file.
    fn flush(self) {
        let pending = self.updates.into_inner().unwrap_or_default();
        let pending_manifests = self.manifest_updates.into_inner().unwrap_or_default();
        if pending.is_empty() && pending_manifests.is_empty() && !self.exe_stat_dirty {
            return;
        }
        if let Some(parent) = self.path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let lock_file = fs::OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&self.lock_path)
            .ok();
        let locked = lock_file.as_ref().is_some_and(|f| f.lock().is_ok());

        // Reload latest on-disk index under lock so concurrent `kayo fmt` runs merge cleanly.
        let disk_matching = fs::read(&self.path)
            .ok()
            .and_then(|bytes| serde_json::from_slice::<CleanIndexFile>(&bytes).ok())
            .filter(|f| {
                f.version == CLEAN_INDEX_VERSION && f.toolchain_hash == self.toolchain_hash
            });
        let disk_exe_stat = disk_matching.as_ref().and_then(|f| f.exe_stat);
        let (mut merged, mut merged_manifests) = disk_matching.map_or(
            (self.entries, self.manifest_exclusions),
            |f| (f.entries, f.manifest_exclusions),
        );

        let mut changed = self.exe_stat.is_some() && disk_exe_stat != self.exe_stat;
        for (k, v) in pending {
            if merged.get(&k) != Some(&v) {
                merged.insert(k, v);
                changed = true;
            }
        }
        for (k, v) in pending_manifests {
            if merged_manifests.get(&k) != Some(&v) {
                merged_manifests.insert(k, v);
                changed = true;
            }
        }
        if changed {
            if merged.len() > 20_000 {
                let excess = merged.len() - 16_000;
                let keys: Vec<String> = merged.keys().take(excess).cloned().collect();
                for k in keys {
                    merged.remove(&k);
                }
            }
            if merged_manifests.len() > 256 {
                merged_manifests.retain(|k, _| Path::new(k).is_file());
                if merged_manifests.len() > 512 {
                    let excess = merged_manifests.len() - 256;
                    let keys: Vec<String> = merged_manifests.keys().take(excess).cloned().collect();
                    for k in keys {
                        merged_manifests.remove(&k);
                    }
                }
            }
            let file = CleanIndexFile {
                version: CLEAN_INDEX_VERSION,
                toolchain_hash: self.toolchain_hash,
                exe_stat: self.exe_stat,
                entries: merged,
                manifest_exclusions: merged_manifests,
            };
            if let Ok(bytes) = serde_json::to_vec(&file) {
                let _ = atomic_replace_cached(&self.path, &bytes);
            }
        }
        if locked && let Some(f) = lock_file {
            let _ = f.unlock();
        }
    }
}

fn file_stat_tuple(path: &Path) -> Option<FileStat> {
    FileStat::from_path(path)
}

fn read_file_with_fstat(path: &Path) -> Result<(String, Option<FileStat>), std::io::Error> {
    let mut f = fs::File::open(path)?;
    let stat = f.metadata().ok().and_then(|m| FileStat::from_metadata(&m));
    let mut src = String::new();
    f.read_to_string(&mut src)?;
    Ok((src, stat))
}

/// Single unified formatting backend shared across `.kayo` and `--spec` user DSLs (`FMT-26`).
#[derive(Clone, Copy)]
enum FmtBackend<'a> {
    KayoLang,
    Generic(&'a CoreGrammar),
}

impl FmtBackend<'_> {
    fn apply_cleanups(
        self,
        src: &str,
        mode: FmtExecMode,
    ) -> Result<Cow<'_, str>, FmtErrorDetail> {
        let mut working = Cow::Borrowed(src);
        if mode.sort_imports && matches!(self, Self::KayoLang) {
            // In polyglot auto-routing mode (`kayo fmt --sort-imports .`), non-`.kayo` DSL files
            // simply skip import sorting (explicit `--spec` + `--sort-imports` is rejected by
            // `validate_flags`).
            working = Cow::Owned(
                sort_imports(&working)
                    .map_err(|e| FmtErrorDetail::from_kayo_err(&e))?
                    .0,
            );
        }
        if mode.expand_smashed {
            working = match self {
                Self::KayoLang => Cow::Owned(
                    expand_smashed_lines(&working)
                        .map_err(|e| FmtErrorDetail::from_kayo_err(&e))?
                        .0,
                ),
                Self::Generic(g) => Cow::Owned(
                    expand_grammar_smashed_lines(g, &working)
                        .map_err(|msg| FmtErrorDetail::from_grammar_err(g, &working, msg))?
                        .0,
                ),
            };
        }
        Ok(working)
    }

    fn format_with_lints(
        self,
        src: &str,
    ) -> Result<kayo_dsl::lang::fmt::FormatCowOutput<'_>, FmtErrorDetail> {
        match self {
            Self::KayoLang => format_source_cow_with_lints(src)
                .map_err(|e| FmtErrorDetail::from_kayo_err(&e)),
            Self::Generic(g) => format_grammar_source_cow_with_lints(g, src)
                .map_err(|msg| FmtErrorDetail::from_grammar_err(g, src, msg)),
        }
    }

    /// Computes lint offsets directly in input `src` coordinates (so `--check --json` `fix`
    /// byte spans on dirty files point into the actual on-disk input bytes!).
    fn lint_input(self, src: &str) -> Vec<SmashedLineLint> {
        match self {
            Self::KayoLang => {
                let parsed = parse_kayo_cst(src);
                if parsed.is_ok() {
                    lint_kayo_smashed_lines(src, &parsed)
                } else {
                    Vec::new()
                }
            }
            Self::Generic(g) => lint_grammar_smashed_lines(g, src),
        }
    }
}

enum FileOutcome {
    Unchanged {
        lints: Vec<SmashedLineLint>,
        cas_hit: bool,
    },
    WouldChange {
        lints: Vec<SmashedLineLint>,
        diff: Option<String>,
    },
    Formatted(Vec<SmashedLineLint>),
    Error(FmtErrorDetail),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WriteMode {
    Write,
    Check,
    Diff,
}

#[derive(Clone, Copy)]
struct FmtExecMode {
    write: WriteMode,
    expand_smashed: bool,
    sort_imports: bool,
}

impl FmtExecMode {
    const fn is_check(self) -> bool {
        !matches!(self.write, WriteMode::Write)
    }
}

#[derive(Clone, Copy)]
struct FmtRunCtx<'a> {
    backend: FmtBackend<'a>,
    mode: FmtExecMode,
    index: Option<&'a CleanIndexStore>,
    policy_hash: &'a str,
}

/// Loaded `CoreProgram` + precomputed per-grammar `fmt_policy_blake3` hashes (shared across
/// threads via `Arc` with zero cloning).
struct LoadedSpec {
    core: Box<kayo_dsl::lang::core_ir::CoreProgram>,
    ext_to_idx: BTreeMap<String, usize>,
    policy_hashes: Vec<String>,
}

/// Per-`kayo.toml` lazy polyglot entry: discovery reads ONLY the tiny TOML `extensions` table,
/// deferring `load_spec_core` into `OnceLock` until a matching non-`.kayo` file is actually
/// formatted (zero cold-start tax on `.kayo` files — `FMT-29d`).
struct LazyManifest {
    manifest_path: PathBuf,
    ext_to_name: BTreeMap<String, String>,
    loaded: OnceLock<Result<Arc<LoadedSpec>, String>>,
}

impl LazyManifest {
    fn get_or_load(&self) -> Result<&Arc<LoadedSpec>, String> {
        let res = self.loaded.get_or_init(|| {
            let core = load_spec_core(&self.manifest_path).map_err(|e| e.to_string())?;
            let mut ext_to_idx = BTreeMap::new();
            for (ext, gname) in &self.ext_to_name {
                let Some(gidx) = core.grammars.iter().position(|g| g.name == *gname) else {
                    return Err(format!(
                        "manifest `{}` declares [[grammar]] `{gname}` which is not defined in its spec",
                        self.manifest_path.display()
                    ));
                };
                ext_to_idx.insert(ext.clone(), gidx);
            }
            let policy_hashes = core
                .grammars
                .iter()
                .map(CoreGrammar::fmt_policy_blake3)
                .collect();
            Ok(Arc::new(LoadedSpec {
                core,
                ext_to_idx,
                policy_hashes,
            }))
        });
        res.as_ref().map_err(Clone::clone)
    }
}

enum ResolvedBackend {
    KayoLang {
        policy_hash: String,
    },
    Generic {
        spec: Arc<LoadedSpec>,
        grammar_idx: usize,
    },
}

impl ResolvedBackend {
    fn as_backend(&self) -> FmtBackend<'_> {
        match self {
            Self::KayoLang { .. } => FmtBackend::KayoLang,
            Self::Generic { spec, grammar_idx } => {
                FmtBackend::Generic(&spec.core.grammars[*grammar_idx])
            }
        }
    }

    fn policy_hash(&self) -> &str {
        match self {
            Self::KayoLang { policy_hash } => policy_hash,
            Self::Generic { spec, grammar_idx } => &spec.policy_hashes[*grammar_idx],
        }
    }
}

enum RouterMode {
    ExplicitSpec {
        spec: Arc<LoadedSpec>,
        grammar_idx: usize,
    },
    Auto {
        manifests: Mutex<BTreeMap<PathBuf, Arc<LazyManifest>>>,
        dir_to_manifest: Mutex<BTreeMap<PathBuf, Option<PathBuf>>>,
    },
}

/// Single lazy workspace router unifying `.kayo`, explicit `--spec`, and multi-manifest
/// `kayo.toml` `[[grammar]]` routing across files, directories, `--stdin-filepath`, `--stdout`,
/// `--staged`/`--changed`, and `--sort-imports` (`FMT-29d`).
struct WorkspaceRouter {
    mode: RouterMode,
    kayo_policy_hash: String,
}

impl WorkspaceRouter {
    fn for_args(args: &FmtArgs) -> Result<Self, CliError> {
        let kayo_policy_hash = fmt_policy_blake3().to_owned();
        if let Some(spec_path) = &args.spec {
            let core = load_spec_core(spec_path)?;
            let grammar = select_grammar(&core, args.grammar.as_deref(), spec_path)?;
            let grammar_idx = core
                .grammars
                .iter()
                .position(|g| std::ptr::eq(g, grammar))
                .unwrap_or(0);
            let policy_hashes = core
                .grammars
                .iter()
                .map(CoreGrammar::fmt_policy_blake3)
                .collect();
            return Ok(Self {
                mode: RouterMode::ExplicitSpec {
                    spec: Arc::new(LoadedSpec {
                        core,
                        ext_to_idx: BTreeMap::new(),
                        policy_hashes,
                    }),
                    grammar_idx,
                },
                kayo_policy_hash,
            });
        }
        if args.grammar.is_some() {
            return Err(CliError::InvalidArgument(
                "`--grammar <Name>` requires `--spec <spec>`".to_owned(),
            ));
        }
        Ok(Self {
            mode: RouterMode::Auto {
                manifests: Mutex::new(BTreeMap::new()),
                dir_to_manifest: Mutex::new(BTreeMap::new()),
            },
            kayo_policy_hash,
        })
    }

    const fn is_explicit_spec(&self) -> bool {
        matches!(self.mode, RouterMode::ExplicitSpec { .. })
    }

    /// Cached upward lookup for the nearest `kayo.toml` declaring `[[grammar]]` (reads ONLY the
    /// tiny TOML manifest, NEVER calling `load_spec_core`).
    fn nearest_lazy_manifest(&self, path: &Path) -> Option<Arc<LazyManifest>> {
        let RouterMode::Auto {
            manifests,
            dir_to_manifest,
        } = &self.mode
        else {
            return None;
        };
        let raw_dir = if path.is_dir() {
            path.to_path_buf()
        } else {
            path.parent()
                .filter(|p| !p.as_os_str().is_empty())
                .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
        };
        let start_dir = fs::canonicalize(&raw_dir).unwrap_or_else(|_| {
            let abs = if raw_dir.is_absolute() {
                raw_dir
            } else {
                std::env::current_dir()
                    .map(|cwd| cwd.join(&raw_dir))
                    .unwrap_or(raw_dir)
            };
            normalize_lexical_path(&abs)
        });
        if let Ok(guard) = dir_to_manifest.lock()
            && let Some(cached) = guard.get(&start_dir)
        {
            let mpath = cached.as_ref()?;
            return manifests.lock().ok()?.get(mpath).cloned();
        }

        let mut dir = start_dir.clone();
        let mut found: Option<(PathBuf, Arc<LazyManifest>)> = None;
        loop {
            if let Ok(guard) = dir_to_manifest.lock()
                && let Some(cached) = guard.get(&dir)
            {
                if let Some(mpath) = cached
                    && let Some(lm) = manifests.lock().ok().and_then(|m| m.get(mpath).cloned())
                {
                    found = Some((mpath.clone(), lm));
                }
                break;
            }
            let candidate = dir.join("kayo.toml");
            if candidate.is_file()
                && let Ok(manifest) = kayo_dsl::lang::manifest::KayoManifest::load(&candidate)
                && !manifest.grammars.is_empty()
            {
                let mut ext_to_name = BTreeMap::new();
                for decl in &manifest.grammars {
                    for ext in &decl.extensions {
                        ext_to_name.insert(ext.to_ascii_lowercase(), decl.name.clone());
                    }
                }
                if !ext_to_name.is_empty() {
                    let lm = manifests
                        .lock()
                        .ok()
                        .map(|mut map| {
                            map.entry(candidate.clone())
                                .or_insert_with(|| {
                                    Arc::new(LazyManifest {
                                        manifest_path: candidate.clone(),
                                        ext_to_name,
                                        loaded: OnceLock::new(),
                                    })
                                })
                                .clone()
                        })?;
                    found = Some((candidate, lm));
                    break;
                }
            }
            if !dir.pop() {
                break;
            }
        }
        if let Ok(mut guard) = dir_to_manifest.lock() {
            guard.insert(start_dir, found.as_ref().map(|(p, _)| p.clone()));
        }
        found.map(|(_, lm)| lm)
    }

    /// Checks if canonical directory `canon_dir` directly contains a `kayo.toml` with
    /// `[[grammar]]` declarations (keyed identically to `nearest_lazy_manifest` on
    /// `canon_dir.join("kayo.toml")` so symlinked manifests never drift or double-elaborate).
    fn manifest_directly_in_dir(&self, canon_dir: &Path) -> Option<Arc<LazyManifest>> {
        let RouterMode::Auto { manifests, .. } = &self.mode else {
            return None;
        };
        let candidate = canon_dir.join("kayo.toml");
        if !candidate.is_file() {
            return None;
        }
        if let Ok(guard) = manifests.lock()
            && let Some(lm) = guard.get(&candidate)
        {
            return Some(Arc::clone(lm));
        }
        let manifest = kayo_dsl::lang::manifest::KayoManifest::load(&candidate).ok()?;
        if manifest.grammars.is_empty() {
            return None;
        }
        let mut ext_to_name = BTreeMap::new();
        for decl in &manifest.grammars {
            for ext in &decl.extensions {
                ext_to_name.insert(ext.to_ascii_lowercase(), decl.name.clone());
            }
        }
        if ext_to_name.is_empty() {
            return None;
        }
        manifests.lock().ok().map(|mut map| {
            map.entry(candidate.clone())
                .or_insert_with(|| {
                    Arc::new(LazyManifest {
                        manifest_path: candidate,
                        ext_to_name,
                        loaded: OnceLock::new(),
                    })
                })
                .clone()
        })
    }

    /// Populates `dir_to_manifest` during a directory walk so subsequent `resolve_for_path` calls
    /// hit cache in `O(1)` without re-walking parent directories.
    fn cache_dir_manifest(&self, canon_dir: &Path, active: Option<&Arc<LazyManifest>>) {
        if let RouterMode::Auto {
            dir_to_manifest, ..
        } = &self.mode
            && let Ok(mut guard) = dir_to_manifest.lock()
        {
            guard.insert(
                canon_dir.to_path_buf(),
                active.map(|lm| lm.manifest_path.clone()),
            );
        }
    }

    /// Fast discovery filter (zero spec elaboration!): matches `.kayo` files and any file whose
    /// nearest `kayo.toml` declares its extension (or every file in `--spec` mode).
    fn matches_path(&self, path: &Path) -> bool {
        if self.is_explicit_spec() {
            return true;
        }
        let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
            return false;
        };
        let lower = ext.to_ascii_lowercase();
        if lower == "kayo" {
            return true;
        }
        self.nearest_lazy_manifest(path)
            .is_some_and(|lm| lm.ext_to_name.contains_key(&lower))
    }

    /// Resolves the concrete formatter backend for `path`, lazily loading the manifest's spec
    /// ONLY when `path` matches a non-`.kayo` `[[grammar]]` extension!
    fn resolve_for_path(&self, path: Option<&Path>) -> Result<ResolvedBackend, FmtErrorDetail> {
        if let RouterMode::ExplicitSpec { spec, grammar_idx } = &self.mode {
            return Ok(ResolvedBackend::Generic {
                spec: Arc::clone(spec),
                grammar_idx: *grammar_idx,
            });
        }
        if let Some(p) = path
            && let Some(ext) = p.extension().and_then(|e| e.to_str())
        {
            let lower = ext.to_ascii_lowercase();
            if lower != "kayo"
                && let Some(lm) = self.nearest_lazy_manifest(p)
                && lm.ext_to_name.contains_key(&lower)
            {
                let loaded = lm.get_or_load().map_err(FmtErrorDetail::plain)?;
                if let Some(&gidx) = loaded.ext_to_idx.get(&lower) {
                    return Ok(ResolvedBackend::Generic {
                        spec: Arc::clone(loaded),
                        grammar_idx: gidx,
                    });
                }
            }
        }
        Ok(ResolvedBackend::KayoLang {
            policy_hash: self.kayo_policy_hash.clone(),
        })
    }
}

impl FmtArgs {
    const fn exec_mode(&self) -> FmtExecMode {
        let write = if self.diff {
            WriteMode::Diff
        } else if self.check {
            WriteMode::Check
        } else {
            WriteMode::Write
        };
        FmtExecMode {
            write,
            expand_smashed: self.cleanups.expand_smashed,
            sort_imports: self.cleanups.sort_imports,
        }
    }

    fn validate_flags(&self) -> Result<(), CliError> {
        if self.stdout && (self.check || self.diff) {
            return Err(CliError::InvalidArgument(
                "`--stdout` cannot be combined with `--check` or `--diff`".to_owned(),
            ));
        }
        if self.stdin && !self.paths.is_empty() {
            return Err(CliError::InvalidArgument(
                "`--stdin` cannot be combined with file paths (use `--stdin-filepath <path>`)"
                    .to_owned(),
            ));
        }
        if self.stdin && (self.scope.staged || self.scope.changed) {
            return Err(CliError::InvalidArgument(
                "`--stdin` cannot be combined with `--staged` or `--changed`".to_owned(),
            ));
        }
        if self.spec.is_some() && (self.scope.staged || self.scope.changed) && self.paths.is_empty()
        {
            return Err(CliError::InvalidArgument(
                "`--spec` with `--staged` or `--changed` requires explicit path filter(s) so non-DSL repository files are not formatted"
                    .to_owned(),
            ));
        }
        if self.spec.is_some() && self.cleanups.sort_imports {
            return Err(CliError::InvalidArgument(
                "`--sort-imports` is only supported for `.kayo` files (not `--spec`)".to_owned(),
            ));
        }
        Ok(())
    }
}

/// Lexically normalizes `.` and `..` path components without touching the filesystem
/// (used when `fs::canonicalize` fails on non-existent virtual `--stdin-filepath` paths).
fn normalize_lexical_path(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp.as_os_str());
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// Executes `kayo fmt` through ONE unified lazy `WorkspaceRouter` pipeline (`FMT-29d`) and
/// returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid CLI arguments, I/O errors, or JSON serialization failure.
pub fn run(args: &FmtArgs, json_output: bool) -> Result<(bool, String), CliError> {
    args.validate_flags()?;
    let router = WorkspaceRouter::for_args(args)?;

    if args.stdin {
        let mut buf = String::new();
        std::io::stdin().read_to_string(&mut buf)?;
        let resolved = router
            .resolve_for_path(args.stdin_filepath.as_deref())
            .map_err(|e| CliError::InvalidArgument(e.message))?;
        return run_stdin_str(resolved.as_backend(), &buf, args, json_output);
    }

    let inputs = resolve_inputs(&router, args)?;
    if args.stdout {
        if inputs.len() != 1 || !inputs[0].is_file() {
            return Err(CliError::InvalidArgument(
                "`kayo fmt --stdout` requires exactly one target file path".to_owned(),
            ));
        }
        let resolved = router
            .resolve_for_path(Some(&inputs[0]))
            .map_err(|e| CliError::InvalidArgument(e.message))?;
        return run_stdout(resolved.as_backend(), &inputs, args);
    }

    let mode = args.exec_mode();
    let index = open_clean_index(args, mode, default_user_cas_dir().as_deref());
    let (active_files, skipped_source_corpus) =
        discover_active_files(&router, &inputs, args, index.as_ref())?;

    let per_file = run_parallel_lpt(&active_files, |file| {
        match router.resolve_for_path(Some(&file.display)) {
            Ok(resolved) => {
                let ctx = FmtRunCtx {
                    backend: resolved.as_backend(),
                    mode,
                    index: index.as_ref(),
                    policy_hash: resolved.policy_hash(),
                };
                process_single_file(file, ctx)
            }
            Err(err) => FileOutcome::Error(err),
        }
    });
    if let Some(store) = index {
        store.flush();
    }

    let report = assemble_report(
        mode.is_check(),
        active_files.len(),
        skipped_source_corpus,
        None,
        per_file,
    );
    render_report(&report, json_output)
}

fn select_grammar<'a>(
    core: &'a kayo_dsl::lang::core_ir::CoreProgram,
    grammar_name: Option<&str>,
    spec_path: &Path,
) -> Result<&'a CoreGrammar, CliError> {
    if core.grammars.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "spec `{}` defines no `grammar` declarations",
            spec_path.display()
        )));
    }
    if let Some(name) = grammar_name {
        return core
            .grammars
            .iter()
            .find(|g| g.name == name)
            .ok_or_else(|| {
                let avail: Vec<&str> = core.grammars.iter().map(|g| g.name.as_str()).collect();
                CliError::InvalidArgument(format!(
                    "grammar `{name}` not found in `{}` (available: {})",
                    spec_path.display(),
                    avail.join(", ")
                ))
            });
    }
    if core.grammars.len() == 1 {
        return Ok(&core.grammars[0]);
    }
    let avail: Vec<&str> = core.grammars.iter().map(|g| g.name.as_str()).collect();
    Err(CliError::InvalidArgument(format!(
        "spec `{}` defines multiple grammars ({}); specify `--grammar <Name>`",
        spec_path.display(),
        avail.join(", ")
    )))
}

fn run_stdin_str(
    backend: FmtBackend<'_>,
    src: &str,
    args: &FmtArgs,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let label = args
        .stdin_filepath
        .as_ref()
        .map_or_else(|| "<stdin>".to_owned(), |p| p.display().to_string());
    let mode = args.exec_mode();
    let working = backend
        .apply_cleanups(src, mode)
        .map_err(|err| CliError::InvalidArgument(format!("{label}: {}", err.message)))?;
    let (formatted, before_lints, post_lints) = backend
        .format_with_lints(&working)
        .map_err(|err| CliError::InvalidArgument(format!("{label}: {}", err.message)))?;
    if !mode.is_check() && !json_output {
        return Ok((true, formatted.into_owned()));
    }
    let unchanged = formatted.as_ref() == src;
    let lints = if mode.is_check() && !unchanged {
        if working.as_ref() == src {
            before_lints
        } else {
            backend.lint_input(src)
        }
    } else {
        post_lints
    };
    let formatted_text = (!mode.is_check() && json_output).then(|| formatted.as_ref().to_owned());
    let outcome = if unchanged {
        FileOutcome::Unchanged {
            lints,
            cas_hit: false,
        }
    } else if mode.is_check() {
        let diff = if mode.write == WriteMode::Diff {
            let (_, _, diff_text) = unified_diff(
                src,
                formatted.as_ref(),
                &format!("a/{label}"),
                &format!("b/{label}"),
                3,
            );
            Some(diff_text)
        } else {
            None
        };
        FileOutcome::WouldChange { lints, diff }
    } else {
        FileOutcome::Formatted(lints)
    };
    let report = assemble_report(
        mode.is_check(),
        1,
        0,
        formatted_text,
        vec![(PathBuf::from(&label), outcome)],
    );
    render_report(&report, json_output)
}

fn resolve_inputs(router: &WorkspaceRouter, args: &FmtArgs) -> Result<Vec<PathBuf>, CliError> {
    if args.scope.staged || args.scope.changed {
        let mut git_files = collect_git_targets(args.scope.staged, args.scope.changed)?;
        git_files.retain(|p| router.matches_path(p));
        if !args.paths.is_empty() {
            // Intersect git-changed files with explicitly provided path filters when both are given.
            let canon_roots: Vec<PathBuf> = args
                .paths
                .iter()
                .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
                .collect();
            git_files.retain(|f| {
                let cf = fs::canonicalize(f).unwrap_or_else(|_| f.clone());
                canon_roots.iter().any(|root| cf.starts_with(root))
            });
        }
        return Ok(git_files);
    }
    if args.paths.is_empty() {
        if !router.is_explicit_spec() {
            return Ok(vec![PathBuf::from(".")]);
        }
        return Err(CliError::InvalidArgument(
            "`kayo fmt --spec <spec>` requires at least one target file or directory path"
                .to_owned(),
        ));
    }
    Ok(args.paths.clone())
}

fn run_stdout(
    backend: FmtBackend<'_>,
    inputs: &[PathBuf],
    args: &FmtArgs,
) -> Result<(bool, String), CliError> {
    if inputs.len() != 1 || !inputs[0].is_file() {
        return Err(CliError::InvalidArgument(
            "`kayo fmt --stdout` requires exactly one target file path".to_owned(),
        ));
    }
    let src = fs::read_to_string(&inputs[0])?;
    let mode = args.exec_mode();
    let working = backend
        .apply_cleanups(&src, mode)
        .map_err(|err| CliError::InvalidArgument(format!("{}: {}", inputs[0].display(), err.message)))?;
    let (formatted, _, _) = backend
        .format_with_lints(&working)
        .map_err(|err| CliError::InvalidArgument(format!("{}: {}", inputs[0].display(), err.message)))?;
    Ok((true, formatted.into_owned()))
}

/// Pre-canonicalized file entry carrying display path, canonical path, and once-fetched `stat`
/// metadata across discovery, LPT scheduling, and clean-index lookup (eliminating ~4× redundant
/// `canonicalize`/`metadata` syscalls per file — `FMT-32`).
struct DiscoveredFile {
    display: PathBuf,
    canonical: PathBuf,
    stat: Option<FileStat>,
}

fn canonical_dedup_paths(paths: Vec<PathBuf>) -> Vec<DiscoveredFile> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let canon = fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
        if seen.insert(canon.clone()) {
            let stat = file_stat_tuple(&canon);
            out.push(DiscoveredFile {
                display: p,
                canonical: canon,
                stat,
            });
        }
    }
    out
}

fn dedup_discovered_pairs(pairs: Vec<(PathBuf, PathBuf)>) -> Vec<DiscoveredFile> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(pairs.len());
    for (display, canonical) in pairs {
        if seen.insert(canonical.clone()) {
            let stat = file_stat_tuple(&canonical);
            out.push(DiscoveredFile {
                display,
                canonical,
                stat,
            });
        }
    }
    out
}

fn discover_active_files(
    router: &WorkspaceRouter,
    inputs: &[PathBuf],
    args: &FmtArgs,
    index: Option<&CleanIndexStore>,
) -> Result<(Vec<DiscoveredFile>, usize), CliError> {
    let mut pairs = Vec::new();
    for input in inputs {
        if !input.exists() {
            return Err(CliError::InvalidArgument(format!(
                "path does not exist: {}",
                input.display()
            )));
        }
        collect_targets(input, router, &mut pairs)?;
    }
    pairs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let files = dedup_discovered_pairs(pairs);

    if router.is_explicit_spec() || args.scope.include_source_corpus {
        return Ok((files, 0));
    }
    let mut skipped = 0usize;
    let mut active = Vec::with_capacity(files.len());
    let mut excl_cache = SourceCorpusExclusionCache::new();
    for file in files {
        let excluded = if let Some(store) = index {
            excl_cache.is_excluded_canonical_with_cache(&file.canonical, &|mpath| {
                store.lookup_manifest_exclusion(mpath)
            })
        } else {
            excl_cache.is_excluded_canonical(&file.canonical)
        };
        if excluded {
            skipped += 1;
        } else {
            active.push(file);
        }
    }
    if let Some(store) = index {
        store.record_loaded_manifest_exclusions(excl_cache.take_newly_loaded());
    }
    Ok((active, skipped))
}

fn open_clean_index(
    args: &FmtArgs,
    mode: FmtExecMode,
    dir: Option<&Path>,
) -> Option<CleanIndexStore> {
    if args.cleanups.no_cache || mode.expand_smashed || mode.sort_imports {
        return None;
    }
    CleanIndexStore::open_for_current_exe(dir?)
}

fn assemble_report(
    check_mode: bool,
    checked: usize,
    skipped_source_corpus: usize,
    formatted_text: Option<String>,
    per_file: Vec<(PathBuf, FileOutcome)>,
) -> FmtReport {
    let mut report = FmtReport {
        check_mode,
        checked,
        formatted: 0,
        unchanged: 0,
        cas_hits: 0,
        skipped_source_corpus,
        would_change: Vec::new(),
        diffs: Vec::new(),
        formatted_text,
        lints: Vec::new(),
        errors: Vec::new(),
    };

    for (path, outcome) in per_file {
        let path_str = path.display().to_string();
        match outcome {
            FileOutcome::Unchanged { lints, cas_hit } => {
                report.unchanged += 1;
                if cas_hit {
                    report.cas_hits += 1;
                }
                for lint in lints {
                    report.lints.push(FmtLintEntry {
                        path: path_str.clone(),
                        lint,
                    });
                }
            }
            FileOutcome::WouldChange { lints, diff } => {
                report.would_change.push(path_str.clone());
                if let Some(d) = diff {
                    report.diffs.push(FmtDiffEntry {
                        path: path_str.clone(),
                        diff: d,
                    });
                }
                for lint in lints {
                    report.lints.push(FmtLintEntry {
                        path: path_str.clone(),
                        lint,
                    });
                }
            }
            FileOutcome::Formatted(lints) => {
                report.formatted += 1;
                for lint in lints {
                    report.lints.push(FmtLintEntry {
                        path: path_str.clone(),
                        lint,
                    });
                }
            }
            FileOutcome::Error(err) => {
                report.errors.push(FmtFileError {
                    path: path_str,
                    error: err.message,
                    line: err.line,
                    col: err.col,
                });
            }
        }
    }
    report
}

/// Executes `process` across `files` using Longest-Processing-Time-first (LPT, sorted by byte size
/// descending) dynamic work-stealing, then restores original path order.
fn run_parallel_lpt<F>(files: &[DiscoveredFile], process: F) -> Vec<(PathBuf, FileOutcome)>
where
    F: Fn(&DiscoveredFile) -> FileOutcome + Sync,
{
    let workers = std::thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get)
        .min(8);
    if files.len() <= 2 || workers <= 1 {
        return files
            .iter()
            .map(|f| (f.display.clone(), process(f)))
            .collect();
    }

    let mut order: Vec<(usize, u64)> = files
        .iter()
        .enumerate()
        .map(|(idx, f)| (idx, f.stat.map_or(0, |s| s.len)))
        .collect();
    order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let next_job = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<FileOutcome>>> =
        (0..files.len()).map(|_| Mutex::new(None)).collect();
    let order_ref = &order;
    let next_ref = &next_job;
    let slots_ref = &slots;
    let process_ref = &process;

    let mut panicked_workers = 0usize;
    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            handles.push(scope.spawn(move || {
                loop {
                    let job = next_ref.fetch_add(1, Ordering::Relaxed);
                    let Some(&(orig_idx, _)) = order_ref.get(job) else {
                        break;
                    };
                    let outcome = process_ref(&files[orig_idx]);
                    if let Ok(mut guard) = slots_ref[orig_idx].lock() {
                        *guard = Some(outcome);
                    }
                }
            }));
        }
        for handle in handles {
            if handle.join().is_err() {
                panicked_workers += 1;
            }
        }
    });

    files
        .iter()
        .enumerate()
        .map(|(idx, f)| {
            let outcome = slots[idx]
                .lock()
                .ok()
                .and_then(|mut g| g.take())
                .unwrap_or_else(|| {
                    FileOutcome::Error(FmtErrorDetail::plain(format!(
                        "formatter worker panicked ({panicked_workers} worker(s) failed)"
                    )))
                });
            (f.display.clone(), outcome)
        })
        .collect()
}

fn process_single_file(file: &DiscoveredFile, ctx: FmtRunCtx<'_>) -> FileOutcome {
    let path = file.display.as_path();
    let canon = file.canonical.as_path();

    // 1. Zero-read warm stat hit (with Git-style racily-clean guard).
    if let Some(store) = ctx.index
        && let Some(cached_lints) = store.lookup_by_stat(ctx.policy_hash, canon, file.stat)
    {
        return FileOutcome::Unchanged {
            lints: cached_lints,
            cas_hit: true,
        };
    }

    // 2. Open once and fstat the open descriptor (zero pre-read stat TOCTOU!).
    let (src, fstat) = match read_file_with_fstat(canon) {
        Ok(pair) => pair,
        Err(e) => return FileOutcome::Error(FmtErrorDetail::plain(e.to_string())),
    };

    // 3. Fallback BLAKE3 content hit when mtime changed or racily clean without content change;
    //    reuse the computed hash on clean record (eliminating double BLAKE3 hashing!).
    let mut precomputed_hash: Option<String> = None;
    if let Some(store) = ctx.index {
        let hash = blake3::hash(src.as_bytes()).to_hex().to_string();
        if let Some(cached_lints) = store.lookup_by_blake3(ctx.policy_hash, canon, &hash, fstat) {
            return FileOutcome::Unchanged {
                lints: cached_lints,
                cas_hit: true,
            };
        }
        precomputed_hash = Some(hash);
    }

    let working = match ctx.backend.apply_cleanups(&src, ctx.mode) {
        Ok(w) => w,
        Err(err) => return FileOutcome::Error(err),
    };

    match ctx.backend.format_with_lints(&working) {
        Ok((formatted, before_lints, post_lints)) => {
            let input_lints_opt = (working.as_ref() == src).then_some(before_lints);
            finalize_file_outcome(
                path,
                canon,
                &src,
                &formatted,
                precomputed_hash,
                input_lints_opt,
                post_lints,
                fstat,
                ctx,
            )
        }
        Err(err) => FileOutcome::Error(err),
    }
}

#[expect(clippy::too_many_arguments, reason = "internal file finalizer avoiding redundant dirty --check re-parse")]
fn finalize_file_outcome(
    display_path: &Path,
    canonical_path: &Path,
    src: &str,
    formatted: &str,
    precomputed_src_hash: Option<String>,
    input_lints_opt: Option<Vec<SmashedLineLint>>,
    post_lints: Vec<SmashedLineLint>,
    orig_stat: Option<FileStat>,
    ctx: FmtRunCtx<'_>,
) -> FileOutcome {
    if formatted == src {
        if let Some(store) = ctx.index {
            store.record_clean(
                ctx.policy_hash,
                canonical_path,
                src.as_bytes(),
                precomputed_src_hash,
                &post_lints,
                orig_stat,
            );
        }
        return FileOutcome::Unchanged {
            lints: post_lints,
            cas_hit: false,
        };
    }
    if ctx.mode.is_check() {
        let diff = if ctx.mode.write == WriteMode::Diff {
            let label = display_path.display().to_string();
            let (_, _, diff_text) = unified_diff(
                src,
                formatted,
                &format!("a/{label}"),
                &format!("b/{label}"),
                3,
            );
            Some(diff_text)
        } else {
            None
        };
        // Report lints in input `src` coordinates so `--check --json` `fix.{start,end}` edits
        // apply cleanly against the unmodified file on disk (zero redundant re-parse when no
        // pre-cleanup modified `src` — `FMT-30c`)!
        let input_lints = input_lints_opt.unwrap_or_else(|| ctx.backend.lint_input(src));
        return FileOutcome::WouldChange {
            lints: input_lints,
            diff,
        };
    }
    let new_stat = match write_formatted_preserving_meta(canonical_path, formatted.as_bytes()) {
        Ok(stat) => stat,
        Err(e) => return FileOutcome::Error(FmtErrorDetail::plain(e.to_string())),
    };
    if let Some(store) = ctx.index {
        store.record_clean(
            ctx.policy_hash,
            canonical_path,
            formatted.as_bytes(),
            None,
            &post_lints,
            new_stat,
        );
    }
    FileOutcome::Formatted(post_lints)
}

fn load_spec_core(spec_path: &Path) -> Result<Box<kayo_dsl::lang::core_ir::CoreProgram>, CliError> {
    if spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"))
    {
        let manifest_path = if spec_path.is_dir() {
            spec_path.join("kayo.toml")
        } else {
            spec_path.to_path_buf()
        };
        let loaded = Box::new(
            kayo_dsl::lang::project::load_project(&manifest_path).map_err(|e| {
                CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
            })?,
        );
        return kayo_dsl::lang::check::check_and_elaborate(&loaded.program)
            .map(Box::new)
            .map_err(|e| {
                CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
            });
    }
    kayo_dsl::lang::load_and_elaborate_with_overrides(spec_path, &BTreeMap::new())
        .map(|(_, core)| Box::new(core))
        .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))
}

/// Atomically writes `bytes` to `target`, setting original file permissions on the temporary file
/// BEFORE `fs::rename` so there is zero permission-leak window (`FMT-22`/`FMT-27`, no per-file
/// `fsync` stalls).
fn write_formatted_preserving_meta(
    path: &Path,
    bytes: &[u8],
) -> Result<Option<FileStat>, std::io::Error> {
    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
    let target = if fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
        fs::canonicalize(path)?
    } else {
        path.to_path_buf()
    };
    let perms = fs::metadata(&target).ok().map(|m| m.permissions());
    let parent = target.parent().unwrap_or_else(|| Path::new("."));
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(".kayo-fmt-{}-{seq}.tmp", std::process::id());
    let tmp_path = parent.join(tmp_name);

    let write_res = (|| -> Result<Option<FileStat>, std::io::Error> {
        let mut f = fs::File::create(&tmp_path)?;
        if let Some(p) = perms {
            f.set_permissions(p)?;
        }
        f.write_all(bytes)?;
        #[cfg(unix)]
        {
            fs::rename(&tmp_path, &target)?;
            let stat = f.metadata().ok().and_then(|m| FileStat::from_metadata(&m));
            drop(f);
            Ok(stat)
        }
        #[cfg(not(unix))]
        {
            drop(f);
            fs::rename(&tmp_path, &target)?;
            Ok(FileStat::from_path(&target))
        }
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    write_res
}

fn render_report(report: &FmtReport, json_output: bool) -> Result<(bool, String), CliError> {
    let clean = report.errors.is_empty() && (!report.check_mode || report.would_change.is_empty());

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)
            .map_err(|err| CliError::InvalidArgument(format!("fmt JSON: {err}")))?;
        out.push('\n');
        return Ok((clean, out));
    }

    let mut out = String::new();
    for entry in &report.diffs {
        out.push_str(&entry.diff);
        if !entry.diff.ends_with('\n') {
            out.push('\n');
        }
    }
    if report.diffs.is_empty() {
        for path in &report.would_change {
            let _ = writeln!(out, "would format: {path}");
        }
    }
    for entry in &report.lints {
        let _ = writeln!(
            out,
            "lint[smashed-line]: {}:{}:{}: {}",
            entry.path, entry.lint.line, entry.lint.col, entry.lint.message
        );
    }
    for err in &report.errors {
        let _ = writeln!(out, "error: {}: {}", err.path, err.error);
    }
    let _ = writeln!(
        out,
        "fmt: checked={}, formatted={}, unchanged={}, cas_hits={}, skipped_source_corpus={}, lints={}, errors={}",
        report.checked,
        report.formatted,
        report.unchanged,
        report.cas_hits,
        report.skipped_source_corpus,
        report.lints.len(),
        report.errors.len()
    );
    Ok((clean, out))
}

/// Resolves git-staged and/or git-changed paths safely from any subdirectory using
/// `git rev-parse --show-toplevel` + `git diff -z` (unioning both when `--staged --changed`).
fn collect_git_targets(staged: bool, changed: bool) -> Result<Vec<PathBuf>, CliError> {
    let top_spec = kayo_process::ProcessSpec::new("git").args(["rev-parse", "--show-toplevel"]);
    let top_out = kayo_process::run(&top_spec).map_err(|e| {
        CliError::InvalidArgument(format!("failed to resolve git repository root: {e}"))
    })?;
    if !top_out.success() {
        return Err(CliError::InvalidArgument(format!(
            "git rev-parse failed: {}",
            top_out.stderr_lossy().trim()
        )));
    }
    let repo_root = PathBuf::from(top_out.stdout_lossy().trim());

    let mut paths = Vec::new();
    let mut query_one = |extra_arg: &str| -> Result<(), CliError> {
        let spec = kayo_process::ProcessSpec::new("git")
            .args(["diff", "-z", "--name-only", "--diff-filter=ACMR", extra_arg]);
        let out = kayo_process::run(&spec).map_err(|e| {
            CliError::InvalidArgument(format!("failed to query git changed files: {e}"))
        })?;
        if !out.success() {
            return Err(CliError::InvalidArgument(format!(
                "git diff failed: {}",
                out.stderr_lossy().trim()
            )));
        }
        for slice in out.stdout.split(|&b| b == 0) {
            if slice.is_empty() {
                continue;
            }
            if let Ok(rel) = std::str::from_utf8(slice) {
                let p = repo_root.join(rel);
                if p.is_file() {
                    paths.push(p);
                }
            }
        }
        Ok(())
    };

    if staged {
        query_one("--cached")?;
    }
    if changed {
        query_one("HEAD")?;
    }
    paths.sort();
    Ok(canonical_dedup_paths(paths)
        .into_iter()
        .map(|f| f.display)
        .collect())
}

fn collect_targets(
    path: &Path,
    router: &WorkspaceRouter,
    out: &mut Vec<(PathBuf, PathBuf)>,
) -> Result<(), CliError> {
    if path.is_file() {
        if router.matches_path(path) {
            let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
            out.push((path.to_path_buf(), canon));
        }
        return Ok(());
    }
    let canon_root = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let root_manifest = router.nearest_lazy_manifest(&canon_root);
    collect_targets_dir(path, &canon_root, router, root_manifest.as_ref(), out)
}

fn collect_targets_dir(
    dir: &Path,
    canon_dir: &Path,
    router: &WorkspaceRouter,
    inherited_manifest: Option<&Arc<LazyManifest>>,
    out: &mut Vec<(PathBuf, PathBuf)>,
) -> Result<(), CliError> {
    let local_manifest = if router.is_explicit_spec() {
        None
    } else {
        router.manifest_directly_in_dir(canon_dir)
    };
    let active_manifest = local_manifest.as_ref().or(inherited_manifest);
    if !router.is_explicit_spec() {
        router.cache_dir_manifest(canon_dir, active_manifest);
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        if let Some(s) = name.to_str()
            && matches!(s, ".git" | "target" | ".lake" | "node_modules")
        {
            continue;
        }
        let ft = entry.file_type()?;
        let child = entry.path();
        if ft.is_dir() {
            let child_canon = canon_dir.join(&name);
            collect_targets_dir(&child, &child_canon, router, active_manifest, out)?;
        } else if ft.is_file() || (ft.is_symlink() && child.is_file()) {
            let matched = if router.is_explicit_spec() {
                true
            } else if let Some(ext) = child.extension().and_then(|e| e.to_str()) {
                let lower = ext.to_ascii_lowercase();
                lower == "kayo"
                    || active_manifest.is_some_and(|lm| lm.ext_to_name.contains_key(&lower))
            } else {
                false
            };
            if matched {
                let child_canon = if ft.is_symlink() {
                    fs::canonicalize(&child).unwrap_or_else(|_| canon_dir.join(&name))
                } else {
                    canon_dir.join(&name)
                };
                out.push((child, child_canon));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;
    use tempfile::tempdir;

    use super::{
        CleanIndexStore, CleanupArgs, FmtArgs, FmtBackend, FmtExecMode, FmtRunCtx, GitScopeArgs,
        WriteMode, canonical_dedup_paths, file_stat_tuple, process_single_file, run, run_stdin_str,
    };

    fn test_args(path: std::path::PathBuf, check: bool, diff: bool) -> FmtArgs {
        FmtArgs {
            paths: vec![path],
            check,
            diff,
            stdout: false,
            stdin: false,
            stdin_filepath: None,
            spec: None,
            grammar: None,
            scope: GitScopeArgs::default(),
            cleanups: CleanupArgs {
                no_cache: true,
                expand_smashed: false,
                sort_imports: false,
            },
        }
    }

    #[test]
    fn fmt_check_diff_write_and_source_corpus_exclusion_end_to_end() {
        let dir = tempdir().expect("create tempdir");
        fs::write(
            dir.path().join("hillclimb.toml"),
            "[spec]\nentry = \"spec/main.kayo\"\ndriver = \"source\"\n\n[[program]]\nid = \"p1\"\nfile = \"corpus/p1.kayo\"\n",
        )
        .expect("write hillclimb.toml");

        let spec_dir = dir.path().join("spec");
        let corpus_dir = dir.path().join("corpus");
        fs::create_dir_all(&spec_dir).expect("mkdir spec");
        fs::create_dir_all(&corpus_dir).expect("mkdir corpus");

        let spec_file = spec_dir.join("main.kayo");
        let corpus_file = corpus_dir.join("p1.kayo");
        let raw_spec = "pub   fn   add(x:Int,y:Int)->Int{x+y}\n";
        let raw_corpus = "test   keep_ws  {   1+2   }\n";
        fs::write(&spec_file, raw_spec).expect("write spec");
        fs::write(&corpus_file, raw_corpus).expect("write corpus");

        let (clean_diff, diff_out) =
            run(&test_args(dir.path().to_path_buf(), false, true), false).expect("fmt --diff runs");
        assert!(!clean_diff, "unformatted spec must fail --diff");
        assert!(diff_out.contains("--- a/"), "expected unified diff header:\n{diff_out}");
        assert!(diff_out.contains("+pub fn add(x: Int, y: Int) -> Int {"), "{diff_out}");
        assert_eq!(
            fs::read_to_string(&spec_file).expect("read spec"),
            raw_spec,
            "--diff must not modify files"
        );

        let (clean_before, check_out) =
            run(&test_args(dir.path().to_path_buf(), true, false), false).expect("fmt --check");
        assert!(!clean_before, "unformatted spec must fail --check");
        assert!(check_out.contains("skipped_source_corpus=1"), "{check_out}");

        let (clean_write, write_out) =
            run(&test_args(dir.path().to_path_buf(), false, false), false).expect("fmt write");
        assert!(clean_write, "fmt write must succeed: {write_out}");
        assert!(write_out.contains("formatted=1"), "{write_out}");
        assert!(write_out.contains("skipped_source_corpus=1"), "{write_out}");
        assert_eq!(
            fs::read_to_string(&corpus_file).expect("read corpus"),
            raw_corpus,
            "driver=\"source\" corpus file must remain untouched"
        );
        assert_eq!(
            fs::read_to_string(&spec_file).expect("read formatted spec"),
            "pub fn add(x: Int, y: Int) -> Int {\n    x + y\n}\n"
        );

        let (clean_after, after_out) =
            run(&test_args(dir.path().to_path_buf(), true, false), false)
                .expect("fmt --check after write");
        assert!(clean_after, "formatted tree must pass --check: {after_out}");
        assert!(after_out.contains("unchanged=1"), "{after_out}");
    }

    #[test]
    fn fmt_spec_supports_diff_directories_and_rejects_sort_imports() {
        let dir = tempdir().expect("create tempdir");
        let spec_file = dir.path().join("arith.kayo");
        fs::write(
            &spec_file,
            r#"
enum Expr { Lit(Int), Add(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar Arith: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
}
"#,
        )
        .expect("write spec");

        let sub = dir.path().join("programs");
        fs::create_dir_all(&sub).expect("mkdir");
        let ok_file = sub.join("good.arith");
        let bad_file = sub.join("bad.arith");
        fs::write(&ok_file, "1+2\n").expect("write good");
        fs::write(&bad_file, "1 + +\n").expect("write bad");

        // Directory target works under `--spec`!
        let args = FmtArgs {
            paths: vec![sub],
            check: false,
            diff: true,
            stdout: false,
            stdin: false,
            stdin_filepath: None,
            spec: Some(spec_file.clone()),
            grammar: None,
            scope: GitScopeArgs::default(),
            cleanups: CleanupArgs {
                no_cache: true,
                expand_smashed: false,
                sort_imports: false,
            },
        };
        let (clean, out) = run(&args, false).expect("spec --diff on directory");
        assert!(!clean);
        assert!(out.contains("+1 + 2"), "expected unified diff for good.arith:\n{out}");
        assert!(out.contains("errors=1"), "expected per-file error count:\n{out}");

        // `--sort-imports` with `--spec` errors clearly instead of silently doing nothing.
        let bad_sort = FmtArgs {
            spec: Some(spec_file),
            cleanups: CleanupArgs {
                sort_imports: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        assert!(run(&bad_sort, false).is_err());
    }

    #[test]
    fn fmt_hardening_clean_index_stdout_conflict_stdin_and_json_fix() {
        let bad = FmtArgs {
            stdout: true,
            check: true,
            ..FmtArgs::default()
        };
        assert!(run(&bad, false).is_err(), "--stdout + --check must error");

        // Dirty file with smashed-line lint: `--check --json` `fix` offsets must point into `src`!
        let dirty_crammed = "fn   f()  ->  S {\n    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n}\n";
        let stdin_args = FmtArgs {
            stdin: true,
            stdin_filepath: Some(std::path::PathBuf::from("virtual/demo.kayo")),
            check: true,
            ..FmtArgs::default()
        };
        let (clean, json_out) =
            run_stdin_str(FmtBackend::KayoLang, dirty_crammed, &stdin_args, true)
                .expect("stdin json");
        assert!(!clean, "dirty input must fail --check: {json_out}");
        let v: serde_json::Value = serde_json::from_str(&json_out).expect("valid json");
        let fix_start = usize::try_from(
            v["lints"][0]["lint"]["fix"]["start"]
                .as_u64()
                .expect("fix.start"),
        )
        .expect("fix.start fits usize");
        assert!(
            dirty_crammed[fix_start..].trim_start().starts_with("beta_field_two"),
            "fix.start={fix_start} must point into original dirty `src` (got {:?})",
            &dirty_crammed[fix_start..fix_start.saturating_add(30).min(dirty_crammed.len())]
        );

        // `--stdin --json` (non-check mode) returns `formatted_text` instead of dropping it!
        let write_stdin_args = FmtArgs {
            stdin: true,
            ..FmtArgs::default()
        };
        let (ok_w, w_json) =
            run_stdin_str(FmtBackend::KayoLang, "fn f()->Int{1}\n", &write_stdin_args, true)
                .expect("stdin write json");
        assert!(ok_w);
        let wv: serde_json::Value = serde_json::from_str(&w_json).expect("valid json");
        assert_eq!(
            wv["formatted_text"].as_str(),
            Some("fn f() -> Int {\n    1\n}\n")
        );

        // Single-file stat+BLAKE3 clean index hits on warm check and supports reload-merge.
        let dir = tempdir().expect("tempdir");
        let file = dir.path().join("clean.kayo");
        let canon_src = "fn id(x: Int) -> Int {\n    x\n}\n";
        fs::write(&file, canon_src).expect("write clean.kayo");
        let cache_dir = dir.path().join("cache");
        let policy = kayo_dsl::lang::fmt::fmt_policy_blake3();

        let store1 = CleanIndexStore::open(&cache_dir, "tc-v1".to_owned());
        let ctx1 = FmtRunCtx {
            backend: FmtBackend::KayoLang,
            mode: FmtExecMode {
                write: WriteMode::Check,
                expand_smashed: false,
                sort_imports: false,
            },
            index: Some(&store1),
            policy_hash: policy,
        };
        let df = super::DiscoveredFile {
            canonical: fs::canonicalize(&file).unwrap_or_else(|_| file.clone()),
            stat: file_stat_tuple(&file),
            display: file.clone(),
        };
        let out1 = process_single_file(&df, ctx1);
        assert!(matches!(
            out1,
            super::FileOutcome::Unchanged { cas_hit: false, .. }
        ));
        store1.flush();

        let store2 = CleanIndexStore::open(&cache_dir, "tc-v1".to_owned());
        let canon = fs::canonicalize(&file).expect("canon");
        let stat = file_stat_tuple(&canon);
        assert!(
            store2.lookup_by_stat(policy, &canon, stat).is_some(),
            "warm clean index must hit on unchanged stat"
        );

        let deduped = canonical_dedup_paths(vec![file.clone(), dir.path().join("./clean.kayo")]);
        assert_eq!(deduped.len(), 1);
    }

    #[test]
    fn fmt_polyglot_kayo_toml_and_grammar_flag() {
        let dir = tempdir().expect("tempdir");
        fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"poly\"\nentry = \"spec.kayo\"\n\n[[grammar]]\nname = \"MiniA\"\nextensions = [\"minia\"]\n",
        )
        .expect("write kayo.toml");
        let spec_file = dir.path().join("spec.kayo");
        fs::write(
            &spec_file,
            r#"
enum Expr { Lit(Int), Add(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar MiniA: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
}
grammar MiniB: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
}
"#,
        )
        .expect("write spec");
        let dsl_file = dir.path().join("sample.minia");
        fs::write(&dsl_file, "1+2\n").expect("write minia");

        // 1. Zero-flag polyglot `kayo fmt` discovers `kayo.toml` `[[grammar]]` and formats `.minia`!
        let poly_args = FmtArgs {
            paths: vec![dir.path().to_path_buf()],
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        let (ok, out) = run(&poly_args, false).expect("polyglot fmt");
        assert!(ok, "polyglot fmt failed: {out}");
        assert_eq!(fs::read_to_string(&dsl_file).expect("read"), "1 + 2\n");

        // 2. Multi-grammar `--spec` without `--grammar` errors clearly listing available grammars;
        //    passing `--grammar MiniB` succeeds!
        let ambig = FmtArgs {
            paths: vec![dsl_file.clone()],
            spec: Some(spec_file.clone()),
            check: true,
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        let err = run(&ambig, false).expect_err("ambiguous multi-grammar must error");
        assert!(err.to_string().contains("MiniA") && err.to_string().contains("MiniB"));

        let explicit = FmtArgs {
            grammar: Some("MiniB".to_owned()),
            ..ambig
        };
        let (ok2, _) = run(&explicit, false).expect("explicit --grammar MiniB");
        assert!(ok2);
    }

    #[test]
    fn fmt29_workspace_router_lazy_stdin_sort_imports_multi_manifest_and_json_locs() {
        let root = tempdir().expect("tempdir");

        // Workspace A: `.minia` grammar + `.kayo` file with unsorted imports.
        let dir_a = root.path().join("ws_a");
        fs::create_dir_all(&dir_a).expect("mkdir ws_a");
        fs::write(
            dir_a.join("kayo.toml"),
            "[package]\nname = \"a\"\nentry = \"spec.kayo\"\n\n[[grammar]]\nname = \"MiniA\"\nextensions = [\"minia\"]\n",
        )
        .expect("write a kayo.toml");
        fs::write(
            dir_a.join("spec.kayo"),
            "enum E { Lit(Int), Add(E, E) }\ntokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Num: Int = \"[0-9]+\", }\ngrammar MiniA: L <-> E {\n    Num(n) <-> E::Lit(n);\n    a \"+\" b <-> E::Add(a, b);\n}\n",
        )
        .expect("write a spec");
        let a_dsl = dir_a.join("prog.minia");
        fs::write(&a_dsl, "1+2\n").expect("write prog.minia");
        let a_kayo = dir_a.join("imports.kayo");
        fs::write(&a_kayo, "import z_mod;\nimport a_mod;\nfn f() -> Int { 1 }\n")
            .expect("write imports.kayo");

        // Workspace B: distinct `kayo.toml` for `.minib`!
        let dir_b = root.path().join("ws_b");
        fs::create_dir_all(&dir_b).expect("mkdir ws_b");
        fs::write(
            dir_b.join("kayo.toml"),
            "[package]\nname = \"b\"\nentry = \"spec.kayo\"\n\n[[grammar]]\nname = \"MiniB\"\nextensions = [\"minib\"]\n",
        )
        .expect("write b kayo.toml");
        fs::write(
            dir_b.join("spec.kayo"),
            "enum E { Lit(Int), Mul(E, E) }\ntokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Num: Int = \"[0-9]+\", }\ngrammar MiniB: L <-> E {\n    Num(n) <-> E::Lit(n);\n    a \"*\" b <-> E::Mul(a, b);\n}\n",
        )
        .expect("write b spec");
        let b_dsl = dir_b.join("prog.minib");
        fs::write(&b_dsl, "3*4\n").expect("write prog.minib");

        // 1. Multi-manifest + `--sort-imports` in ONE invocation: sorts `.kayo` imports AND
        //    formats BOTH `.minia` (ws_a) and `.minib` (ws_b) without erroring on DSL files!
        let multi_args = FmtArgs {
            paths: vec![dir_a.clone(), dir_b.clone()],
            cleanups: CleanupArgs {
                no_cache: true,
                expand_smashed: false,
                sort_imports: true,
            },
            ..FmtArgs::default()
        };
        let (ok, out) = run(&multi_args, false).expect("multi-manifest --sort-imports");
        assert!(ok, "multi-manifest failed:\n{out}");
        assert_eq!(fs::read_to_string(&a_dsl).expect("read a"), "1 + 2\n");
        assert_eq!(fs::read_to_string(&b_dsl).expect("read b"), "3 * 4\n");
        let sorted_kayo = fs::read_to_string(&a_kayo).expect("read imports.kayo");
        assert!(
            sorted_kayo.starts_with("import a_mod;\nimport z_mod;\n"),
            "expected sorted imports in polyglot run, got:\n{sorted_kayo}"
        );

        // 2. `--stdin --stdin-filepath` resolves nearest `kayo.toml` `[[grammar]]`!
        let stdin_args = FmtArgs {
            stdin: true,
            stdin_filepath: Some(dir_a.join("virtual.minia")),
            ..FmtArgs::default()
        };
        let router = super::WorkspaceRouter::for_args(&stdin_args).expect("router");
        let resolved = router
            .resolve_for_path(stdin_args.stdin_filepath.as_deref())
            .expect("resolve minia");
        let (ok_in, fmt_in) =
            run_stdin_str(resolved.as_backend(), "7+8\n", &stdin_args, false).expect("stdin minia");
        assert!(ok_in);
        assert_eq!(fmt_in, "7 + 8\n");
    }

    #[test]
    fn fmt29_workspace_router_lazy_load_and_json_error_locs() {
        let root = tempdir().expect("tempdir");

        // 3. Lazy loading proof: a broken `kayo.toml` spec NEVER triggers when formatting `.kayo`!
        let dir_c = root.path().join("ws_c");
        fs::create_dir_all(&dir_c).expect("mkdir ws_c");
        fs::write(
            dir_c.join("kayo.toml"),
            "[package]\nname = \"broken\"\nentry = \"missing_spec.kayo\"\n\n[[grammar]]\nname = \"Never\"\nextensions = [\"never\"]\n",
        )
        .expect("write broken kayo.toml");
        let c_kayo = dir_c.join("only.kayo");
        fs::write(&c_kayo, "fn ok()->Int{1}\n").expect("write only.kayo");
        let lazy_args = FmtArgs {
            paths: vec![c_kayo.clone()],
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        let (ok_lazy, out_lazy) = run(&lazy_args, false).expect("lazy .kayo must not load spec");
        assert!(ok_lazy, "lazy .kayo failed: {out_lazy}");
        assert_eq!(
            fs::read_to_string(&c_kayo).expect("read only.kayo"),
            "fn ok() -> Int {\n    1\n}\n"
        );

        // 4. Structured `line` / `col` on `FmtFileError` in `--check --json`!
        let bad_kayo = dir_c.join("bad.kayo");
        fs::write(&bad_kayo, "fn ok() -> Int {\n    1 + +\n}\n").expect("write bad.kayo");
        let err_args = FmtArgs {
            paths: vec![bad_kayo],
            check: true,
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        let (ok_err, err_json) = run(&err_args, true).expect("json error report");
        assert!(!ok_err);
        let ev: serde_json::Value = serde_json::from_str(&err_json).expect("valid json");
        assert_eq!(ev["errors"][0]["line"].as_u64(), Some(2));
        assert!(
            ev["errors"][0]["col"].as_u64().is_some_and(|c| c >= 1),
            "expected positive col in FmtFileError:\n{err_json}"
        );
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "covers all 12 FMT-30a CLI failure modes, cache recovery, racily-clean, and --expand-smashed combinations")]
    fn fmt30a_cli_failure_modes_cache_recovery_racily_clean_and_expand_smashed() {
        let root = tempdir().expect("tempdir");

        // 1. `--grammar` without `--spec` errors.
        let grammar_no_spec = FmtArgs {
            grammar: Some("MiniA".to_owned()),
            ..FmtArgs::default()
        };
        assert!(run(&grammar_no_spec, false).is_err());

        // 2. 0-grammar `--spec` errors.
        let no_gram_spec = root.path().join("no_grammar.kayo");
        fs::write(&no_gram_spec, "fn f() -> Int { 1 }\n").expect("write no_grammar");
        let target_file = root.path().join("t.txt");
        fs::write(&target_file, "1\n").expect("write target");
        let zero_gram = FmtArgs {
            spec: Some(no_gram_spec),
            paths: vec![target_file.clone()],
            ..FmtArgs::default()
        };
        assert!(run(&zero_gram, false).is_err());

        // 3. Unknown `--grammar` errors.
        let one_gram_spec = root.path().join("one_grammar.kayo");
        fs::write(
            &one_gram_spec,
            "enum E { Lit(Int), Add(E, E) }\ntokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Num: Int = \"[0-9]+\", }\ngrammar Mini: L <-> E {\n    Num(n) <-> E::Lit(n);\n    a \"+\" b <-> E::Add(a, b);\n}\n",
        )
        .expect("write one_grammar");
        let bad_gram = FmtArgs {
            spec: Some(one_gram_spec.clone()),
            grammar: Some("DoesNotExist".to_owned()),
            paths: vec![target_file.clone()],
            ..FmtArgs::default()
        };
        assert!(run(&bad_gram, false).is_err());

        // 4. `--stdout` with a directory or `--diff` errors.
        let stdout_dir = FmtArgs {
            stdout: true,
            paths: vec![root.path().to_path_buf()],
            ..FmtArgs::default()
        };
        assert!(run(&stdout_dir, false).is_err());
        let stdout_diff = FmtArgs {
            stdout: true,
            diff: true,
            paths: vec![target_file.clone()],
            ..FmtArgs::default()
        };
        assert!(run(&stdout_diff, false).is_err());

        // 5. `--stdin` with `--staged` or `--changed` errors.
        let stdin_staged = FmtArgs {
            stdin: true,
            scope: GitScopeArgs {
                staged: true,
                ..GitScopeArgs::default()
            },
            ..FmtArgs::default()
        };
        assert!(run(&stdin_staged, false).is_err());

        // 6. `--spec` with `--staged` without explicit path filter errors!
        let spec_staged = FmtArgs {
            spec: Some(one_gram_spec.clone()),
            scope: GitScopeArgs {
                staged: true,
                ..GitScopeArgs::default()
            },
            ..FmtArgs::default()
        };
        assert!(run(&spec_staged, false).is_err());

        // 7. Non-UTF-8 `.kayo` file reports an error cleanly instead of panicking.
        let bad_utf8 = root.path().join("bad_utf8.kayo");
        fs::write(&bad_utf8, [0xff_u8, 0xfe_u8, 0xfd_u8]).expect("write bad utf8");
        let (ok_utf8, json_utf8) = run(
            &FmtArgs {
                paths: vec![bad_utf8],
                check: true,
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            true,
        )
        .expect("non-utf8 returns report");
        assert!(!ok_utf8);
        let uv: serde_json::Value = serde_json::from_str(&json_utf8).expect("valid json");
        assert_eq!(uv["errors"].as_array().map(Vec::len), Some(1));

        // 8. Broken lazy `kayo.toml` errors ONLY when formatting a file with its matching extension.
        let broken_dir = root.path().join("broken_ws");
        fs::create_dir_all(&broken_dir).expect("mkdir broken_ws");
        fs::write(
            broken_dir.join("kayo.toml"),
            "[package]\nname = \"b\"\nentry = \"missing.kayo\"\n\n[[grammar]]\nname = \"G\"\nextensions = [\"brk\"]\n",
        )
        .expect("write broken kayo.toml");
        let brk_file = broken_dir.join("demo.brk");
        fs::write(&brk_file, "1+2\n").expect("write demo.brk");
        let (ok_brk, json_brk) = run(
            &FmtArgs {
                paths: vec![brk_file],
                check: true,
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            true,
        )
        .expect("broken lazy manifest reports file error");
        assert!(!ok_brk);
        let bv: serde_json::Value = serde_json::from_str(&json_brk).expect("valid json");
        assert_eq!(bv["errors"].as_array().map(Vec::len), Some(1));

        // 9. Corrupt `fmt_clean_index_v2.json` recovers cleanly (empty index, no crash).
        let cache_dir = root.path().join("corrupt_cache");
        fs::create_dir_all(&cache_dir).expect("mkdir cache");
        fs::write(cache_dir.join(super::CLEAN_INDEX_FILENAME), b"{not valid json!!!")
            .expect("write corrupt index");
        let recovered = CleanIndexStore::open(&cache_dir, "tc-v1".to_owned());
        assert!(recovered.entries.is_empty());

        // 10. Racily-clean guard: if entry mtime >= index_mtime, `lookup_by_stat` returns `None`
        //     (forcing BLAKE3 verification instead of trusting mtime).
        let racy_file = root.path().join("racy.kayo");
        fs::write(&racy_file, "fn f() -> Int {\n    1\n}\n").expect("write racy");
        let canon = fs::canonicalize(&racy_file).expect("canon");
        let stat = file_stat_tuple(&canon);
        let policy = kayo_dsl::lang::fmt::fmt_policy_blake3();
        let store_racy = CleanIndexStore::open(&cache_dir, "tc-v1".to_owned());
        store_racy.record_clean(
            policy,
            &canon,
            b"fn f() -> Int {\n    1\n}\n",
            None,
            &[],
            stat,
        );
        store_racy.flush();
        let mut reopened = CleanIndexStore::open(&cache_dir, "tc-v1".to_owned());
        // Simulate file mtime == index_mtime (same-second write): stat shortcut must decline.
        reopened.index_mtime = stat.map(|s| (s.mtime_secs, s.mtime_nanos));
        assert!(
            reopened.lookup_by_stat(policy, &canon, stat).is_none(),
            "racily-clean mtime >= index_mtime must fall back to BLAKE3"
        );

        // 11. Lexical `..` normalization in `nearest_lazy_manifest` for non-existent `--stdin-filepath`.
        let sub_virtual = broken_dir.join("nested/../virtual_nonexistent.brk");
        let router = super::WorkspaceRouter::for_args(&FmtArgs {
            stdin: true,
            stdin_filepath: Some(sub_virtual.clone()),
            ..FmtArgs::default()
        })
        .expect("router");
        assert!(
            router.nearest_lazy_manifest(&sub_virtual).is_some(),
            "lexical normalization must locate parent kayo.toml for non-existent path with `..`"
        );

        // 12. `--expand-smashed` works cleanly with `--check`, `--diff`, `--json`, and `--spec`.
        let smashed_file = root.path().join("smashed.kayo");
        fs::write(
            &smashed_file,
            "fn f() -> List<Int> {\n    [1000000000000000000, 2000000000000000000, 3000000000000000000, 4000000000000000000, 5000000000000000000, 6000000000000000000, 7000000000000000000]\n}\n",
        )
        .expect("write smashed");
        let (expand_check_ok, json_ec) = run(
            &FmtArgs {
                paths: vec![smashed_file.clone()],
                check: true,
                cleanups: CleanupArgs {
                    expand_smashed: true,
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            true,
        )
        .expect("--expand-smashed --check --json");
        assert!(
            !expand_check_ok,
            "smashed file must need change under --expand-smashed --check"
        );
        let ecv: serde_json::Value = serde_json::from_str(&json_ec).expect("valid json");
        assert_eq!(ecv["would_change"].as_array().map(Vec::len), Some(1));

        let (expand_diff_ok, diff_out) = run(
            &FmtArgs {
                paths: vec![smashed_file],
                diff: true,
                cleanups: CleanupArgs {
                    expand_smashed: true,
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("--expand-smashed --diff");
        assert!(!expand_diff_ok);
        assert!(diff_out.contains("+++ b/"), "expected unified diff:\n{diff_out}");

        let dsl_smashed = root.path().join("smashed.mini");
        fs::write(&dsl_smashed, "1+2\n").expect("write smashed.mini");
        let (expand_spec_ok, _) = run(
            &FmtArgs {
                spec: Some(one_gram_spec),
                paths: vec![dsl_smashed],
                check: true,
                cleanups: CleanupArgs {
                    expand_smashed: true,
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("--expand-smashed --spec --check");
        assert!(!expand_spec_ok);
    }

    #[test]
    fn clean_index_fail_closed_exe_stat_persist_and_dangling_symlink() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let cache_dir = tmp.path().join("cas");
        let sample = tmp.path().join("clean.kayo");
        fs::write(&sample, "fn ok() -> Int {\n    1\n}\n").expect("write sample");
        let canon = fs::canonicalize(&sample).expect("canon");
        let stat = file_stat_tuple(&canon);
        let policy = kayo_dsl::lang::fmt::fmt_policy_blake3();

        // 1. Fail-closed `lookup_by_stat` when `index_mtime` is `None`.
        let store = CleanIndexStore::open(&cache_dir, "tc-test".to_owned());
        store.record_clean(policy, &canon, b"fn ok() -> Int {\n    1\n}\n", None, &[], stat);
        store.flush();
        let mut reopened = CleanIndexStore::open(&cache_dir, "tc-test".to_owned());
        reopened.index_mtime = None;
        assert!(
            reopened.lookup_by_stat(policy, &canon, stat).is_none(),
            "lookup_by_stat must fail closed when index_mtime is unknown"
        );

        // 2. `exe_stat_dirty` persists updated `exe_stat` on `flush()` even on a clean tree.
        let mut store_stat = CleanIndexStore::open(&cache_dir, "tc-test".to_owned());
        let expected_stat = kayo_cas_core::ExeStat {
            dev: 1,
            ino: 2,
            mtime_secs: 3,
            mtime_nanos: 4,
            ctime_secs: 5,
            ctime_nanos: 6,
            len: 7,
        };
        store_stat.exe_stat = Some(expected_stat);
        store_stat.exe_stat_dirty = true;
        store_stat.flush();
        let persisted = CleanIndexStore::open(&cache_dir, "tc-test".to_owned());
        assert_eq!(persisted.exe_stat, Some(expected_stat));

        // 3. Directory walk skips dangling symlinks cleanly without failing.
        #[cfg(unix)]
        {
            let dir = tmp.path().join("walk_dir");
            fs::create_dir_all(&dir).expect("mkdir");
            fs::write(dir.join("real.kayo"), "fn a() -> Int {\n    1\n}\n").expect("write real");
            std::os::unix::fs::symlink(dir.join("missing.kayo"), dir.join("dangling.kayo"))
                .expect("symlink");
            let router = super::WorkspaceRouter::for_args(&FmtArgs::default()).expect("router");
            let (active, _) =
                super::discover_active_files(&router, &[dir], &FmtArgs::default(), None)
                    .expect("discover must skip dangling symlink");
            assert_eq!(active.len(), 1);
            assert!(active[0].display.ends_with("real.kayo"));
        }

        // 4. Same `(mtime, len)` with different `(ino, ctime)` (e.g. `mv b.kayo a.kayo`) must MISS `lookup_by_stat`!
        let mut reopened_ino = CleanIndexStore::open(&cache_dir, "tc-test".to_owned());
        reopened_ino.index_mtime = stat.map(|s| (s.mtime_secs + 10, s.mtime_nanos));
        let mut swapped_stat = stat.expect("stat");
        swapped_stat.ino = swapped_stat.ino.wrapping_add(1);
        assert!(
            reopened_ino
                .lookup_by_stat(policy, &canon, Some(swapped_stat))
                .is_none(),
            "file replacement with identical (mtime, len) but different inode must fail closed"
        );
    }

    #[test]
    fn manifest_exclusion_cache_racily_clean_and_symlink_corpus() {
        let tmp = tempfile::tempdir().expect("tempdir");
        // 5. Persisted `hillclimb.toml` exclusion cache + recursive nested `project` dir exclusion.
        let hc_dir = tmp.path().join("hc_cached");
        fs::create_dir_all(hc_dir.join("corpus/pkg/sub")).expect("mkdir pkg");
        fs::create_dir_all(hc_dir.join("spec")).expect("mkdir spec");
        fs::write(
            hc_dir.join("hillclimb.toml"),
            "[spec]\nentry = \"spec/main.kayo\"\ndriver = \"source\"\n\n[[program]]\nid = \"p1\"\nproject = \"corpus/pkg/kayo.toml\"\n",
        )
        .expect("write hillclimb.toml");
        fs::write(
            hc_dir.join("corpus/pkg/kayo.toml"),
            "[package]\nname = \"p1\"\nentry = \"main.kayo\"\n",
        )
        .expect("write pkg kayo.toml");
        fs::write(hc_dir.join("corpus/pkg/sub/nested.kayo"), "fn x()->Int{1}\n").expect("write nested");
        fs::write(hc_dir.join("spec/main.kayo"), "fn main() -> Int {\n    1\n}\n").expect("write spec");
        let router_hc = super::WorkspaceRouter::for_args(&FmtArgs::default()).expect("router");
        let hc_cache_dir = tmp.path().join("hc_cas");
        let store_hc = CleanIndexStore::open(&hc_cache_dir, "tc-hc".to_owned());
        let (active_hc, skipped_hc) = super::discover_active_files(
            &router_hc,
            std::slice::from_ref(&hc_dir),
            &FmtArgs::default(),
            Some(&store_hc),
        )
        .expect("discover with exclusion cache");
        assert_eq!(skipped_hc, 1, "nested project subdir file must be excluded");
        assert_eq!(active_hc.len(), 1);
        assert!(active_hc[0].display.ends_with("spec/main.kayo"));
        store_hc.flush();
        let persisted_hc = CleanIndexStore::open(&hc_cache_dir, "tc-hc".to_owned());
        assert_eq!(
            persisted_hc.manifest_exclusions.len(),
            1,
            "manifest exclusions must persist in clean index"
        );

        // 6. Racily-clean manifest guard: `lookup_manifest_exclusion` fails closed when
        //    manifest `mtime >= index_mtime`.
        let hc_manifest = fs::canonicalize(hc_dir.join("hillclimb.toml")).expect("canon hc");
        let hc_stat = super::FileStat::from_path(&hc_manifest).expect("hc stat");
        let mut racy_hc = CleanIndexStore::open(&hc_cache_dir, "tc-hc".to_owned());
        racy_hc.index_mtime = Some((hc_stat.mtime_secs, hc_stat.mtime_nanos));
        assert!(
            racy_hc.lookup_manifest_exclusion(&hc_manifest).is_none(),
            "racily-clean hillclimb.toml (mtime >= index_mtime) must decline cached exclusions"
        );
        racy_hc.index_mtime = Some((hc_stat.mtime_secs + 10, hc_stat.mtime_nanos));
        assert!(
            racy_hc.lookup_manifest_exclusion(&hc_manifest).is_some(),
            "older hillclimb.toml (mtime < index_mtime) must hit cached exclusions"
        );

        // 7. Symlinked relative corpus file (`corpus/link.kayo -> real.kayo`) must be excluded!
        #[cfg(unix)]
        {
            let sym_dir = tmp.path().join("hc_symlink_corpus");
            fs::create_dir_all(sym_dir.join("corpus")).expect("mkdir corpus");
            fs::create_dir_all(sym_dir.join("spec")).expect("mkdir spec");
            fs::write(sym_dir.join("corpus/real.kayo"), "fn x()->Int{1}\n").expect("write real");
            std::os::unix::fs::symlink(
                sym_dir.join("corpus/real.kayo"),
                sym_dir.join("corpus/link.kayo"),
            )
            .expect("symlink");
            fs::write(sym_dir.join("spec/main.kayo"), "fn main() -> Int {\n    1\n}\n")
                .expect("write spec");
            fs::write(
                sym_dir.join("hillclimb.toml"),
                "[spec]\nentry = \"spec/main.kayo\"\ndriver = \"source\"\n\n[[program]]\nid = \"s1\"\nfile = \"corpus/link.kayo\"\n",
            )
            .expect("write hillclimb.toml");
            let router_sym = super::WorkspaceRouter::for_args(&FmtArgs::default()).expect("router");
            let (active_sym, skipped_sym) = super::discover_active_files(
                &router_sym,
                std::slice::from_ref(&sym_dir),
                &FmtArgs::default(),
                None,
            )
            .expect("discover symlink corpus");
            assert_eq!(skipped_sym, 1, "symlinked relative corpus file must be excluded");
            assert_eq!(active_sym.len(), 1);
            assert!(active_sym[0].display.ends_with("spec/main.kayo"));
        }
    }
}
