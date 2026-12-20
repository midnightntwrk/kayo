//! `kayo fmt` command: deterministic, self-checking CST-native formatter for `.kayo` files and
//! user-defined `grammar` DSLs (`FMT-21`/`FMT-22`/`FMT-26`).

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::UNIX_EPOCH;

use clap::Args;
use kayo_check::atomic_write;
use kayo_dsl::lang::audit::review::unified_diff;
use kayo_dsl::lang::cache::ToolchainId;
use kayo_dsl::lang::core_ir::CoreGrammar;
use kayo_dsl::lang::cst::{
    expand_grammar_smashed_lines, format_grammar_source_with_lints, lint_grammar_smashed_lines,
};
use kayo_dsl::lang::fmt::{
    SmashedLineLint, SourceCorpusExclusionCache, expand_smashed_lines, fmt_policy_blake3,
    format_source_with_lints, lint_kayo_smashed_lines, parse_kayo_cst, sort_imports,
};
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::cache_adapter::default_user_cas_dir;

const CLEAN_INDEX_VERSION: u32 = 2;
const CLEAN_INDEX_FILENAME: &str = "fmt_clean_index_v2.json";
const CLEAN_INDEX_LOCK_FILENAME: &str = "fmt_clean_index_v2.lock";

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
    /// Disable local stat+BLAKE3 `O(1)` `--check` memoization (`FMT-22`).
    #[arg(long)]
    pub no_cache: bool,
    /// Opt-in compiler-verified cleanup: auto-expand `smashed-line` lists (`FMT-8`).
    #[arg(long)]
    pub expand_smashed: bool,
    /// Opt-in compiler-verified cleanup: sort contiguous top-level `import` blocks (`FMT-8`).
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
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations (`FMT-28a`).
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
}

/// Single-file stat+BLAKE3 clean index (`FMT-22`/`FMT-26`):
/// - Git-style racily-clean guard (`entry.mtime >= index_mtime` falls back to BLAKE3).
/// - Post-open `fstat` avoids pre-read stat TOCTOU.
/// - Exclusive lockfile + reload-and-merge on `flush()` prevents concurrent writers clobbering.
#[derive(Debug, Clone, Serialize, Deserialize)]
struct CleanIndexFile {
    version: u32,
    toolchain_hash: String,
    entries: BTreeMap<String, CleanIndexEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct CleanIndexEntry {
    mtime_secs: u64,
    mtime_nanos: u32,
    len: u64,
    content_blake3: String,
    lints: Vec<SmashedLineLint>,
}

struct CleanIndexStore {
    path: PathBuf,
    lock_path: PathBuf,
    toolchain_hash: String,
    index_mtime: Option<(u64, u32)>,
    entries: BTreeMap<String, CleanIndexEntry>,
    updates: Mutex<Vec<(String, CleanIndexEntry)>>,
}

impl CleanIndexStore {
    fn open(dir: &Path, toolchain_hash: String) -> Self {
        let path = dir.join(CLEAN_INDEX_FILENAME);
        let lock_path = dir.join(CLEAN_INDEX_LOCK_FILENAME);
        let index_mtime = fs::metadata(&path)
            .ok()
            .and_then(|m| m.modified().ok())
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| (d.as_secs(), d.subsec_nanos()));
        let entries = fs::read(&path)
            .ok()
            .and_then(|bytes| serde_json::from_slice::<CleanIndexFile>(&bytes).ok())
            .filter(|f| f.version == CLEAN_INDEX_VERSION && f.toolchain_hash == toolchain_hash)
            .map_or_else(BTreeMap::new, |f| f.entries);
        Self {
            path,
            lock_path,
            toolchain_hash,
            index_mtime,
            entries,
            updates: Mutex::new(Vec::new()),
        }
    }

    fn key(policy_hash: &str, canonical_path: &Path) -> String {
        format!("{policy_hash}\0{}", canonical_path.display())
    }

    /// Zero-read warm stat lookup with Git-style racily-clean guard: returns cached lints only if
    /// `(mtime, len)` matches AND the file's mtime is strictly older than the index file itself
    /// (otherwise falls through to BLAKE3 verification).
    fn lookup_by_stat(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        stat: Option<(u64, u32, u64)>,
    ) -> Option<Vec<SmashedLineLint>> {
        let (ms, mn, len) = stat?;
        if let Some(im) = self.index_mtime
            && (ms, mn) >= im
        {
            return None;
        }
        let key = Self::key(policy_hash, canonical_path);
        let entry = self.entries.get(&key)?;
        if entry.mtime_secs == ms && entry.mtime_nanos == mn && entry.len == len {
            Some(entry.lints.clone())
        } else {
            None
        }
    }

    /// Fallback BLAKE3 content match when mtime changed (or racily clean) without changing bytes.
    fn lookup_by_blake3(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        content_hash: &str,
        stat: Option<(u64, u32, u64)>,
    ) -> Option<Vec<SmashedLineLint>> {
        let key = Self::key(policy_hash, canonical_path);
        let entry = self.entries.get(&key)?;
        if entry.content_blake3 == content_hash {
            if let Some((ms, mn, len)) = stat {
                self.record_entry(
                    key,
                    CleanIndexEntry {
                        mtime_secs: ms,
                        mtime_nanos: mn,
                        len,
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
        lints: &[SmashedLineLint],
        stat: Option<(u64, u32, u64)>,
    ) {
        let Some((ms, mn, len)) = stat else {
            return;
        };
        let key = Self::key(policy_hash, canonical_path);
        let entry = CleanIndexEntry {
            mtime_secs: ms,
            mtime_nanos: mn,
            len,
            content_blake3: blake3::hash(canonical_bytes).to_hex().to_string(),
            lints: lints.to_vec(),
        };
        self.record_entry(key, entry);
    }

    fn record_entry(&self, key: String, entry: CleanIndexEntry) {
        if let Ok(mut guard) = self.updates.lock() {
            guard.push((key, entry));
        }
    }

    /// Persists recorded updates under an exclusive advisory lock, reloading and merging any
    /// concurrent process's updates before atomically replacing the index file.
    fn flush(self) {
        let pending = self.updates.into_inner().unwrap_or_default();
        if pending.is_empty() {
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
        let mut merged = fs::read(&self.path)
            .ok()
            .and_then(|bytes| serde_json::from_slice::<CleanIndexFile>(&bytes).ok())
            .filter(|f| {
                f.version == CLEAN_INDEX_VERSION && f.toolchain_hash == self.toolchain_hash
            })
            .map_or(self.entries, |f| f.entries);

        let mut changed = false;
        for (k, v) in pending {
            if merged.get(&k) != Some(&v) {
                merged.insert(k, v);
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
            let file = CleanIndexFile {
                version: CLEAN_INDEX_VERSION,
                toolchain_hash: self.toolchain_hash,
                entries: merged,
            };
            if let Ok(bytes) = serde_json::to_vec(&file) {
                let _ = atomic_write(&self.path, &bytes);
            }
        }
        if locked && let Some(f) = lock_file {
            let _ = f.unlock();
        }
    }
}

type FileStatTuple = (u64, u32, u64);

fn stat_tuple_from_meta(meta: &fs::Metadata) -> Option<FileStatTuple> {
    let mtime = meta.modified().ok()?.duration_since(UNIX_EPOCH).ok()?;
    Some((mtime.as_secs(), mtime.subsec_nanos(), meta.len()))
}

fn file_stat_tuple(path: &Path) -> Option<FileStatTuple> {
    stat_tuple_from_meta(&fs::metadata(path).ok()?)
}

fn read_file_with_fstat(path: &Path) -> Result<(String, Option<FileStatTuple>), std::io::Error> {
    let mut f = fs::File::open(path)?;
    let stat = f.metadata().ok().and_then(|m| stat_tuple_from_meta(&m));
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
    fn policy_hash(self) -> String {
        match self {
            Self::KayoLang => fmt_policy_blake3().to_owned(),
            Self::Generic(g) => g.fmt_policy_blake3(),
        }
    }

    fn apply_cleanups(
        self,
        src: &str,
        mode: FmtExecMode,
    ) -> Result<Cow<'_, str>, String> {
        let mut working = Cow::Borrowed(src);
        if mode.sort_imports {
            match self {
                Self::KayoLang => {
                    working = Cow::Owned(sort_imports(&working).map_err(|e| e.to_string())?.0);
                }
                Self::Generic(_) => {
                    return Err(
                        "`--sort-imports` is only supported for `.kayo` files (not `--spec`)"
                            .to_owned(),
                    );
                }
            }
        }
        if mode.expand_smashed {
            working = match self {
                Self::KayoLang => {
                    Cow::Owned(expand_smashed_lines(&working).map_err(|e| e.to_string())?.0)
                }
                Self::Generic(g) => Cow::Owned(expand_grammar_smashed_lines(g, &working)?.0),
            };
        }
        Ok(working)
    }

    fn format_with_lints(self, src: &str) -> Result<(String, Vec<SmashedLineLint>), String> {
        match self {
            Self::KayoLang => format_source_with_lints(src)
                .map(|d| (d.formatted, d.lints))
                .map_err(|e| e.to_string()),
            Self::Generic(g) => {
                format_grammar_source_with_lints(g, src).map(|d| (d.formatted, d.lints))
            }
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
    Error(String),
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
        if self.spec.is_some() && self.cleanups.sort_imports {
            return Err(CliError::InvalidArgument(
                "`--sort-imports` is only supported for `.kayo` files (not `--spec`)".to_owned(),
            ));
        }
        Ok(())
    }
}

/// Executes `kayo fmt` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid CLI arguments, I/O errors, or JSON serialization failure.
pub fn run(args: &FmtArgs, json_output: bool) -> Result<(bool, String), CliError> {
    args.validate_flags()?;

    if let Some(spec_path) = &args.spec {
        let core = load_spec_core(spec_path)?;
        let grammar = select_grammar(&core, args.grammar.as_deref(), spec_path)?;
        return run_with_backend(FmtBackend::Generic(grammar), args, json_output);
    }

    if args.grammar.is_some() {
        return Err(CliError::InvalidArgument(
            "`--grammar <Name>` requires `--spec <spec>`".to_owned(),
        ));
    }

    if args.stdin {
        let mut buf = String::new();
        std::io::stdin().read_to_string(&mut buf)?;
        return run_stdin_str(FmtBackend::KayoLang, &buf, args, json_output);
    }

    let inputs = resolve_inputs(FmtBackend::KayoLang, args)?;

    // Zero-flag polyglot `kayo.toml` `[[grammar]]` auto-discovery (`FMT-28a`).
    if let Some(poly) = discover_polyglot_router(&inputs)? {
        if args.stdout {
            if inputs.len() != 1 || !inputs[0].is_file() {
                return Err(CliError::InvalidArgument(
                    "`kayo fmt --stdout` requires exactly one target file path".to_owned(),
                ));
            }
            let backend = poly.backend_for(&inputs[0]);
            return run_stdout(backend, &inputs, args);
        }
        return run_polyglot(&poly, &inputs, args, json_output);
    }

    if args.stdout {
        return run_stdout(FmtBackend::KayoLang, &inputs, args);
    }
    run_with_backend(FmtBackend::KayoLang, args, json_output)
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

struct PolyglotRouter {
    core: Box<kayo_dsl::lang::core_ir::CoreProgram>,
    /// Lowercase extension (without `.`) -> index into `core.grammars`.
    ext_to_grammar: BTreeMap<String, usize>,
}

impl PolyglotRouter {
    fn backend_for(&self, path: &Path) -> FmtBackend<'_> {
        let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
            return FmtBackend::KayoLang;
        };
        let lower = ext.to_ascii_lowercase();
        if let Some(&idx) = self.ext_to_grammar.get(&lower) {
            FmtBackend::Generic(&self.core.grammars[idx])
        } else {
            FmtBackend::KayoLang
        }
    }

    fn matches_path(&self, path: &Path) -> bool {
        let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
            return false;
        };
        let lower = ext.to_ascii_lowercase();
        lower == "kayo" || self.ext_to_grammar.contains_key(&lower)
    }
}

fn find_nearest_polyglot_manifest(start: &Path) -> Option<PathBuf> {
    let mut cur = if start.is_file() {
        start.parent()?.to_path_buf()
    } else {
        start.to_path_buf()
    };
    if cur.as_os_str().is_empty() {
        cur = PathBuf::from(".");
    }
    let mut dir = fs::canonicalize(&cur).unwrap_or(cur);
    loop {
        let candidate = dir.join("kayo.toml");
        if candidate.is_file()
            && let Ok(manifest) = kayo_dsl::lang::manifest::KayoManifest::load(&candidate)
            && !manifest.grammars.is_empty()
        {
            return Some(candidate);
        }
        if !dir.pop() {
            return None;
        }
    }
}

fn discover_polyglot_router(inputs: &[PathBuf]) -> Result<Option<PolyglotRouter>, CliError> {
    let Some(first) = inputs.first() else {
        return Ok(None);
    };
    let Some(manifest_path) = find_nearest_polyglot_manifest(first) else {
        return Ok(None);
    };
    let manifest = kayo_dsl::lang::manifest::KayoManifest::load(&manifest_path).map_err(|e| {
        CliError::InvalidArgument(format!("manifest `{}`: {e}", manifest_path.display()))
    })?;
    let core = load_spec_core(&manifest_path)?;
    let mut ext_to_grammar = BTreeMap::new();
    for decl in &manifest.grammars {
        let Some(gidx) = core.grammars.iter().position(|g| g.name == decl.name) else {
            return Err(CliError::InvalidArgument(format!(
                "manifest `{}` declares [[grammar]] `{}` which is not defined in `{}`",
                manifest_path.display(),
                decl.name,
                manifest.entry_path().display()
            )));
        };
        for ext in &decl.extensions {
            ext_to_grammar.insert(ext.clone(), gidx);
        }
    }
    if ext_to_grammar.is_empty() {
        return Ok(None);
    }
    Ok(Some(PolyglotRouter {
        core,
        ext_to_grammar,
    }))
}

fn collect_polyglot_targets(
    path: &Path,
    router: &PolyglotRouter,
    out: &mut Vec<PathBuf>,
) -> Result<(), CliError> {
    if path.is_file() {
        if router.matches_path(path) {
            out.push(path.to_path_buf());
        }
        return Ok(());
    }
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        let child = entry.path();
        let name = entry.file_name();
        if let Some(s) = name.to_str()
            && matches!(s, ".git" | "target" | ".lake" | "node_modules")
        {
            continue;
        }
        if entry.file_type()?.is_dir() {
            collect_polyglot_targets(&child, router, out)?;
        } else if router.matches_path(&child) {
            out.push(child);
        }
    }
    Ok(())
}

fn run_polyglot(
    router: &PolyglotRouter,
    inputs: &[PathBuf],
    args: &FmtArgs,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut files = Vec::new();
    for input in inputs {
        if !input.exists() {
            return Err(CliError::InvalidArgument(format!(
                "path does not exist: {}",
                input.display()
            )));
        }
        collect_polyglot_targets(input, router, &mut files)?;
    }
    files.sort();
    let files = canonical_dedup_paths(files);

    let (active_files, skipped_source_corpus) = if args.scope.include_source_corpus {
        (files, 0)
    } else {
        let mut skipped = 0usize;
        let mut active = Vec::with_capacity(files.len());
        let mut excl_cache = SourceCorpusExclusionCache::new();
        for path in files {
            if excl_cache.is_excluded(&path) {
                skipped += 1;
            } else {
                active.push(path);
            }
        }
        (active, skipped)
    };

    let mode = args.exec_mode();
    let index = open_clean_index(args, mode, &default_user_cas_dir());
    let kayo_policy_hash = fmt_policy_blake3().to_owned();
    let grammar_policy_hashes: Vec<String> = router
        .core
        .grammars
        .iter()
        .map(CoreGrammar::fmt_policy_blake3)
        .collect();

    let per_file = run_parallel_lpt(&active_files, |path| {
        let backend = router.backend_for(path);
        let policy_hash: &str = match backend {
            FmtBackend::KayoLang => &kayo_policy_hash,
            FmtBackend::Generic(g) => {
                let idx = router
                    .core
                    .grammars
                    .iter()
                    .position(|cg| std::ptr::eq(cg, g))
                    .unwrap_or(0);
                &grammar_policy_hashes[idx]
            }
        };
        let ctx = FmtRunCtx {
            backend,
            mode,
            index: index.as_ref(),
            policy_hash,
        };
        process_single_file(path, ctx)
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

fn run_with_backend(
    backend: FmtBackend<'_>,
    args: &FmtArgs,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    if args.stdin {
        let mut buf = String::new();
        std::io::stdin().read_to_string(&mut buf)?;
        return run_stdin_str(backend, &buf, args, json_output);
    }

    let inputs = resolve_inputs(backend, args)?;
    if args.stdout {
        return run_stdout(backend, &inputs, args);
    }

    let (active_files, skipped_source_corpus) = discover_active_files(backend, &inputs, args)?;
    let mode = args.exec_mode();
    let index = open_clean_index(args, mode, &default_user_cas_dir());
    let policy_hash = backend.policy_hash();

    let ctx = FmtRunCtx {
        backend,
        mode,
        index: index.as_ref(),
        policy_hash: &policy_hash,
    };

    let per_file = run_parallel_lpt(&active_files, |path| process_single_file(path, ctx));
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
        .map_err(|err| CliError::InvalidArgument(format!("{label}: {err}")))?;
    let (formatted, post_lints) = backend
        .format_with_lints(&working)
        .map_err(|err| CliError::InvalidArgument(format!("{label}: {err}")))?;
    if !mode.is_check() && !json_output {
        return Ok((true, formatted));
    }
    let unchanged = formatted == src;
    let lints = if mode.is_check() && !unchanged {
        backend.lint_input(src)
    } else {
        post_lints
    };
    let formatted_text = (!mode.is_check() && json_output).then(|| formatted.clone());
    let outcome = if unchanged {
        FileOutcome::Unchanged {
            lints,
            cas_hit: false,
        }
    } else if mode.is_check() {
        let diff = if mode.write == WriteMode::Diff {
            let (_, _, diff_text) = unified_diff(
                src,
                &formatted,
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

fn resolve_inputs(backend: FmtBackend<'_>, args: &FmtArgs) -> Result<Vec<PathBuf>, CliError> {
    let kayo_only = matches!(backend, FmtBackend::KayoLang);
    if args.scope.staged || args.scope.changed {
        let mut git_files = collect_git_targets(args.scope.staged, args.scope.changed, kayo_only)?;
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
        if kayo_only {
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
        .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?;
    let (formatted, _) = backend
        .format_with_lints(&working)
        .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?;
    Ok((true, formatted))
}

fn canonical_dedup_paths(paths: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let canon = fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
        if seen.insert(canon) {
            out.push(p);
        }
    }
    out
}

fn discover_active_files(
    backend: FmtBackend<'_>,
    inputs: &[PathBuf],
    args: &FmtArgs,
) -> Result<(Vec<PathBuf>, usize), CliError> {
    let kayo_only = matches!(backend, FmtBackend::KayoLang);
    let mut files = Vec::new();
    for input in inputs {
        if !input.exists() {
            return Err(CliError::InvalidArgument(format!(
                "path does not exist: {}",
                input.display()
            )));
        }
        collect_targets(input, kayo_only, &mut files)?;
    }
    files.sort();
    let files = canonical_dedup_paths(files);

    if !kayo_only || args.scope.include_source_corpus {
        return Ok((files, 0));
    }
    let mut skipped = 0usize;
    let mut active = Vec::with_capacity(files.len());
    let mut excl_cache = SourceCorpusExclusionCache::new();
    for path in files {
        if excl_cache.is_excluded(&path) {
            skipped += 1;
        } else {
            active.push(path);
        }
    }
    Ok((active, skipped))
}

fn open_clean_index(args: &FmtArgs, mode: FmtExecMode, dir: &Path) -> Option<CleanIndexStore> {
    if args.cleanups.no_cache || mode.expand_smashed || mode.sort_imports {
        None
    } else {
        let tc = ToolchainId::current().digest().to_string();
        Some(CleanIndexStore::open(dir, tc))
    }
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
            FileOutcome::Error(error) => {
                report.errors.push(FmtFileError {
                    path: path_str,
                    error,
                });
            }
        }
    }
    report
}

/// Executes `process` across `files` using Longest-Processing-Time-first (LPT, sorted by byte size
/// descending) dynamic work-stealing, then restores original path order.
fn run_parallel_lpt<F>(files: &[PathBuf], process: F) -> Vec<(PathBuf, FileOutcome)>
where
    F: Fn(&Path) -> FileOutcome + Sync,
{
    let workers = std::thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get)
        .min(8);
    if files.len() <= 2 || workers <= 1 {
        return files.iter().map(|p| (p.clone(), process(p))).collect();
    }

    let mut order: Vec<(usize, u64)> = files
        .iter()
        .enumerate()
        .map(|(idx, p)| (idx, fs::metadata(p).map_or(0, |m| m.len())))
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
        .map(|(idx, path)| {
            let outcome = slots[idx]
                .lock()
                .ok()
                .and_then(|mut g| g.take())
                .unwrap_or_else(|| {
                    FileOutcome::Error(format!(
                        "formatter worker panicked ({panicked_workers} worker(s) failed)"
                    ))
                });
            (path.clone(), outcome)
        })
        .collect()
}

fn process_single_file(path: &Path, ctx: FmtRunCtx<'_>) -> FileOutcome {
    let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());

    // 1. Zero-read warm stat hit (with Git-style racily-clean guard).
    if let Some(store) = ctx.index
        && let Some(cached_lints) =
            store.lookup_by_stat(ctx.policy_hash, &canon, file_stat_tuple(&canon))
    {
        return FileOutcome::Unchanged {
            lints: cached_lints,
            cas_hit: true,
        };
    }

    // 2. Open once and fstat the open descriptor (zero pre-read stat TOCTOU!).
    let (src, fstat) = match read_file_with_fstat(&canon) {
        Ok(pair) => pair,
        Err(e) => return FileOutcome::Error(e.to_string()),
    };

    // 3. Fallback BLAKE3 content hit when mtime changed or racily clean without content change.
    if let Some(store) = ctx.index {
        let hash = blake3::hash(src.as_bytes()).to_hex().to_string();
        if let Some(cached_lints) = store.lookup_by_blake3(ctx.policy_hash, &canon, &hash, fstat) {
            return FileOutcome::Unchanged {
                lints: cached_lints,
                cas_hit: true,
            };
        }
    }

    let working = match ctx.backend.apply_cleanups(&src, ctx.mode) {
        Ok(w) => w,
        Err(err) => return FileOutcome::Error(err),
    };

    match ctx.backend.format_with_lints(&working) {
        Ok((formatted, post_lints)) => {
            finalize_file_outcome(path, &canon, &src, &formatted, post_lints, fstat, ctx)
        }
        Err(err) => FileOutcome::Error(err),
    }
}

fn finalize_file_outcome(
    display_path: &Path,
    canonical_path: &Path,
    src: &str,
    formatted: &str,
    post_lints: Vec<SmashedLineLint>,
    orig_stat: Option<(u64, u32, u64)>,
    ctx: FmtRunCtx<'_>,
) -> FileOutcome {
    if formatted == src {
        if let Some(store) = ctx.index {
            store.record_clean(
                ctx.policy_hash,
                canonical_path,
                src.as_bytes(),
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
        // apply cleanly against the unmodified file on disk!
        let input_lints = ctx.backend.lint_input(src);
        return FileOutcome::WouldChange {
            lints: input_lints,
            diff,
        };
    }
    if let Err(e) = write_formatted_preserving_meta(canonical_path, formatted.as_bytes()) {
        return FileOutcome::Error(e.to_string());
    }
    if let Some(store) = ctx.index {
        let new_stat = file_stat_tuple(canonical_path);
        store.record_clean(
            ctx.policy_hash,
            canonical_path,
            formatted.as_bytes(),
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
fn write_formatted_preserving_meta(path: &Path, bytes: &[u8]) -> Result<(), std::io::Error> {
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

    let write_res = (|| -> Result<(), std::io::Error> {
        let mut f = fs::File::create(&tmp_path)?;
        if let Some(p) = perms {
            f.set_permissions(p)?;
        }
        f.write_all(bytes)?;
        drop(f);
        fs::rename(&tmp_path, &target)?;
        Ok(())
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
fn collect_git_targets(
    staged: bool,
    changed: bool,
    kayo_only: bool,
) -> Result<Vec<PathBuf>, CliError> {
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
                let ext_ok = !kayo_only
                    || p.extension()
                        .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"));
                if ext_ok && p.is_file() {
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
    Ok(canonical_dedup_paths(paths))
}

fn collect_targets(path: &Path, kayo_only: bool, out: &mut Vec<PathBuf>) -> Result<(), CliError> {
    if path.is_file() {
        let ext_ok = !kayo_only
            || path
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("kayo"));
        if ext_ok {
            out.push(path.to_path_buf());
        }
        return Ok(());
    }
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        let child = entry.path();
        let name = entry.file_name();
        if let Some(s) = name.to_str()
            && matches!(s, ".git" | "target" | ".lake" | "node_modules")
        {
            continue;
        }
        if entry.file_type()?.is_dir() {
            collect_targets(&child, kayo_only, out)?;
        } else {
            let ext_ok = !kayo_only
                || child
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("kayo"));
            if ext_ok {
                out.push(child);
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
        let out1 = process_single_file(&file, ctx1);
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
}
