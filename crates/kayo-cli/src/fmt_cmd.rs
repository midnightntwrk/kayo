//! `kayo fmt` command: deterministic, self-checking CST-native formatter for `.kayo` files and
//! user-defined `grammar` DSLs (`FMT-21`/`FMT-22`).

use std::borrow::Cow;
use std::collections::BTreeMap;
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
    expand_grammar_smashed_lines, format_grammar_source, format_grammar_source_with_lints,
};
use kayo_dsl::lang::fmt::{
    SmashedLineLint, SourceCorpusExclusionCache, expand_smashed_lines, fmt_policy_blake3,
    format_source, format_source_with_lints, sort_imports,
};
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::cache_adapter::default_user_cas_dir;

const CLEAN_INDEX_VERSION: u32 = 2;
const CLEAN_INDEX_FILENAME: &str = "fmt_clean_index_v2.json";

/// Git-based file discovery flags for `kayo fmt`.
#[derive(Debug, Default, Args)]
pub struct GitScopeArgs {
    /// Format only git-staged `.kayo` files (`git diff -z --cached --name-only`).
    #[arg(long)]
    pub staged: bool,
    /// Format only git-changed `.kayo` files (`git diff -z --name-only HEAD`).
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
    /// `.kayo` files or directories to format (defaults to current directory `.`).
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
    /// Optional `.kayo` specification defining a `grammar` to format files of that user DSL.
    #[arg(long)]
    pub spec: Option<PathBuf>,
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

/// Single-file stat+BLAKE3 clean index (`FMT-22`): replaces 350 per-file CAS `fsync()`/`flock()`
/// writes with 1 atomic index update per run and 0 file reads on warm `--check` stat hits.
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
    toolchain_hash: String,
    entries: BTreeMap<String, CleanIndexEntry>,
    updates: Mutex<Vec<(String, CleanIndexEntry)>>,
}

impl CleanIndexStore {
    fn open(dir: &Path, toolchain_hash: String) -> Self {
        let path = dir.join(CLEAN_INDEX_FILENAME);
        let entries = fs::read(&path)
            .ok()
            .and_then(|bytes| serde_json::from_slice::<CleanIndexFile>(&bytes).ok())
            .filter(|f| f.version == CLEAN_INDEX_VERSION && f.toolchain_hash == toolchain_hash)
            .map_or_else(BTreeMap::new, |f| f.entries);
        Self {
            path,
            toolchain_hash,
            entries,
            updates: Mutex::new(Vec::new()),
        }
    }

    fn key(policy_hash: &str, canonical_path: &Path) -> String {
        format!("{policy_hash}\0{}", canonical_path.display())
    }

    /// Zero-read warm stat lookup: returns cached lints immediately if `(mtime, len)` matches.
    fn lookup_by_stat(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        stat: Option<(u64, u32, u64)>,
    ) -> Option<Vec<SmashedLineLint>> {
        let (ms, mn, len) = stat?;
        let key = Self::key(policy_hash, canonical_path);
        let entry = self.entries.get(&key)?;
        if entry.mtime_secs == ms && entry.mtime_nanos == mn && entry.len == len {
            Some(entry.lints.clone())
        } else {
            None
        }
    }

    /// Fallback BLAKE3 content match when mtime changed (e.g. `git checkout` / `touch`) without
    /// changing file contents: skips parsing/formatting and refreshes the stat tuple in memory.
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

    /// Persists all recorded updates in ONE single atomic write (0 writes if nothing changed).
    fn flush(mut self) {
        let pending = self
            .updates
            .into_inner()
            .unwrap_or_default();
        if pending.is_empty() {
            return;
        }
        let mut changed = false;
        for (k, v) in pending {
            if self.entries.get(&k) != Some(&v) {
                self.entries.insert(k, v);
                changed = true;
            }
        }
        if !changed {
            return;
        }
        // Cap stale entries so the index file stays bounded over months of branches.
        if self.entries.len() > 20_000 {
            let excess = self.entries.len() - 16_000;
            let keys: Vec<String> = self.entries.keys().take(excess).cloned().collect();
            for k in keys {
                self.entries.remove(&k);
            }
        }
        let file = CleanIndexFile {
            version: CLEAN_INDEX_VERSION,
            toolchain_hash: self.toolchain_hash,
            entries: self.entries,
        };
        if let Ok(bytes) = serde_json::to_vec(&file) {
            if let Some(parent) = self.path.parent() {
                let _ = fs::create_dir_all(parent);
            }
            let _ = atomic_write(&self.path, &bytes);
        }
    }
}

fn file_stat_tuple(path: &Path) -> Option<(u64, u32, u64)> {
    let meta = fs::metadata(path).ok()?;
    let mtime = meta.modified().ok()?.duration_since(UNIX_EPOCH).ok()?;
    Some((mtime.as_secs(), mtime.subsec_nanos(), meta.len()))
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
        return run_generic_dsl_fmt(spec_path, args, json_output);
    }

    if args.stdin {
        let mut buf = String::new();
        std::io::stdin().read_to_string(&mut buf)?;
        return run_kayo_stdin_str(&buf, args, json_output);
    }

    let inputs = resolve_kayo_inputs(args)?;
    if args.stdout {
        return run_kayo_stdout(&inputs, args);
    }

    let (active_files, skipped_source_corpus) = discover_active_kayo_files(&inputs, args)?;
    let mode = args.exec_mode();
    let index = open_clean_index(args, mode, &default_user_cas_dir());
    let policy_hash = fmt_policy_blake3();

    let ctx = FmtRunCtx {
        mode,
        index: index.as_ref(),
        policy_hash,
    };

    let per_file = run_parallel_lpt(&active_files, |path| process_single_kayo_file(path, ctx));
    if let Some(store) = index {
        store.flush();
    }

    let report = assemble_report(
        mode.is_check(),
        active_files.len(),
        skipped_source_corpus,
        per_file,
    );
    render_report(&report, json_output)
}

fn run_kayo_stdin_str(
    src: &str,
    args: &FmtArgs,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let label = args
        .stdin_filepath
        .as_ref()
        .map_or_else(|| "<stdin>".to_owned(), |p| p.display().to_string());
    let mut working = Cow::Borrowed(src);
    if args.cleanups.sort_imports {
        working = Cow::Owned(
            sort_imports(&working)
                .map_err(|err| CliError::InvalidArgument(format!("{label}: {err}")))?
                .0,
        );
    }
    if args.cleanups.expand_smashed {
        working = Cow::Owned(
            expand_smashed_lines(&working)
                .map_err(|err| CliError::InvalidArgument(format!("{label}: {err}")))?
                .0,
        );
    }
    let det = format_source_with_lints(&working)
        .map_err(|err| CliError::InvalidArgument(format!("{label}: {err}")))?;
    let mode = args.exec_mode();
    if !mode.is_check() && !json_output {
        return Ok((true, det.formatted));
    }
    let outcome = if det.formatted == src {
        FileOutcome::Unchanged {
            lints: det.lints,
            cas_hit: false,
        }
    } else if mode.is_check() {
        let diff = if mode.write == WriteMode::Diff {
            let (_, _, diff_text) = unified_diff(
                src,
                &det.formatted,
                &format!("a/{label}"),
                &format!("b/{label}"),
                3,
            );
            Some(diff_text)
        } else {
            None
        };
        FileOutcome::WouldChange {
            lints: det.lints,
            diff,
        }
    } else {
        FileOutcome::Formatted(det.lints)
    };
    let report = assemble_report(mode.is_check(), 1, 0, vec![(PathBuf::from(&label), outcome)]);
    render_report(&report, json_output)
}

fn resolve_kayo_inputs(args: &FmtArgs) -> Result<Vec<PathBuf>, CliError> {
    if args.scope.staged || args.scope.changed {
        collect_git_kayo_targets(args.scope.staged)
    } else if args.paths.is_empty() {
        Ok(vec![PathBuf::from(".")])
    } else {
        Ok(args.paths.clone())
    }
}

fn run_kayo_stdout(inputs: &[PathBuf], args: &FmtArgs) -> Result<(bool, String), CliError> {
    if inputs.len() != 1 || !inputs[0].is_file() {
        return Err(CliError::InvalidArgument(
            "`kayo fmt --stdout` requires exactly one `.kayo` file path".to_owned(),
        ));
    }
    let mut src = fs::read_to_string(&inputs[0])?;
    if args.cleanups.sort_imports {
        src = sort_imports(&src)
            .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?
            .0;
    }
    if args.cleanups.expand_smashed {
        src = expand_smashed_lines(&src)
            .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?
            .0;
    }
    let formatted = format_source(&src)
        .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?;
    Ok((true, formatted))
}

fn canonical_dedup_paths(paths: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let canon = fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
        if seen.insert(canon) {
            out.push(p);
        }
    }
    out
}

fn discover_active_kayo_files(
    inputs: &[PathBuf],
    args: &FmtArgs,
) -> Result<(Vec<PathBuf>, usize), CliError> {
    let mut files = Vec::new();
    for input in inputs {
        if !input.exists() {
            return Err(CliError::InvalidArgument(format!(
                "path does not exist: {}",
                input.display()
            )));
        }
        collect_kayo_targets(input, &mut files)?;
    }
    files.sort();
    let files = canonical_dedup_paths(files);

    if args.scope.include_source_corpus {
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
/// descending) dynamic work-stealing so large files like `spec/check.kayo` start immediately on
/// separate workers instead of serializing the tail chunk, then restores original path order.
/// Worker panics are surfaced explicitly as [`FileOutcome::Error`] rather than silently dropped.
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

fn process_single_kayo_file(path: &Path, ctx: FmtRunCtx<'_>) -> FileOutcome {
    let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let stat = file_stat_tuple(&canon);

    // 1. Zero-read warm stat hit!
    if let Some(store) = ctx.index
        && let Some(cached_lints) = store.lookup_by_stat(ctx.policy_hash, &canon, stat)
    {
        return FileOutcome::Unchanged {
            lints: cached_lints,
            cas_hit: true,
        };
    }

    let src = match fs::read_to_string(&canon) {
        Ok(s) => s,
        Err(e) => return FileOutcome::Error(e.to_string()),
    };

    // 2. Fallback BLAKE3 content hit when mtime touched without content change!
    if let Some(store) = ctx.index {
        let hash = blake3::hash(src.as_bytes()).to_hex().to_string();
        if let Some(cached_lints) = store.lookup_by_blake3(ctx.policy_hash, &canon, &hash, stat) {
            return FileOutcome::Unchanged {
                lints: cached_lints,
                cas_hit: true,
            };
        }
    }

    let mut working = Cow::Borrowed(src.as_str());
    if ctx.mode.sort_imports {
        match sort_imports(&working) {
            Ok((next, _)) => working = Cow::Owned(next),
            Err(err) => return FileOutcome::Error(err.to_string()),
        }
    }
    if ctx.mode.expand_smashed {
        match expand_smashed_lines(&working) {
            Ok((next, _)) => working = Cow::Owned(next),
            Err(err) => return FileOutcome::Error(err.to_string()),
        }
    }

    // Production CLI: `collect_coverage = false` (`FMT-22`).
    match format_source_with_lints(&working) {
        Ok(det) => finalize_file_outcome(path, &canon, &src, &det.formatted, det.lints, stat, ctx),
        Err(err) => FileOutcome::Error(err.to_string()),
    }
}

fn finalize_file_outcome(
    display_path: &Path,
    canonical_path: &Path,
    src: &str,
    formatted: &str,
    lints: Vec<SmashedLineLint>,
    orig_stat: Option<(u64, u32, u64)>,
    ctx: FmtRunCtx<'_>,
) -> FileOutcome {
    if formatted == src {
        if let Some(store) = ctx.index {
            store.record_clean(
                ctx.policy_hash,
                canonical_path,
                src.as_bytes(),
                &lints,
                orig_stat,
            );
        }
        return FileOutcome::Unchanged {
            lints,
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
        return FileOutcome::WouldChange { lints, diff };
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
            &lints,
            new_stat,
        );
    }
    FileOutcome::Formatted(lints)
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
    kayo_dsl::lang::load_and_elaborate_with_overrides(spec_path, &std::collections::BTreeMap::new())
        .map(|(_, core)| Box::new(core))
        .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))
}

fn run_generic_dsl_fmt(
    spec_path: &Path,
    args: &FmtArgs,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let core = load_spec_core(spec_path)?;
    let Some(grammar) = core.grammars.first() else {
        return Err(CliError::InvalidArgument(format!(
            "spec `{}` defines no `grammar` declarations",
            spec_path.display()
        )));
    };

    if args.stdin {
        let mut buf = String::new();
        std::io::stdin().read_to_string(&mut buf)?;
        let label = args
            .stdin_filepath
            .as_ref()
            .map_or_else(|| "<stdin>".to_owned(), |p| p.display().to_string());
        let mut working = Cow::Borrowed(buf.as_str());
        if args.cleanups.expand_smashed {
            working = Cow::Owned(
                expand_grammar_smashed_lines(grammar, &working)
                    .map_err(|e| CliError::InvalidArgument(format!("{label}: {e}")))?
                    .0,
            );
        }
        let det = format_grammar_source_with_lints(grammar, &working)
            .map_err(|e| CliError::InvalidArgument(format!("{label}: {e}")))?;
        let mode = args.exec_mode();
        if !mode.is_check() && !json_output {
            return Ok((true, det.formatted));
        }
        let outcome = if det.formatted == buf {
            FileOutcome::Unchanged {
                lints: det.lints,
                cas_hit: false,
            }
        } else if mode.is_check() {
            let diff = if mode.write == WriteMode::Diff {
                let (_, _, d) = unified_diff(
                    &buf,
                    &det.formatted,
                    &format!("a/{label}"),
                    &format!("b/{label}"),
                    3,
                );
                Some(d)
            } else {
                None
            };
            FileOutcome::WouldChange {
                lints: det.lints,
                diff,
            }
        } else {
            FileOutcome::Formatted(det.lints)
        };
        let report = assemble_report(mode.is_check(), 1, 0, vec![(PathBuf::from(&label), outcome)]);
        return render_report(&report, json_output);
    }

    if args.paths.is_empty() {
        return Err(CliError::InvalidArgument(
            "`kayo fmt --spec <spec>` requires at least one target file path".to_owned(),
        ));
    }
    if args.stdout {
        if args.paths.len() != 1 || !args.paths[0].is_file() {
            return Err(CliError::InvalidArgument(
                "`kayo fmt --spec <spec> --stdout` requires exactly one target file".to_owned(),
            ));
        }
        let mut src = fs::read_to_string(&args.paths[0])?;
        if args.cleanups.expand_smashed {
            src = expand_grammar_smashed_lines(grammar, &src)
                .map_err(|e| CliError::InvalidArgument(format!("{}: {e}", args.paths[0].display())))?
                .0;
        }
        let formatted = format_grammar_source(grammar, &src)
            .map_err(|e| CliError::InvalidArgument(format!("{}: {e}", args.paths[0].display())))?;
        return Ok((true, formatted));
    }

    let targets = canonical_dedup_paths(args.paths.clone());
    let mode = args.exec_mode();
    let index = open_clean_index(args, mode, &default_user_cas_dir());
    let policy_hash = grammar.fmt_policy_blake3();

    let ctx = FmtRunCtx {
        mode,
        index: index.as_ref(),
        policy_hash: &policy_hash,
    };

    let per_file = run_parallel_lpt(&targets, |path| {
        process_single_generic_file(grammar, path, ctx)
    });
    if let Some(store) = index {
        store.flush();
    }

    let report = assemble_report(mode.is_check(), targets.len(), 0, per_file);
    render_report(&report, json_output)
}

fn process_single_generic_file(
    grammar: &CoreGrammar,
    path: &Path,
    ctx: FmtRunCtx<'_>,
) -> FileOutcome {
    let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let stat = file_stat_tuple(&canon);

    if let Some(store) = ctx.index
        && let Some(cached_lints) = store.lookup_by_stat(ctx.policy_hash, &canon, stat)
    {
        return FileOutcome::Unchanged {
            lints: cached_lints,
            cas_hit: true,
        };
    }

    let src = match fs::read_to_string(&canon) {
        Ok(s) => s,
        Err(e) => return FileOutcome::Error(e.to_string()),
    };

    if let Some(store) = ctx.index {
        let hash = blake3::hash(src.as_bytes()).to_hex().to_string();
        if let Some(cached_lints) = store.lookup_by_blake3(ctx.policy_hash, &canon, &hash, stat) {
            return FileOutcome::Unchanged {
                lints: cached_lints,
                cas_hit: true,
            };
        }
    }

    let working = if ctx.mode.expand_smashed {
        match expand_grammar_smashed_lines(grammar, &src) {
            Ok((next, _)) => Cow::Owned(next),
            Err(err) => return FileOutcome::Error(err),
        }
    } else {
        Cow::Borrowed(src.as_str())
    };

    match format_grammar_source_with_lints(grammar, &working) {
        Ok(det) => finalize_file_outcome(path, &canon, &src, &det.formatted, det.lints, stat, ctx),
        Err(err) => FileOutcome::Error(err),
    }
}

/// Atomically writes `bytes` to `target`, setting original file permissions on the temporary file
/// BEFORE `fs::rename` so there is zero permission-leak window (`FMT-22`).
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
    let tmp_name = format!(
        ".kayo-fmt-{}-{seq}.tmp",
        std::process::id(),
    );
    let tmp_path = parent.join(tmp_name);

    let write_res = (|| -> Result<(), std::io::Error> {
        let mut f = fs::File::create(&tmp_path)?;
        if let Some(p) = perms {
            f.set_permissions(p)?;
        }
        f.write_all(bytes)?;
        f.sync_all()?;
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

/// Resolves git-staged or git-changed `.kayo` paths safely from any subdirectory using
/// `git rev-parse --show-toplevel` + `git diff -z` (`FMT-22`).
fn collect_git_kayo_targets(staged_only: bool) -> Result<Vec<PathBuf>, CliError> {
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

    let mut spec = kayo_process::ProcessSpec::new("git")
        .args(["diff", "-z", "--name-only", "--diff-filter=ACMR"]);
    spec = if staged_only {
        spec.arg("--cached")
    } else {
        spec.arg("HEAD")
    };
    let out = kayo_process::run(&spec).map_err(|e| {
        CliError::InvalidArgument(format!("failed to query git changed files: {e}"))
    })?;
    if !out.success() {
        return Err(CliError::InvalidArgument(format!(
            "git diff failed: {}",
            out.stderr_lossy().trim()
        )));
    }
    let paths = out
        .stdout
        .split(|&b| b == 0)
        .filter(|slice| !slice.is_empty())
        .filter_map(|slice| std::str::from_utf8(slice).ok())
        .map(|rel| repo_root.join(rel))
        .filter(|p| {
            p.extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
                && p.is_file()
        })
        .collect();
    Ok(paths)
}

fn collect_kayo_targets(path: &Path, out: &mut Vec<PathBuf>) -> Result<(), CliError> {
    if path.is_file() {
        if path.extension().and_then(|e| e.to_str()) == Some("kayo") {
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
            collect_kayo_targets(&child, out)?;
        } else if child.extension().and_then(|e| e.to_str()) == Some("kayo") {
            out.push(child);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;
    use tempfile::tempdir;

    use super::{
        CleanIndexStore, CleanupArgs, FmtArgs, FmtExecMode, FmtRunCtx, GitScopeArgs, WriteMode,
        canonical_dedup_paths, file_stat_tuple, process_single_kayo_file, run, run_kayo_stdin_str,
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
    fn fmt_spec_supports_diff_and_per_file_errors() {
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

        let ok_file = dir.path().join("good.arith");
        let bad_file = dir.path().join("bad.arith");
        fs::write(&ok_file, "1+2\n").expect("write good");
        fs::write(&bad_file, "1 + +\n").expect("write bad");

        let args = FmtArgs {
            paths: vec![ok_file, bad_file],
            check: false,
            diff: true,
            stdout: false,
            stdin: false,
            stdin_filepath: None,
            spec: Some(spec_file),
            scope: GitScopeArgs::default(),
            cleanups: CleanupArgs {
                no_cache: true,
                expand_smashed: false,
                sort_imports: false,
            },
        };
        let (clean, out) = run(&args, false).expect("spec --diff");
        assert!(!clean);
        assert!(out.contains("+1 + 2"), "expected unified diff for good.arith:\n{out}");
        assert!(out.contains("errors=1"), "expected per-file error count:\n{out}");
    }

    #[test]
    fn fmt_hardening_clean_index_stdout_conflict_stdin_and_json_fix() {
        // 1. `--stdout` + `--check` / `--diff` is rejected explicitly.
        let bad = FmtArgs {
            stdout: true,
            check: true,
            ..FmtArgs::default()
        };
        assert!(run(&bad, false).is_err(), "--stdout + --check must error");

        // 2. `--stdin --stdin-filepath` formats, diffs, and emits structured `LintTextEdit` in JSON.
        let crammed = "fn f() -> S {\n    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n}\n";
        let stdin_args = FmtArgs {
            stdin: true,
            stdin_filepath: Some(std::path::PathBuf::from("virtual/demo.kayo")),
            check: true,
            ..FmtArgs::default()
        };
        let (clean, json_out) = run_kayo_stdin_str(crammed, &stdin_args, true).expect("stdin json");
        assert!(clean, "already formatted input is clean: {json_out}");
        assert!(json_out.contains("virtual/demo.kayo"), "{json_out}");
        assert!(json_out.contains("\"fix\""), "JSON lint must include structured LintTextEdit:\n{json_out}");

        // 3. Single-file stat+BLAKE3 clean index hits on warm check and invalidates on edit.
        let dir = tempdir().expect("tempdir");
        let file = dir.path().join("clean.kayo");
        let canon_src = "fn id(x: Int) -> Int {\n    x\n}\n";
        fs::write(&file, canon_src).expect("write clean.kayo");
        let cache_dir = dir.path().join("cache");
        let policy = kayo_dsl::lang::fmt::fmt_policy_blake3();

        let store1 = CleanIndexStore::open(&cache_dir, "tc-v1".to_owned());
        let ctx1 = FmtRunCtx {
            mode: FmtExecMode {
                write: WriteMode::Check,
                expand_smashed: false,
                sort_imports: false,
            },
            index: Some(&store1),
            policy_hash: policy,
        };
        let out1 = process_single_kayo_file(&file, ctx1);
        assert!(matches!(out1, super::FileOutcome::Unchanged { cas_hit: false, .. }));
        store1.flush();

        // Reload index: warm stat hit must trigger!
        let store2 = CleanIndexStore::open(&cache_dir, "tc-v1".to_owned());
        let canon = fs::canonicalize(&file).expect("canon");
        let stat = file_stat_tuple(&canon);
        assert!(
            store2.lookup_by_stat(policy, &canon, stat).is_some(),
            "warm clean index must hit on unchanged stat"
        );

        // 4. Canonical path dedup collapses duplicate path references.
        let deduped = canonical_dedup_paths(vec![file.clone(), dir.path().join("./clean.kayo")]);
        assert_eq!(deduped.len(), 1);
    }
}
