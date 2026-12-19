//! `kayo fmt` command: deterministic, self-checking CST-native formatter for `.kayo` files and
//! user-defined `grammar` DSLs.

use std::borrow::Cow;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use clap::Args;
use kayo_check::atomic_write;
use kayo_dsl::lang::audit::review::unified_diff;
use kayo_dsl::lang::cache::{ArtifactCache, CacheArtifactKind, CacheKey, ToolchainId};
use kayo_dsl::lang::core_ir::CoreGrammar;
use kayo_dsl::lang::cst::{
    expand_grammar_smashed_lines, format_grammar_source, format_grammar_source_detailed,
};
use kayo_dsl::lang::fmt::{
    FormatOptions, SmashedLineLint, SourceCorpusExclusionCache, expand_smashed_lines,
    fmt_policy_blake3, format_source_detailed, sort_imports,
};
use kayo_kore::ContentDigest;
use serde::Serialize;

use crate::CliError;
use crate::cache_adapter::{CasArtifactCache, default_user_cas_dir};

const FMT_CAS_NAMESPACE: &str = "kayo_fmt_clean_v1";

/// Git-based file discovery flags for `kayo fmt`.
#[derive(Debug, Default, Args)]
pub struct GitScopeArgs {
    /// Format only git-staged `.kayo` files (`git diff --cached --name-only`).
    #[arg(long)]
    pub staged: bool,
    /// Format only git-changed `.kayo` files (`git diff --name-only HEAD`).
    #[arg(long)]
    pub changed: bool,
    /// Include `driver = "source"` corpus files declared in `hillclimb.toml` (excluded by default).
    #[arg(long)]
    pub include_source_corpus: bool,
}

/// Optional compiler-verified cleanup & cache control flags for `kayo fmt`.
#[derive(Debug, Default, Args)]
pub struct CleanupArgs {
    /// Disable local CAS `O(1)` `--check` memoization (`FMT-7`).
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
    cas: Option<&'a CasArtifactCache>,
    policy_hash: &'a str,
    toolchain: &'a ToolchainId,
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
}

/// Executes `kayo fmt` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid CLI arguments, I/O errors, or JSON serialization failure.
pub fn run(args: &FmtArgs, json_output: bool) -> Result<(bool, String), CliError> {
    if let Some(spec_path) = &args.spec {
        return run_generic_dsl_fmt(spec_path, args, json_output);
    }

    let inputs = resolve_kayo_inputs(args)?;
    if args.stdout {
        return run_kayo_stdout(&inputs, args);
    }

    let (active_files, skipped_source_corpus) = discover_active_kayo_files(&inputs, args)?;
    let mode = args.exec_mode();
    let cas = open_fmt_cas(args, mode);
    let policy_hash = fmt_policy_blake3(FormatOptions::default());
    let toolchain = ToolchainId::current();

    let ctx = FmtRunCtx {
        mode,
        cas: cas.as_ref(),
        policy_hash: &policy_hash,
        toolchain: &toolchain,
    };

    let per_file = run_parallel_lpt(&active_files, |path| process_single_kayo_file(path, ctx));

    let report = assemble_report(
        mode.is_check(),
        active_files.len(),
        skipped_source_corpus,
        per_file,
    );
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
    let opts = FormatOptions::default();
    if args.cleanups.sort_imports {
        src = sort_imports(&src, opts)
            .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?
            .0;
    }
    if args.cleanups.expand_smashed {
        src = expand_smashed_lines(&src, opts)
            .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?
            .0;
    }
    let det = format_source_detailed(&src, opts)
        .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?;
    Ok((true, det.formatted))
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
    files.dedup();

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

fn open_fmt_cas(args: &FmtArgs, mode: FmtExecMode) -> Option<CasArtifactCache> {
    if args.cleanups.no_cache || mode.expand_smashed || mode.sort_imports {
        None
    } else {
        CasArtifactCache::open(default_user_cas_dir()).ok()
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

fn fmt_cas_key(policy_hash: &str, raw_bytes: &[u8], toolchain: &ToolchainId) -> CacheKey {
    let mut h = blake3::Hasher::new();
    h.update(b"kayo-fmt-clean:v1\0");
    h.update(policy_hash.as_bytes());
    h.update(b"\0");
    h.update(raw_bytes);
    CacheKey::new(
        "kayo-fmt-clean",
        1,
        toolchain.clone(),
        ContentDigest::from_bytes(*h.finalize().as_bytes()),
    )
}

fn lookup_cas_clean(
    cas: &CasArtifactCache,
    policy_hash: &str,
    raw_bytes: &[u8],
    toolchain: &ToolchainId,
) -> Option<Vec<SmashedLineLint>> {
    let key = fmt_cas_key(policy_hash, raw_bytes, toolchain);
    let digest = cas.get_ref(FMT_CAS_NAMESPACE, &key).ok()??;
    let blob = cas.get_blob(&digest).ok()??;
    serde_json::from_slice(&blob.payload).ok()
}

fn record_cas_clean(
    cas: &CasArtifactCache,
    policy_hash: &str,
    canonical_bytes: &[u8],
    lints: &[SmashedLineLint],
    toolchain: &ToolchainId,
) {
    let Ok(payload) = serde_json::to_vec(lints) else {
        return;
    };
    let key = fmt_cas_key(policy_hash, canonical_bytes, toolchain);
    if let Ok(digest) = cas.put_blob(CacheArtifactKind::ProjectionValue, 1, &[], &payload) {
        let _ = cas.put_ref(FMT_CAS_NAMESPACE, &key, digest);
    }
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

    // Build LPT work order: largest files first, deterministic tie-break by original index.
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
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => return FileOutcome::Error(e.to_string()),
    };
    if let Some(store) = ctx.cas
        && let Some(cached_lints) =
            lookup_cas_clean(store, ctx.policy_hash, src.as_bytes(), ctx.toolchain)
    {
        return FileOutcome::Unchanged {
            lints: cached_lints,
            cas_hit: true,
        };
    }

    let opts = FormatOptions::default();
    let mut working = Cow::Borrowed(src.as_str());
    if ctx.mode.sort_imports {
        match sort_imports(&working, opts) {
            Ok((next, _)) => working = Cow::Owned(next),
            Err(err) => return FileOutcome::Error(err.to_string()),
        }
    }
    if ctx.mode.expand_smashed {
        match expand_smashed_lines(&working, opts) {
            Ok((next, _)) => working = Cow::Owned(next),
            Err(err) => return FileOutcome::Error(err.to_string()),
        }
    }

    match format_source_detailed(&working, opts) {
        Ok(det) => finalize_file_outcome(path, &src, &det.formatted, det.lints, ctx),
        Err(err) => FileOutcome::Error(err.to_string()),
    }
}

fn finalize_file_outcome(
    path: &Path,
    src: &str,
    formatted: &str,
    lints: Vec<SmashedLineLint>,
    ctx: FmtRunCtx<'_>,
) -> FileOutcome {
    if formatted == src {
        if let Some(store) = ctx.cas {
            record_cas_clean(store, ctx.policy_hash, src.as_bytes(), &lints, ctx.toolchain);
        }
        return FileOutcome::Unchanged {
            lints,
            cas_hit: false,
        };
    }
    if ctx.mode.is_check() {
        let diff = if ctx.mode.write == WriteMode::Diff {
            let label = path.display().to_string();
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
    if let Err(e) = write_formatted_preserving_meta(path, formatted.as_bytes()) {
        return FileOutcome::Error(e.to_string());
    }
    if let Some(store) = ctx.cas {
        record_cas_clean(
            store,
            ctx.policy_hash,
            formatted.as_bytes(),
            &lints,
            ctx.toolchain,
        );
    }
    FileOutcome::Formatted(lints)
}

fn run_generic_dsl_fmt(
    spec_path: &Path,
    args: &FmtArgs,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let (_, core) = kayo_dsl::lang::load_and_elaborate_with_overrides(
        spec_path,
        &std::collections::BTreeMap::new(),
    )
    .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))?;
    let Some(grammar) = core.grammars.first() else {
        return Err(CliError::InvalidArgument(format!(
            "spec `{}` defines no `grammar` declarations",
            spec_path.display()
        )));
    };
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

    let mode = args.exec_mode();
    let cas = open_fmt_cas(args, mode);
    let policy_hash = grammar.fmt_policy_blake3();
    let toolchain = ToolchainId::current();

    let ctx = FmtRunCtx {
        mode,
        cas: cas.as_ref(),
        policy_hash: &policy_hash,
        toolchain: &toolchain,
    };

    let per_file = run_parallel_lpt(&args.paths, |path| {
        process_single_generic_file(grammar, path, ctx)
    });

    let report = assemble_report(mode.is_check(), args.paths.len(), 0, per_file);
    render_report(&report, json_output)
}

fn process_single_generic_file(
    grammar: &CoreGrammar,
    path: &Path,
    ctx: FmtRunCtx<'_>,
) -> FileOutcome {
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => return FileOutcome::Error(e.to_string()),
    };
    if let Some(store) = ctx.cas
        && let Some(cached_lints) =
            lookup_cas_clean(store, ctx.policy_hash, src.as_bytes(), ctx.toolchain)
    {
        return FileOutcome::Unchanged {
            lints: cached_lints,
            cas_hit: true,
        };
    }

    let working = if ctx.mode.expand_smashed {
        match expand_grammar_smashed_lines(grammar, &src) {
            Ok((next, _)) => Cow::Owned(next),
            Err(err) => return FileOutcome::Error(err),
        }
    } else {
        Cow::Borrowed(src.as_str())
    };

    match format_grammar_source_detailed(grammar, &working) {
        Ok(det) => finalize_file_outcome(path, &src, &det.formatted, det.lints, ctx),
        Err(err) => FileOutcome::Error(err),
    }
}

fn write_formatted_preserving_meta(path: &Path, bytes: &[u8]) -> Result<(), kayo_check::CheckError> {
    let target = if fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
        fs::canonicalize(path)?
    } else {
        path.to_path_buf()
    };
    let perms = fs::metadata(&target).ok().map(|m| m.permissions());
    atomic_write(&target, bytes)?;
    if let Some(p) = perms {
        let _ = fs::set_permissions(&target, p);
    }
    Ok(())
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

fn collect_git_kayo_targets(staged_only: bool) -> Result<Vec<PathBuf>, CliError> {
    let mut spec = kayo_process::ProcessSpec::new("git")
        .args(["diff", "--name-only", "--diff-filter=ACMR"]);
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
        .stdout_lossy()
        .lines()
        .map(str::trim)
        .filter(|line| {
            Path::new(line)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
        })
        .map(PathBuf::from)
        .filter(|p| p.is_file())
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

    use super::{CleanupArgs, FmtArgs, GitScopeArgs, run};

    fn test_args(path: std::path::PathBuf, check: bool, diff: bool) -> FmtArgs {
        FmtArgs {
            paths: vec![path],
            check,
            diff,
            stdout: false,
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
}
