//! `kayo fmt` command: deterministic, self-checking CST-native formatter for `.kayo` files and
//! user-defined `grammar` DSLs.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_check::atomic_write;
use kayo_dsl::lang::cache::{ArtifactCache, CacheArtifactKind, CacheKey, ToolchainId};
use kayo_dsl::lang::fmt::{
    FormatOptions, SmashedLineLint, SourceCorpusExclusionCache, expand_smashed_lines,
    fmt_policy_blake3, format_source_detailed, sort_imports,
};
use kayo_kore::ContentDigest;
use serde::Serialize;

use crate::CliError;
use crate::cache_adapter::{CasArtifactCache, default_user_cas_dir};

const FMT_CAS_NAMESPACE: &str = "kayo_fmt_clean_v1";

/// Command-line arguments for `kayo fmt`.
#[derive(Debug, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "clap CLI flags for fmt modes, git scoping, CAS control, and compiler-verified cleanups"
)]
pub struct FmtArgs {
    /// `.kayo` files or directories to format (defaults to current directory `.`).
    pub paths: Vec<PathBuf>,
    /// Check formatting without modifying any files (exits non-zero if any file would change).
    #[arg(long)]
    pub check: bool,
    /// Print formatted source for a single file to stdout without writing to disk.
    #[arg(long)]
    pub stdout: bool,
    /// Include `driver = "source"` corpus files declared in `hillclimb.toml` (excluded by default).
    #[arg(long)]
    pub include_source_corpus: bool,
    /// Format only git-staged `.kayo` files (`git diff --cached --name-only`).
    #[arg(long)]
    pub staged: bool,
    /// Format only git-changed `.kayo` files (`git diff --name-only HEAD`).
    #[arg(long)]
    pub changed: bool,
    /// Disable local CAS `O(1)` `--check` memoization (`FMT-7`).
    #[arg(long)]
    pub no_cache: bool,
    /// Opt-in compiler-verified cleanup: auto-expand `smashed-line` lists (`FMT-8`).
    #[arg(long)]
    pub expand_smashed: bool,
    /// Opt-in compiler-verified cleanup: sort contiguous top-level `import` blocks (`FMT-8`).
    #[arg(long)]
    pub sort_imports: bool,
    /// Optional `.kayo` specification defining a `grammar` to format files of that user DSL.
    #[arg(long)]
    pub spec: Option<PathBuf>,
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
    lints: Vec<FmtLintEntry>,
    errors: Vec<FmtFileError>,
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
    WouldChange(Vec<SmashedLineLint>),
    Formatted(Vec<SmashedLineLint>),
    Error(String),
}

#[derive(Clone, Copy)]
struct FmtExecMode {
    check: bool,
    expand_smashed: bool,
    sort_imports: bool,
}

/// Executes `kayo fmt` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid CLI arguments, I/O errors, or JSON serialization failure.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates git/path discovery, corpus exclusion, CAS --check, parallel formatting, and reporting"
)]
pub fn run(args: &FmtArgs, json_output: bool) -> Result<(bool, String), CliError> {
    if let Some(spec_path) = &args.spec {
        return run_generic_dsl_fmt(spec_path, args, json_output);
    }

    let inputs = if args.staged || args.changed {
        collect_git_kayo_targets(args.staged)?
    } else if args.paths.is_empty() {
        vec![PathBuf::from(".")]
    } else {
        args.paths.clone()
    };

    if args.stdout {
        if inputs.len() != 1 || !inputs[0].is_file() {
            return Err(CliError::InvalidArgument(
                "`kayo fmt --stdout` requires exactly one `.kayo` file path".to_owned(),
            ));
        }
        let mut src = fs::read_to_string(&inputs[0])?;
        let opts = FormatOptions::default();
        if args.sort_imports {
            src = sort_imports(&src, opts)
                .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?
                .0;
        }
        if args.expand_smashed {
            src = expand_smashed_lines(&src, opts)
                .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?
                .0;
        }
        let det = format_source_detailed(&src, opts)
            .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?;
        return Ok((true, det.formatted));
    }

    let mut files = Vec::new();
    for input in &inputs {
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

    // Pre-filter `driver = "source"` corpus files using a cached manifest lookup (O(1) per file).
    let mut skipped_source_corpus = 0usize;
    let mut active_files = Vec::with_capacity(files.len());
    if args.include_source_corpus {
        active_files = files;
    } else {
        let mut excl_cache = SourceCorpusExclusionCache::new();
        for path in files {
            if excl_cache.is_excluded(&path) {
                skipped_source_corpus += 1;
            } else {
                active_files.push(path);
            }
        }
    }

    let mode = FmtExecMode {
        check: args.check,
        expand_smashed: args.expand_smashed,
        sort_imports: args.sort_imports,
    };
    let cas = if args.no_cache || mode.expand_smashed || mode.sort_imports {
        None
    } else {
        CasArtifactCache::open(default_user_cas_dir()).ok()
    };
    let policy_hash = fmt_policy_blake3(FormatOptions::default());
    let toolchain = ToolchainId::current();
    let per_file: Vec<(PathBuf, FileOutcome)> =
        format_files_parallel(&active_files, mode, cas.as_ref(), &policy_hash, &toolchain);

    let mut report = FmtReport {
        check_mode: args.check,
        checked: active_files.len(),
        formatted: 0,
        unchanged: 0,
        cas_hits: 0,
        skipped_source_corpus,
        would_change: Vec::new(),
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
            FileOutcome::WouldChange(lints) => {
                report.would_change.push(path_str.clone());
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

    render_report(&report, json_output)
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

fn format_files_parallel(
    files: &[PathBuf],
    mode: FmtExecMode,
    cas: Option<&CasArtifactCache>,
    policy_hash: &str,
    toolchain: &ToolchainId,
) -> Vec<(PathBuf, FileOutcome)> {
    let workers = std::thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get)
        .min(8);
    if files.len() <= 4 || workers <= 1 {
        return files
            .iter()
            .map(|p| (p.clone(), process_single_file(p, mode, cas, policy_hash, toolchain)))
            .collect();
    }

    let chunk_size = files.len().div_ceil(workers);
    let mut results = Vec::with_capacity(files.len());
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in files.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                chunk
                    .iter()
                    .map(|p| (p.clone(), process_single_file(p, mode, cas, policy_hash, toolchain)))
                    .collect::<Vec<_>>()
            }));
        }
        for handle in handles {
            if let Ok(part) = handle.join() {
                results.extend(part);
            }
        }
    });
    results
}

fn process_single_file(
    path: &Path,
    mode: FmtExecMode,
    cas: Option<&CasArtifactCache>,
    policy_hash: &str,
    toolchain: &ToolchainId,
) -> FileOutcome {
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => return FileOutcome::Error(e.to_string()),
    };
    if let Some(store) = cas
        && let Some(cached_lints) = lookup_cas_clean(store, policy_hash, src.as_bytes(), toolchain)
    {
        return FileOutcome::Unchanged {
            lints: cached_lints,
            cas_hit: true,
        };
    }

    let opts = FormatOptions::default();
    let mut working = src.clone();
    if mode.sort_imports {
        match sort_imports(&working, opts) {
            Ok((next, _)) => working = next,
            Err(err) => return FileOutcome::Error(err.to_string()),
        }
    }
    if mode.expand_smashed {
        match expand_smashed_lines(&working, opts) {
            Ok((next, _)) => working = next,
            Err(err) => return FileOutcome::Error(err.to_string()),
        }
    }

    match format_source_detailed(&working, opts) {
        Ok(det) => {
            let actually_unchanged = det.formatted == src;
            if actually_unchanged {
                if let Some(store) = cas {
                    record_cas_clean(store, policy_hash, src.as_bytes(), &det.lints, toolchain);
                }
                FileOutcome::Unchanged {
                    lints: det.lints,
                    cas_hit: false,
                }
            } else if mode.check {
                FileOutcome::WouldChange(det.lints)
            } else if let Err(e) = write_formatted_preserving_meta(path, det.formatted.as_bytes()) {
                FileOutcome::Error(e.to_string())
            } else {
                if let Some(store) = cas {
                    record_cas_clean(
                        store,
                        policy_hash,
                        det.formatted.as_bytes(),
                        &det.lints,
                        toolchain,
                    );
                }
                FileOutcome::Formatted(det.lints)
            }
        }
        Err(err) => FileOutcome::Error(err.to_string()),
    }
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
        let src = fs::read_to_string(&args.paths[0])?;
        let formatted = kayo_dsl::lang::cst::format_grammar_source(grammar, &src)
            .map_err(|e| CliError::InvalidArgument(format!("{}: {e}", args.paths[0].display())))?;
        return Ok((true, formatted));
    }
    let mut report = FmtReport {
        check_mode: args.check,
        checked: 0,
        formatted: 0,
        unchanged: 0,
        cas_hits: 0,
        skipped_source_corpus: 0,
        would_change: Vec::new(),
        lints: Vec::new(),
        errors: Vec::new(),
    };
    for path in &args.paths {
        report.checked += 1;
        let src = fs::read_to_string(path)?;
        match kayo_dsl::lang::cst::format_grammar_source(grammar, &src) {
            Ok(formatted) => {
                if formatted == src {
                    report.unchanged += 1;
                } else if args.check {
                    report.would_change.push(path.display().to_string());
                } else {
                    write_formatted_preserving_meta(path, formatted.as_bytes())?;
                    report.formatted += 1;
                }
            }
            Err(err) => report.errors.push(FmtFileError {
                path: path.display().to_string(),
                error: err,
            }),
        }
    }
    render_report(&report, json_output)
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
    for path in &report.would_change {
        let _ = writeln!(out, "would format: {path}");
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

    use super::{FmtArgs, run};

    #[test]
    fn fmt_check_write_and_source_corpus_exclusion_end_to_end() {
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

        let (clean_before, check_out) = run(
            &FmtArgs {
                paths: vec![dir.path().to_path_buf()],
                check: true,
                stdout: false,
                include_source_corpus: false,
                staged: false,
                changed: false,
                no_cache: true,
                expand_smashed: false,
                sort_imports: false,
                spec: None,
            },
            false,
        )
        .expect("fmt --check runs");
        assert!(!clean_before, "unformatted spec must fail --check");
        assert!(check_out.contains("skipped_source_corpus=1"), "{check_out}");
        assert_eq!(
            fs::read_to_string(&spec_file).expect("read spec"),
            raw_spec,
            "--check must not modify files"
        );

        let (clean_write, write_out) = run(
            &FmtArgs {
                paths: vec![dir.path().to_path_buf()],
                check: false,
                stdout: false,
                include_source_corpus: false,
                staged: false,
                changed: false,
                no_cache: true,
                expand_smashed: false,
                sort_imports: false,
                spec: None,
            },
            false,
        )
        .expect("fmt write runs");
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

        let (clean_after, after_out) = run(
            &FmtArgs {
                paths: vec![dir.path().to_path_buf()],
                check: true,
                stdout: false,
                include_source_corpus: false,
                staged: false,
                changed: false,
                no_cache: true,
                expand_smashed: false,
                sort_imports: false,
                spec: None,
            },
            false,
        )
        .expect("fmt --check after write");
        assert!(clean_after, "formatted tree must pass --check: {after_out}");
        assert!(after_out.contains("unchanged=1"), "{after_out}");
    }
}
