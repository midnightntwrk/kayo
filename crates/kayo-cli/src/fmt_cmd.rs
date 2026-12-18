//! `kayo fmt` command: deterministic, self-checking formatter for `.kayo` files (`CA-17`).

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_check::atomic_write;
use kayo_dsl::lang::fmt::{format_source, is_source_corpus_excluded};
use serde::Serialize;

use crate::CliError;

/// Command-line arguments for `kayo fmt`.
#[derive(Debug, Args)]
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
}

#[derive(Debug, Serialize)]
struct FmtReport {
    check_mode: bool,
    checked: usize,
    formatted: usize,
    unchanged: usize,
    skipped_source_corpus: usize,
    would_change: Vec<String>,
    errors: Vec<FmtFileError>,
}

#[derive(Debug, Serialize)]
struct FmtFileError {
    path: String,
    error: String,
}

/// Executes `kayo fmt` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid CLI arguments, I/O errors, or JSON serialization failure.
pub fn run(args: &FmtArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let inputs = if args.paths.is_empty() {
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
        let src = fs::read_to_string(&inputs[0])?;
        let formatted = format_source(&src)
            .map_err(|err| CliError::InvalidArgument(format!("{}: {err}", inputs[0].display())))?;
        return Ok((true, formatted));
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

    let mut report = FmtReport {
        check_mode: args.check,
        checked: 0,
        formatted: 0,
        unchanged: 0,
        skipped_source_corpus: 0,
        would_change: Vec::new(),
        errors: Vec::new(),
    };

    for path in &files {
        if !args.include_source_corpus && is_source_corpus_excluded(path) {
            report.skipped_source_corpus += 1;
            continue;
        }
        report.checked += 1;
        let src = fs::read_to_string(path)?;
        match format_source(&src) {
            Ok(formatted) => {
                if formatted == src {
                    report.unchanged += 1;
                } else if args.check {
                    report.would_change.push(path.display().to_string());
                } else {
                    atomic_write(path, formatted.as_bytes())?;
                    report.formatted += 1;
                }
            }
            Err(err) => {
                report.errors.push(FmtFileError {
                    path: path.display().to_string(),
                    error: err.to_string(),
                });
            }
        }
    }

    let clean = report.errors.is_empty() && (!args.check || report.would_change.is_empty());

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
    for err in &report.errors {
        let _ = writeln!(out, "error: {}: {}", err.path, err.error);
    }
    let _ = writeln!(
        out,
        "fmt: checked={}, formatted={}, unchanged={}, skipped_source_corpus={}, errors={}",
        report.checked,
        report.formatted,
        report.unchanged,
        report.skipped_source_corpus,
        report.errors.len()
    );
    Ok((clean, out))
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
            },
            false,
        )
        .expect("fmt --check after write");
        assert!(clean_after, "formatted tree must pass --check: {after_out}");
        assert!(after_out.contains("unchanged=1"), "{after_out}");
    }
}
