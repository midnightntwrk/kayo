#![forbid(unsafe_code)]
//! Headless corpus differential inspection (`kayo inspect --diff-spec`).
//!
//! Compares an older specification (`--diff-spec`) against a newer specification (`--spec`)
//! across every file in `--corpus`, reporting deterministic per-file deltas for diagnostics,
//! outline symbols, CPCT+ parse recovery, and formatted output.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use kayo_dsl::lang::ide::{IdeDiagnostic, IdeSymbol, file_uri_from_path};
use serde::Serialize;

use crate::CliError;
use crate::inspect_cmd::{
    LoadedSpecEngine, load_spec_engine_with_options_confined, read_bounded_bytes,
};
use crate::lsp_cmd::IdeSandbox;

/// Maximum number of files allowed in a `--corpus` directory walk.
pub(crate) const MAX_CORPUS_FILES: usize = 10_000;

/// Options controlling sandbox, grammar, handler, and optional pre-loaded candidate engine for `--diff-spec`.
pub(crate) struct DiffSpecOptions<'a> {
    pub(crate) grammar: Option<&'a str>,
    pub(crate) handler: Option<&'a str>,
    pub(crate) sandbox: IdeSandbox,
    pub(crate) wasm_fuel: Option<u64>,
    pub(crate) wasm_max_memory_bytes: Option<usize>,
    pub(crate) new_loaded: Option<&'a mut LoadedSpecEngine>,
    pub(crate) workspace_root: Option<&'a Path>,
}

/// Summary of CPCT+ parse-recovery changes for a single corpus file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ParseRecoveryChange {
    /// Number of parse-recovery diagnostics under `old_spec`.
    pub old_error_count: usize,
    /// Number of parse-recovery diagnostics under `new_spec`.
    pub new_error_count: usize,
    /// Ordered CPCT+ repair descriptions under `old_spec`.
    pub old_repairs: Vec<String>,
    /// Ordered CPCT+ repair descriptions under `new_spec`.
    pub new_repairs: Vec<String>,
}

/// Formatted-output delta for a single corpus file between `old_spec` and `new_spec`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FormatDiff {
    /// Formatted output produced by `old_spec`, if formatting is supported.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old_formatted: Option<String>,
    /// Formatted output produced by `new_spec`, if formatting is supported.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new_formatted: Option<String>,
    /// Compact line-based diff between `old_formatted` and `new_formatted`.
    pub diff: String,
}

/// Per-file differential inspection result across `old_spec` and `new_spec`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DiffSpecFileEntry {
    /// Deterministic `/`-separated path relative to `--corpus`.
    pub path: String,
    /// `true` iff any diagnostic, symbol, parse-recovery, or formatting delta occurred.
    pub changed: bool,
    /// Diagnostics emitted by `new_spec` that were absent under `old_spec`.
    pub diagnostics_added: Vec<IdeDiagnostic>,
    /// Diagnostics emitted by `old_spec` that were absent under `new_spec`.
    pub diagnostics_removed: Vec<IdeDiagnostic>,
    /// Symbols emitted by `new_spec` that were absent under `old_spec`.
    pub symbols_added: Vec<IdeSymbol>,
    /// Symbols emitted by `old_spec` that were absent under `new_spec`.
    pub symbols_removed: Vec<IdeSymbol>,
    /// Parse-recovery delta when CPCT+ error count or repair descriptions changed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parse_recovery_change: Option<ParseRecoveryChange>,
    /// Formatting delta when formatted output changed between `old_spec` and `new_spec`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub format_diff: Option<FormatDiff>,
}

/// Aggregate differential totals across all files in `--corpus`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct DiffSpecSummary {
    /// Total files inspected in `--corpus`.
    pub files_total: usize,
    /// Number of files with at least one diagnostic, symbol, recovery, or formatting delta.
    pub files_changed: usize,
    /// Total diagnostics added across all files.
    pub diagnostics_added: usize,
    /// Total diagnostics removed across all files.
    pub diagnostics_removed: usize,
    /// Total symbols added across all files.
    pub symbols_added: usize,
    /// Total symbols removed across all files.
    pub symbols_removed: usize,
    /// Number of files with parse-recovery changes.
    pub parse_recovery_changed: usize,
    /// Number of files with formatted-output changes.
    pub format_changed: usize,
}

/// Headless spec corpus differential report (`kayo diff spec-corpus`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DiffSpecReport {
    /// Schema identifier.
    pub schema: &'static str,
    /// Baseline specification path (`--old-spec`).
    pub old_spec: String,
    /// Candidate specification path (`--spec`).
    pub new_spec: String,
    /// Target corpus file or directory (`--corpus`).
    pub corpus: String,
    /// World-1 canonical digest of `old_spec`.
    pub old_world1_digest: String,
    /// World-1 canonical digest of `new_spec`.
    pub new_world1_digest: String,
    /// Aggregate corpus-wide change totals.
    pub summary: DiffSpecSummary,
    /// Per-file differential results sorted deterministically by relative `path`.
    pub files: Vec<DiffSpecFileEntry>,
}

struct FileCapture {
    diagnostics: Vec<IdeDiagnostic>,
    symbols: Vec<IdeSymbol>,
    parse_repairs: Vec<String>,
    formatted: Option<String>,
}

/// Compares `old_spec` against `new_spec` across every file in `corpus`, returning a
/// deterministic [`DiffSpecReport`] sorted by relative path.
///
/// # Errors
/// Returns [`CliError`] if either specification fails to load or the corpus cannot be read.
pub fn run_diff_spec(
    old_spec: &Path,
    new_spec: &Path,
    corpus: &Path,
    grammar: Option<&str>,
) -> Result<DiffSpecReport, CliError> {
    run_diff_spec_with_options(
        old_spec,
        new_spec,
        corpus,
        DiffSpecOptions {
            grammar,
            handler: None,
            sandbox: IdeSandbox::default(),
            wasm_fuel: None,
            wasm_max_memory_bytes: None,
            new_loaded: None,
            workspace_root: None,
        },
    )
}

/// Compares `old_spec` against `new_spec` across `corpus` with explicit sandbox settings and an
/// optional already-loaded candidate [`LoadedSpecEngine`].
#[expect(
    clippy::too_many_lines,
    reason = "corpus differential loop loads both specs, resets stateful engines per file, and aggregates deltas"
)]
pub(crate) fn run_diff_spec_with_options(
    old_spec: &Path,
    new_spec: &Path,
    corpus: &Path,
    options: DiffSpecOptions<'_>,
) -> Result<DiffSpecReport, CliError> {
    let mut old_loaded = load_spec_engine_with_options_confined(
        old_spec,
        options.grammar,
        options.handler,
        options.sandbox,
        options.wasm_fuel,
        options.wasm_max_memory_bytes,
        options.workspace_root,
    )?;
    let mut owned_new;
    let new_loaded = if let Some(cached) = options.new_loaded {
        cached
    } else {
        owned_new = load_spec_engine_with_options_confined(
            new_spec,
            options.grammar,
            options.handler,
            options.sandbox,
            options.wasm_fuel,
            options.wasm_max_memory_bytes,
            options.workspace_root,
        )?;
        &mut owned_new
    };

    let allowed_extensions = merge_extensions(&old_loaded.extensions, &new_loaded.extensions);
    let corpus_files = collect_corpus_files(corpus, &allowed_extensions)?;

    let mut summary = DiffSpecSummary::default();
    let mut files = Vec::with_capacity(corpus_files.len());

    for (rel_path, abs_path) in corpus_files {
        let bytes = read_bounded_bytes(&abs_path)?;
        let Ok(src) = String::from_utf8(bytes) else {
            continue;
        };
        let uri = file_uri_from_path(Path::new(&rel_path));

        old_loaded.reset_stateful_engine()?;
        new_loaded.reset_stateful_engine()?;
        let old_cap = capture_file(&mut old_loaded, &uri, &src);
        let new_cap = capture_file(new_loaded, &uri, &src);

        let (diagnostics_added, diagnostics_removed) =
            multiset_diff(&old_cap.diagnostics, &new_cap.diagnostics);
        let (symbols_added, symbols_removed) = multiset_diff(&old_cap.symbols, &new_cap.symbols);

        let parse_recovery_change = if old_cap.parse_repairs == new_cap.parse_repairs {
            None
        } else {
            Some(ParseRecoveryChange {
                old_error_count: old_cap.parse_repairs.len(),
                new_error_count: new_cap.parse_repairs.len(),
                old_repairs: old_cap.parse_repairs,
                new_repairs: new_cap.parse_repairs,
            })
        };

        let format_diff = if old_cap.formatted == new_cap.formatted {
            None
        } else {
            let diff = compute_line_diff(
                old_cap.formatted.as_deref().unwrap_or(""),
                new_cap.formatted.as_deref().unwrap_or(""),
            );
            Some(FormatDiff {
                old_formatted: old_cap.formatted,
                new_formatted: new_cap.formatted,
                diff,
            })
        };

        let changed = !diagnostics_added.is_empty()
            || !diagnostics_removed.is_empty()
            || !symbols_added.is_empty()
            || !symbols_removed.is_empty()
            || parse_recovery_change.is_some()
            || format_diff.is_some();

        summary.files_total += 1;
        if changed {
            summary.files_changed += 1;
        }
        summary.diagnostics_added += diagnostics_added.len();
        summary.diagnostics_removed += diagnostics_removed.len();
        summary.symbols_added += symbols_added.len();
        summary.symbols_removed += symbols_removed.len();
        if parse_recovery_change.is_some() {
            summary.parse_recovery_changed += 1;
        }
        if format_diff.is_some() {
            summary.format_changed += 1;
        }

        files.push(DiffSpecFileEntry {
            path: rel_path,
            changed,
            diagnostics_added,
            diagnostics_removed,
            symbols_added,
            symbols_removed,
            parse_recovery_change,
            format_diff,
        });
    }

    Ok(DiffSpecReport {
        schema: "kayo-diff-spec-corpus/1",
        old_spec: old_spec.display().to_string(),
        new_spec: new_spec.display().to_string(),
        corpus: corpus.display().to_string(),
        old_world1_digest: old_loaded.engine.capabilities().world1_digest,
        new_world1_digest: new_loaded.engine.capabilities().world1_digest,
        summary,
        files,
    })
}

fn merge_extensions(a: &[String], b: &[String]) -> BTreeSet<String> {
    a.iter()
        .chain(b.iter())
        .map(|ext| ext.trim().trim_start_matches('.').to_ascii_lowercase())
        .filter(|ext| !ext.is_empty())
        .collect()
}

/// Renders a [`DiffSpecReport`] as either pretty JSON or concise human-readable text.
///
/// # Errors
/// Returns [`CliError`] if JSON serialization fails.
pub fn render_diff_spec_report(
    report: &DiffSpecReport,
    json_output: bool,
) -> Result<String, CliError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(report)
            .map_err(|e| CliError::InvalidArgument(format!("diff-spec JSON: {e}")))?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "diff-spec: {} -> {} (corpus: {})",
        report.old_spec, report.new_spec, report.corpus
    );
    let _ = writeln!(
        out,
        "summary: files={}/{} changed, diags=+{} -{}, symbols=+{} -{}, recovery_changed={}, format_changed={}",
        report.summary.files_changed,
        report.summary.files_total,
        report.summary.diagnostics_added,
        report.summary.diagnostics_removed,
        report.summary.symbols_added,
        report.summary.symbols_removed,
        report.summary.parse_recovery_changed,
        report.summary.format_changed,
    );
    for entry in &report.files {
        if !entry.changed {
            continue;
        }
        let _ = writeln!(out, "  {}", entry.path);
        for d in &entry.diagnostics_added {
            let code = d.code.as_deref().unwrap_or("diag");
            let _ = writeln!(
                out,
                "    +diag {}:{}: [{code}] {}",
                d.range.start_line, d.range.start_col, d.message
            );
        }
        for d in &entry.diagnostics_removed {
            let code = d.code.as_deref().unwrap_or("diag");
            let _ = writeln!(
                out,
                "    -diag {}:{}: [{code}] {}",
                d.range.start_line, d.range.start_col, d.message
            );
        }
        for s in &entry.symbols_added {
            let _ = writeln!(
                out,
                "    +sym {} {} ({}:{})",
                s.kind, s.name, s.range.start_line, s.range.start_col
            );
        }
        for s in &entry.symbols_removed {
            let _ = writeln!(
                out,
                "    -sym {} {} ({}:{})",
                s.kind, s.name, s.range.start_line, s.range.start_col
            );
        }
        if let Some(rc) = &entry.parse_recovery_change {
            let _ = writeln!(
                out,
                "    ~recovery: {} -> {} parse errors",
                rc.old_error_count, rc.new_error_count
            );
        }
        if let Some(fd) = &entry.format_diff {
            let _ = writeln!(out, "    ~format:\n{}", fd.diff);
        }
    }
    Ok(out)
}

fn capture_file(loaded: &mut LoadedSpecEngine, uri: &str, src: &str) -> FileCapture {
    let diagnostics = loaded.engine.update_document(uri, src.to_owned());
    let symbols = loaded.engine.document_symbols(uri);
    let formatted = loaded.format_document_for_diff(uri).ok().flatten();
    let parse_repairs = extract_parse_repairs(&loaded.engine, uri, &diagnostics);
    loaded.engine.close_document(uri);
    FileCapture {
        diagnostics,
        symbols,
        parse_repairs,
        formatted,
    }
}

fn extract_parse_repairs(
    engine: &kayo_dsl::lang::ide::GenericDslEngine,
    uri: &str,
    diagnostics: &[IdeDiagnostic],
) -> Vec<String> {
    let snap = engine.snapshot();
    if let Some(cst) = snap.docs.get(uri).and_then(|d| d.cst.as_ref()) {
        return cst
            .diagnostics
            .iter()
            .map(|d| format!("{}:{}: {} ({})", d.span.line, d.span.col, d.message, d.repair))
            .collect();
    }
    diagnostics
        .iter()
        .filter(|d| matches!(d.code.as_deref(), Some("cpct-recovery" | "parse-error")))
        .map(|d| {
            let hint = d.hint.as_deref().unwrap_or("");
            format!(
                "{}:{}: {} ({hint})",
                d.range.start_line, d.range.start_col, d.message
            )
        })
        .collect()
}

fn collect_corpus_files(
    corpus: &Path,
    allowed_extensions: &BTreeSet<String>,
) -> Result<Vec<(String, PathBuf)>, CliError> {
    let meta = fs::metadata(corpus).map_err(|_| {
        CliError::InvalidArgument(format!("corpus path `{}` does not exist", corpus.display()))
    })?;
    if meta.is_file() {
        let name = corpus
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file")
            .to_owned();
        return Ok(vec![(name, corpus.to_path_buf())]);
    }
    let mut out = Vec::new();
    walk_corpus_dir(corpus, corpus, allowed_extensions, &mut out)?;
    out.sort_by(|(a, _), (b, _)| a.cmp(b));
    Ok(out)
}

fn walk_corpus_dir(
    root: &Path,
    dir: &Path,
    allowed_extensions: &BTreeSet<String>,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), CliError> {
    let mut entries = Vec::new();
    for entry in fs::read_dir(dir)? {
        entries.push(entry?.path());
    }
    entries.sort();
    for path in entries {
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        let ft = meta.file_type();
        if ft.is_symlink() {
            continue;
        }
        if ft.is_dir() {
            if path.file_name().is_some_and(|n| n == ".git") {
                continue;
            }
            walk_corpus_dir(root, &path, allowed_extensions, out)?;
        } else if ft.is_file() {
            if !allowed_extensions.is_empty() {
                let matches_ext = path
                    .extension()
                    .and_then(|e| e.to_str())
                    .is_some_and(|e| allowed_extensions.contains(&e.to_ascii_lowercase()));
                if !matches_ext {
                    continue;
                }
            }
            if out.len() >= MAX_CORPUS_FILES {
                return Err(CliError::InvalidArgument(format!(
                    "corpus `{}` exceeds maximum limit of {} files",
                    root.display(),
                    MAX_CORPUS_FILES
                )));
            }
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, path));
        }
    }
    Ok(())
}

fn multiset_diff<T: Clone + Eq>(old: &[T], new: &[T]) -> (Vec<T>, Vec<T>) {
    let mut matched_old = vec![false; old.len()];
    let mut added = Vec::new();
    for item in new {
        if let Some(pos) = old
            .iter()
            .enumerate()
            .find_map(|(i, o)| (!matched_old[i] && o == item).then_some(i))
        {
            matched_old[pos] = true;
        } else {
            added.push(item.clone());
        }
    }
    let removed = old
        .iter()
        .enumerate()
        .filter(|(i, _)| !matched_old[*i])
        .map(|(_, o)| o.clone())
        .collect();
    (added, removed)
}

fn compute_line_diff(old: &str, new: &str) -> String {
    let old_lines: Vec<&str> = old.lines().collect();
    let new_lines: Vec<&str> = new.lines().collect();
    let mut prefix = 0_usize;
    while prefix < old_lines.len()
        && prefix < new_lines.len()
        && old_lines[prefix] == new_lines[prefix]
    {
        prefix += 1;
    }
    let mut old_end = old_lines.len();
    let mut new_end = new_lines.len();
    while old_end > prefix
        && new_end > prefix
        && old_lines[old_end - 1] == new_lines[new_end - 1]
    {
        old_end -= 1;
        new_end -= 1;
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "@@ -{},{} +{},{} @@",
        prefix + 1,
        old_end.saturating_sub(prefix),
        prefix + 1,
        new_end.saturating_sub(prefix)
    );
    for line in &old_lines[prefix..old_end] {
        let _ = writeln!(out, "-{line}");
    }
    for line in &new_lines[prefix..new_end] {
        let _ = writeln!(out, "+{line}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inspect_cmd::{InspectArgs, inspect_report_json, run_inspect};
    use tempfile::tempdir;

    fn copy_dir_files(src: &Path, dst: &Path) {
        fs::create_dir_all(dst).expect("mkdir dst");
        for entry in fs::read_dir(src).expect("read src dir") {
            let entry = entry.expect("dir entry");
            let path = entry.path();
            if path.is_file() {
                fs::copy(&path, dst.join(entry.file_name())).expect("copy file");
            }
        }
    }

    fn ide_fixture_dir(name: &str) -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../kayo-lang-eval/tests/fixtures/ide")
            .join(name)
    }

    #[test]
    fn diff_spec_reports_zero_deltas_when_specs_are_identical_sorted_by_rel_path() {
        let tmp = tempdir().expect("tempdir");
        let corpus = tmp.path().join("corpus");
        fs::create_dir_all(corpus.join("sub")).expect("mkdir sub");
        fs::write(corpus.join("z_last.toy"), "let z = 1;\neval z;\n").expect("write z");
        fs::write(corpus.join("a_first.toy"), "let x = 1;\neval x + y;\n").expect("write a");
        fs::write(corpus.join("sub/m_mid.toy"), "let m = 2;\nlet m = 3;\n").expect("write m");

        let spec = ide_fixture_dir("toy_lang").join("kayo.toml");
        let report = run_diff_spec(&spec, &spec, &corpus, None).expect("run_diff_spec");
        assert_eq!(report.summary.files_total, 3);
        assert_eq!(report.summary.files_changed, 0);
        let paths: Vec<&str> = report.files.iter().map(|f| f.path.as_str()).collect();
        assert_eq!(paths, vec!["a_first.toy", "sub/m_mid.toy", "z_last.toy"]);
    }

    #[test]
    fn diff_spec_detects_diagnostic_symbol_recovery_and_format_changes_across_corpus() {
        let tmp = tempdir().expect("tempdir");
        let old_spec_dir = tmp.path().join("old_toy");
        let new_spec_dir = tmp.path().join("new_toy");
        copy_dir_files(&ide_fixture_dir("toy_lang"), &old_spec_dir);
        copy_dir_files(&ide_fixture_dir("toy_lang"), &new_spec_dir);

        // Mutate new_spec:
        // 1. Change `eval` keyword to `print` in grammar (causes parse-recovery change on `b_eval.toy`).
        // 2. Add `format { tight_around "="; }` (causes formatted-output diff on `a_dup.toy`).
        // 3. Change duplicate binding message and symbol kind (`variable` -> `binding`).
        let old_main = fs::read_to_string(old_spec_dir.join("main.kayo")).expect("read main");
        let new_main = old_main
            .replace("\"eval\" expr:ToyExpr \";\"", "\"print\" expr:ToyExpr \";\"")
            .replace(
                "        precedence {\n            left ToyExpr::Add;\n        }\n    }\n}",
                "        precedence {\n            left ToyExpr::Add;\n        }\n    }\n\n    format {\n        tight_around \"=\";\n    }\n}",
            )
            .replace("kind: \"variable\"", "kind: \"binding\"")
            .replace("duplicate binding `", "redefined binding `")
            .replace("eval x + y;", "print x + y;");
        fs::write(new_spec_dir.join("main.kayo"), new_main).expect("write mutated spec");

        let corpus = tmp.path().join("corpus");
        fs::create_dir_all(&corpus).expect("mkdir corpus");
        fs::write(corpus.join("a_dup.toy"), "let x = 1;\nlet x = 2;\n").expect("write a_dup");
        fs::write(corpus.join("b_eval.toy"), "let a = 1;\neval a;\n").expect("write b_eval");

        let args = InspectArgs {
            diff_spec: Some(old_spec_dir.join("kayo.toml")),
            spec: Some(new_spec_dir.join("kayo.toml")),
            corpus: Some(corpus),
            ..InspectArgs::default()
        };
        let (clean, val) = inspect_report_json(&args).expect("diff-spec json");
        assert!(clean);
        assert_eq!(val["summary"]["files_total"], 2);
        assert_eq!(val["summary"]["files_changed"], 2);
        assert!(val["summary"]["diagnostics_added"].as_u64().unwrap_or(0) >= 1);
        assert!(val["summary"]["diagnostics_removed"].as_u64().unwrap_or(0) >= 1);
        assert!(val["summary"]["symbols_added"].as_u64().unwrap_or(0) >= 1);
        assert!(val["summary"]["symbols_removed"].as_u64().unwrap_or(0) >= 1);
        assert!(val["summary"]["parse_recovery_changed"].as_u64().unwrap_or(0) >= 1);
        assert!(val["summary"]["format_changed"].as_u64().unwrap_or(0) >= 1);

        let files = val["files"].as_array().expect("files array");
        assert_eq!(files[0]["path"], "a_dup.toy");
        assert!(files[0]["format_diff"].is_object(), "{}", files[0]);
        assert_eq!(files[1]["path"], "b_eval.toy");
        assert!(files[1]["parse_recovery_change"].is_object(), "{}", files[1]);

        let (clean_cli, rendered) = run_inspect(&args, true).expect("run_inspect diff-spec json");
        assert!(clean_cli);
        let parsed: serde_json::Value = serde_json::from_str(&rendered).expect("valid json");
        assert_eq!(parsed["summary"]["files_total"], 2);

        let (_, text) = run_inspect(&args, false).expect("run_inspect diff-spec text");
        assert!(text.contains("diff-spec:"), "{text}");
        assert!(text.contains("a_dup.toy"), "{text}");
        assert!(text.contains("b_eval.toy"), "{text}");
    }

    #[test]
    fn diff_spec_works_for_grammarless_toy_isa_corpus() {
        let tmp = tempdir().expect("tempdir");
        let old_dir = tmp.path().join("old_isa");
        let new_dir = tmp.path().join("new_isa");
        copy_dir_files(&ide_fixture_dir("toy_isa"), &old_dir);
        copy_dir_files(&ide_fixture_dir("toy_isa"), &new_dir);

        let old_main = fs::read_to_string(old_dir.join("main.kayo")).expect("read toy_isa");
        let new_main = old_main.replace("missing `ISA:` magic prefix", "missing ISA header");
        fs::write(new_dir.join("main.kayo"), new_main).expect("write new toy_isa");

        let corpus = tmp.path().join("isa_corpus");
        fs::create_dir_all(&corpus).expect("mkdir isa_corpus");
        fs::write(corpus.join("01_ok.isa"), "ISA:0102").expect("write ok");
        fs::write(corpus.join("02_bad.isa"), "NOP").expect("write bad");

        let report = run_diff_spec(
            &old_dir.join("kayo.toml"),
            &new_dir.join("kayo.toml"),
            &corpus,
            None,
        )
        .expect("diff_spec toy_isa");
        assert_eq!(report.summary.files_total, 2);
        assert_eq!(report.summary.files_changed, 1);
        assert_eq!(report.files[0].path, "01_ok.isa");
        assert!(!report.files[0].changed);
        assert_eq!(report.files[1].path, "02_bad.isa");
        assert!(report.files[1].changed);
        assert_eq!(report.files[1].diagnostics_added.len(), 1);
        assert_eq!(report.files[1].diagnostics_removed.len(), 1);
        assert!(report.files[1].format_diff.is_none());
    }

    #[test]
    fn diff_spec_filters_extensions_skips_binary_and_avoids_symlink_cycles() {
        let tmp = tempdir().expect("tempdir");
        let corpus = tmp.path().join("corpus");
        fs::create_dir_all(&corpus).expect("mkdir corpus");
        fs::write(corpus.join("valid.toy"), "let x = 1;\neval x;\n").expect("write valid.toy");
        fs::write(corpus.join("README.md"), "# ignored markdown\n").expect("write README.md");
        fs::write(corpus.join("binary.toy"), [0xFF_u8, 0xFE, 0x00, 0x80]).expect("write binary.toy");
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&corpus, corpus.join("loop_self")).expect("symlink cycle");
        }

        let spec = ide_fixture_dir("toy_lang").join("kayo.toml");
        let report = run_diff_spec(&spec, &spec, &corpus, None).expect("run_diff_spec");
        assert_eq!(report.summary.files_total, 1, "{report:?}");
        assert_eq!(report.files[0].path, "valid.toy");
    }

    #[test]
    fn r2b_m3_diff_spec_detects_tool_formatter_output_changes() {
        let tmp = tempdir().expect("tempdir");
        let write_spec = |dir: &Path, prefix: &str| {
            fs::create_dir_all(dir.join("src")).expect("mkdir src");
            fs::create_dir_all(dir.join("tools")).expect("mkdir tools");
            fs::write(
                dir.join("kayo.toml"),
                "[package]\nname = \"fmt-diff\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
                 [[grammar]]\nname = \"Arith\"\nextensions = [\"arith\"]\n\n\
                 [tools]\nfmt = \"tools/fmt.kayo\"\n",
            )
            .expect("write kayo.toml");
            fs::write(
                dir.join("src/main.kayo"),
                "enum E { Id(Str) }\n\
                 tokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Tok: Str = \"[0-9+]+\", }\n\
                 grammar Arith: L <-> E { Tok(x) <-> E::Id(x); }\n",
            )
            .expect("write main.kayo");
            fs::write(
                dir.join("tools/fmt.kayo"),
                format!(
                    "import kayo_ide::ide::{{IdeFormatProvider}};\n\
                     fn fmt_arith(src: Str) -> Str {{\n\
                         if Str::starts_with(src, \"{prefix}:\") {{ src }} else {{ \"{prefix}:\" ++ src }}\n\
                     }}\n\
                     pub machine ArithFmt : IdeFormatProvider {{ rule fmt = fmt_arith; }}\n"
                ),
            )
            .expect("write tools/fmt.kayo");
        };

        let old_dir = tmp.path().join("old");
        let new_dir = tmp.path().join("new");
        write_spec(&old_dir, "old");
        write_spec(&new_dir, "new");

        let corpus = tmp.path().join("corpus");
        fs::create_dir_all(&corpus).expect("mkdir corpus");
        fs::write(corpus.join("a.arith"), "1+2").expect("write a.arith");

        let report = run_diff_spec_with_options(
            &old_dir,
            &new_dir,
            &corpus,
            DiffSpecOptions {
                grammar: None,
                handler: None,
                sandbox: IdeSandbox::Core,
                wasm_fuel: None,
                wasm_max_memory_bytes: None,
                new_loaded: None,
                workspace_root: None,
            },
        )
        .expect("diff_spec with tool formatters");
        assert_eq!(report.summary.files_total, 1, "{report:?}");
        assert_eq!(report.summary.files_changed, 1, "{report:?}");
        assert_eq!(report.summary.format_changed, 1, "{report:?}");
        let fdiff = report.files[0]
            .format_diff
            .as_ref()
            .expect("expected format_diff");
        assert_eq!(fdiff.old_formatted.as_deref(), Some("old:1+2"));
        assert_eq!(fdiff.new_formatted.as_deref(), Some("new:1+2"));
    }
}
