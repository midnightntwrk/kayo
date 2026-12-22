//! `kayo diff` command: semantic declaration-level diff over `DefDigest { I, S, T }` and
//! `BlastRadiusReport`.
//!
//! Compares two `.kayo` files or `kayo.toml` projects (or git revisions via `--git <rev>`),
//! reporting exact `world1_digest` invariance, `interface_changed`, `semantic_changed`,
//! `transitive_changed`, `added`, `removed`, `unchanged`, and transitive reverse-cone impact.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::transform::measure_blast_radius;
use kayo_dsl::lang::{elaborate_spec, load_and_elaborate_with_overrides};
use serde::Serialize;

use crate::CliError;

/// Command-line arguments for `kayo diff`.
#[derive(Debug, Args)]
pub struct DiffArgs {
    /// Before `.kayo` file or `kayo.toml` project (or git ref when `--git` is set).
    pub before: String,
    /// After `.kayo` file or `kayo.toml` project.
    pub after: PathBuf,
    /// Interpret `before` as a git revision (e.g. `HEAD~1`, `main`) and diff `before:<after>` against `<after>`.
    #[arg(long)]
    pub git: bool,
}

#[derive(Debug, Serialize)]
struct SemanticDiffReport {
    before_label: String,
    after_label: String,
    world1_changed: bool,
    before_world1_digest: String,
    after_world1_digest: String,
    interface_changed: Vec<String>,
    semantic_changed: Vec<String>,
    transitive_changed: Vec<String>,
    added: Vec<String>,
    removed: Vec<String>,
    unchanged_count: usize,
}

/// Runs `kayo diff` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on I/O, git, parse, elaboration, or JSON failure.
pub fn run(args: &DiffArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let after_core = load_core_path(&args.after)?;
    let (before_label, before_core) = if args.git {
        let rel_path = resolve_git_relative_path(&args.after)?;
        let rev_spec = format!("{}:{rel_path}", args.before);
        let src = read_git_file(&args.after, &rev_spec)?;
        let core = load_before_git_core(&args.after, &src, &rev_spec)?;
        (rev_spec, core)
    } else {
        let before_path = PathBuf::from(&args.before);
        let core = load_core_path(&before_path)?;
        (args.before.clone(), core)
    };

    let before_table = before_core.digest_table();
    let after_table = after_core.digest_table();
    let blast = measure_blast_radius(&before_table, &after_table);
    let fmt_key = |k: &kayo_dsl::lang::core_ir::DeclKey| format!("{:?}::{}", k.0, k.1);
    let before_keys: BTreeSet<_> = before_table.defs.keys().collect();
    let added: Vec<String> = after_table
        .defs
        .keys()
        .filter(|k| !before_keys.contains(k))
        .map(fmt_key)
        .collect();

    let report = SemanticDiffReport {
        before_label,
        after_label: args.after.display().to_string(),
        world1_changed: before_table.world1_digest != after_table.world1_digest,
        before_world1_digest: before_table.world1_digest.to_string(),
        after_world1_digest: after_table.world1_digest.to_string(),
        interface_changed: blast.interface_changed.iter().map(fmt_key).collect(),
        semantic_changed: blast.semantic_changed.iter().map(fmt_key).collect(),
        transitive_changed: blast.transitive_changed.iter().map(fmt_key).collect(),
        added,
        removed: blast.removed.iter().map(fmt_key).collect(),
        unchanged_count: blast.unchanged.len(),
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)
            .map_err(|e| CliError::InvalidArgument(format!("diff JSON: {e}")))?;
        out.push('\n');
        return Ok((true, out));
    }

    let mut out = String::new();
    let _ = writeln!(out, "diff: {} -> {}", report.before_label, report.after_label);
    if !report.world1_changed {
        let _ = writeln!(
            out,
            "World-1 semantics UNCHANGED (digest={}, unchanged_decls={})",
            &report.after_world1_digest[..12.min(report.after_world1_digest.len())],
            report.unchanged_count
        );
        return Ok((true, out));
    }
    let _ = writeln!(
        out,
        "World-1 semantics CHANGED ({} -> {})",
        &report.before_world1_digest[..12.min(report.before_world1_digest.len())],
        &report.after_world1_digest[..12.min(report.after_world1_digest.len())],
    );
    if !report.interface_changed.is_empty() {
        let _ = writeln!(out, "  interface_changed ({}): {}", report.interface_changed.len(), report.interface_changed.join(", "));
    }
    if !report.semantic_changed.is_empty() {
        let _ = writeln!(out, "  semantic_changed  ({}): {}", report.semantic_changed.len(), report.semantic_changed.join(", "));
    }
    if !report.transitive_changed.is_empty() {
        let _ = writeln!(out, "  transitive_cone   ({}): {}", report.transitive_changed.len(), report.transitive_changed.join(", "));
    }
    if !report.added.is_empty() {
        let _ = writeln!(out, "  added             ({}): {}", report.added.len(), report.added.join(", "));
    }
    if !report.removed.is_empty() {
        let _ = writeln!(out, "  removed           ({}): {}", report.removed.len(), report.removed.join(", "));
    }
    let _ = writeln!(out, "  unchanged         ({})", report.unchanged_count);
    Ok((true, out))
}

fn load_core_path(path: &Path) -> Result<Box<CoreProgram>, CliError> {
    let (_, core) = load_and_elaborate_with_overrides(path, &BTreeMap::new())
        .map_err(|e| CliError::InvalidArgument(format!("{}: {e}", path.display())))?;
    Ok(Box::new(core))
}

fn load_before_git_core(
    after_path: &Path,
    src: &str,
    rev_spec: &str,
) -> Result<Box<CoreProgram>, CliError> {
    let mut overrides = BTreeMap::new();
    let key = after_path
        .canonicalize()
        .unwrap_or_else(|_| after_path.to_path_buf());
    overrides.insert(key, src.to_owned());
    if let Ok((_, core)) = load_and_elaborate_with_overrides(after_path, &overrides) {
        return Ok(Box::new(core));
    }
    elaborate_spec(src)
        .map(Box::new)
        .map_err(|e| CliError::InvalidArgument(format!("{rev_spec}: {e}")))
}

fn resolve_git_relative_path(path: &Path) -> Result<String, CliError> {
    let abs = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let dir = abs.parent().unwrap_or_else(|| Path::new("."));
    let out = kayo_process::run(
        &kayo_process::ProcessSpec::new("git")
            .arg("-C")
            .arg(dir)
            .args(["rev-parse", "--show-toplevel"]),
    )
    .map_err(|e| CliError::InvalidArgument(format!("git rev-parse: {e}")))?;
    if !out.success() {
        return Ok(path.to_string_lossy().replace('\\', "/"));
    }
    let root = PathBuf::from(out.stdout_lossy().trim());
    let root_canon = root.canonicalize().unwrap_or(root);
    let rel = abs.strip_prefix(&root_canon).unwrap_or(path);
    Ok(rel.to_string_lossy().replace('\\', "/"))
}

fn read_git_file(after_path: &Path, rev_spec: &str) -> Result<String, CliError> {
    let dir = after_path
        .canonicalize()
        .ok()
        .and_then(|p| p.parent().map(Path::to_path_buf))
        .unwrap_or_else(|| PathBuf::from("."));
    let out = kayo_process::run(
        &kayo_process::ProcessSpec::new("git")
            .arg("-C")
            .arg(&dir)
            .arg("show")
            .arg(rev_spec),
    )
    .map_err(|e| CliError::InvalidArgument(format!("git show {rev_spec}: {e}")))?;
    if !out.success() {
        return Err(CliError::InvalidArgument(format!(
            "git show {rev_spec} failed: {}",
            out.stderr_lossy().trim()
        )));
    }
    String::from_utf8(out.stdout)
        .map_err(|e| CliError::InvalidArgument(format!("git show {rev_spec}: non-UTF-8: {e}")))
}

#[cfg(test)]
mod tests {
    use super::{DiffArgs, run};
    use std::fs;
    use tempfile::tempdir;

    #[test]
    fn semantic_diff_reports_zero_change_on_formatting_and_exact_cone_on_body_edit() {
        let dir = tempdir().expect("tempdir");
        let a = dir.path().join("a.kayo");
        let b = dir.path().join("b.kayo");
        let c = dir.path().join("c.kayo");
        fs::write(&a, "fn helper(x: Int) -> Int { x + 1 }\nfn caller(y: Int) -> Int { helper(y) }\n")
            .expect("write a");
        fs::write(&b, "// only comment & whitespace change\nfn helper(x: Int) -> Int {\n    x + 1\n}\n\nfn caller(y: Int) -> Int {\n    helper(y)\n}\n")
            .expect("write b");
        fs::write(&c, "fn helper(x: Int) -> Int { x + 2 }\nfn caller(y: Int) -> Int { helper(y) }\n")
            .expect("write c");

        let (ok1, out1) = run(
            &DiffArgs {
                before: a.display().to_string(),
                after: b,
                git: false,
            },
            false,
        )
        .expect("diff a vs b");
        assert!(ok1 && out1.contains("UNCHANGED"), "{out1}");

        let (ok2, out2) = run(
            &DiffArgs {
                before: a.display().to_string(),
                after: c,
                git: false,
            },
            false,
        )
        .expect("diff a vs c");
        assert!(ok2 && out2.contains("CHANGED"), "{out2}");
        assert!(out2.contains("helper") && out2.contains("caller"), "{out2}");
        assert!(!out2.contains("interface_changed"), "body-only edit must keep interface unchanged: {out2}");
    }
}
