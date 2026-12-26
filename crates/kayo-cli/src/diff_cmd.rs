//! `kayo diff` command: semantic declaration-level diff over `DefDigest { I, S, T }` and
//! `BlastRadiusReport`.
//!
//! Compares two `.kayo` files or `kayo.toml` projects (or git revisions via `--git <rev>`),
//! reporting exact `world1_digest` invariance, `interface_changed`, `semantic_changed`,
//! `transitive_changed`, `added`, `removed`, `unchanged`, and transitive reverse-cone impact.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::{Args, Subcommand};
use kayo_dsl::lang::ast::TopItem;
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::load_and_elaborate_with_overrides;
use kayo_dsl::lang::manifest::KayoManifest;
use kayo_dsl::lang::parser::parse_program;
use kayo_dsl::lang::transform::measure_blast_radius;
use kayo_process::{GitRevSourceProvider, SourceProvider};
use serde::Serialize;

use crate::CliError;

/// Subcommands for `kayo diff`.
#[derive(Debug, Subcommand)]
pub enum DiffCommand {
    /// Declaration-level semantic diff over `DefDigest { I, S, T }` and transitive blast radius.
    Semantic(DiffArgs),
    /// Diff imported dependency symbols only and classify each as `DropIn`, `Recheck`, or `Breaking`.
    Imports(DiffImportsArgs),
    /// Mechanical diff of reviewed contract items (`abi`, `effect`, `pub transparent fn`, `refinement`, ...).
    Contract(DiffContractArgs),
    /// Compare IDE diagnostics, symbols, parse recovery, and formatting between two specs over a corpus.
    #[command(name = "spec-corpus")]
    SpecCorpus(DiffSpecCorpusArgs),
}

/// Command-line arguments for `kayo diff semantic`.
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

/// Command-line arguments for `kayo diff imports`.
#[derive(Debug, Args)]
pub struct DiffImportsArgs {
    /// Package (`kayo.toml`, package directory, or `.kayo` file).
    pub path: PathBuf,
    /// Previous version of the package to diff imported names against.
    #[arg(long)]
    pub against: Option<PathBuf>,
    /// Restrict the roots to one refinement.
    #[arg(long)]
    pub refinement: Option<String>,
}

/// Command-line arguments for `kayo diff contract`.
#[derive(Debug, Args)]
pub struct DiffContractArgs {
    /// Base `.kayo` file, package directory, or `kayo.toml`.
    pub base: PathBuf,
    /// Head `.kayo` file, package directory, or `kayo.toml`.
    pub head: PathBuf,
}

/// Command-line arguments for `kayo diff spec-corpus`.
#[derive(Debug, Args)]
pub struct DiffSpecCorpusArgs {
    /// Baseline specification path (`.kayo` file or `kayo.toml`).
    #[arg(long = "old-spec", alias = "diff-spec")]
    pub old_spec: PathBuf,
    /// Candidate specification path (`.kayo` file or `kayo.toml`).
    #[arg(long = "new-spec", alias = "spec")]
    pub new_spec: PathBuf,
    /// Corpus file or directory to inspect under both specifications.
    #[arg(long)]
    pub corpus: PathBuf,
    /// Grammar name to select when a spec defines multiple `grammar` declarations.
    #[arg(long)]
    pub grammar: Option<String>,
    /// Explicit `[tools]` `IdeCore` handler name when a spec exports multiple handlers.
    #[arg(long)]
    pub handler: Option<String>,
    /// Semantic provider sandbox backend (`wasm` by default when `wasm-hooks` is enabled, else `core`; `native` requires explicit opt-in).
    #[arg(long, value_enum, default_value_t = crate::lsp_cmd::IdeSandbox::default())]
    pub sandbox: crate::lsp_cmd::IdeSandbox,
    /// Optional per-call Wasmtime fuel ceiling when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_fuel: Option<u64>,
    /// Optional per-call Wasmtime linear-memory cap in bytes when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_max_memory_bytes: Option<usize>,
}

#[derive(Debug, Serialize)]
struct ContractDiffJsonReport<'a> {
    schema: &'static str,
    #[serde(flatten)]
    diff: &'a crate::contract_diff::ContractDiff,
}

/// Dispatches `kayo diff <semantic|imports|contract|spec-corpus>`.
///
/// # Errors
/// Returns [`CliError`] on I/O, elaboration, sandbox, or JSON serialization failures.
pub fn run_command(cmd: &DiffCommand, json_output: bool) -> Result<(bool, String), CliError> {
    match cmd {
        DiffCommand::Semantic(args) => run(args, json_output),
        DiffCommand::Imports(args) => {
            let resolve_args = crate::resolve_cmd::ResolveArgs {
                path: args.path.clone(),
                explain: true,
                against: args.against.clone(),
                refinement: args.refinement.clone(),
                write_lock: false,
                log: None,
            };
            crate::resolve_cmd::run(&resolve_args, json_output)
        }
        DiffCommand::Contract(args) => {
            let base_pkg = crate::v2_pkg::load_package(&args.base)?;
            let head_pkg = crate::v2_pkg::load_package(&args.head)?;
            let diff = crate::contract_diff::contract_diff(&base_pkg, &head_pkg);
            if json_output {
                let mut out = serde_json::to_string_pretty(&ContractDiffJsonReport {
                    schema: "kayo-diff-contract/1",
                    diff: &diff,
                })?;
                out.push('\n');
                return Ok((true, out));
            }
            Ok((true, diff.render()))
        }
        DiffCommand::SpecCorpus(args) => {
            crate::lsp_cmd::validate_ide_sandbox(args.sandbox)?;
            let report = crate::inspect_diff::run_diff_spec_with_options(
                &args.old_spec,
                &args.new_spec,
                &args.corpus,
                crate::inspect_diff::DiffSpecOptions {
                    grammar: args.grammar.as_deref(),
                    handler: args.handler.as_deref(),
                    sandbox: args.sandbox,
                    wasm_fuel: args.wasm_fuel,
                    wasm_max_memory_bytes: args.wasm_max_memory_bytes,
                    new_loaded: None,
                    workspace_root: None,
                },
            )?;
            let rendered = crate::inspect_diff::render_diff_spec_report(&report, json_output)?;
            Ok((true, rendered))
        }
    }
}

#[derive(Debug, Serialize)]
struct SemanticDiffReport {
    schema: &'static str,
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
        load_core_at_rev(&args.after, &args.before)?
    } else {
        let before_path = PathBuf::from(&args.before);
        let core = load_core_path(&before_path)?;
        (args.before.clone(), core)
    };

    let before_table = before_core.digest_table();
    let after_table = after_core.digest_table();
    let blast = measure_blast_radius(&before_table, &after_table);
    let fmt_key = |k: &kayo_dsl::lang::core_ir::DeclKey| format!("{:?}::{}", k.0, k.1);
    let added_keys: BTreeSet<_> = after_table
        .defs
        .keys()
        .filter(|k| !before_table.defs.contains_key(*k))
        .collect();
    let changed = |keys: &BTreeSet<kayo_dsl::lang::core_ir::DeclKey>| -> Vec<String> {
        keys.iter()
            .filter(|k| !added_keys.contains(k))
            .map(fmt_key)
            .collect()
    };

    let report = SemanticDiffReport {
        schema: "kayo-diff-semantic/1",
        before_label,
        after_label: args.after.display().to_string(),
        world1_changed: before_table.world1_digest != after_table.world1_digest,
        before_world1_digest: before_table.world1_digest.to_string(),
        after_world1_digest: after_table.world1_digest.to_string(),
        interface_changed: changed(&blast.interface_changed),
        semantic_changed: changed(&blast.semantic_changed),
        transitive_changed: changed(&blast.transitive_changed),
        added: added_keys.iter().copied().map(fmt_key).collect(),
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

fn invalid(context: impl std::fmt::Display, err: impl std::fmt::Display) -> CliError {
    CliError::InvalidArgument(format!("{context}: {err}"))
}

/// Resolves a `.kayo` file, `kayo.toml`, or project directory to its entry `.kayo` file.
fn resolve_entry(path: &Path) -> Result<PathBuf, CliError> {
    if (path.is_dir() && path.join("kayo.toml").is_file())
        || path.file_name().is_some_and(|n| n == "kayo.toml")
    {
        return KayoManifest::load(path)
            .map(|m| m.entry_path())
            .map_err(|e| invalid(path.display(), e));
    }
    if path.is_dir() {
        return Ok(path.join("main.kayo"));
    }
    Ok(path.to_path_buf())
}

fn load_core_path(path: &Path) -> Result<Box<CoreProgram>, CliError> {
    let entry = resolve_entry(path)?;
    let (_, core) = load_and_elaborate_with_overrides(&entry, &BTreeMap::new())
        .map_err(|e| invalid(path.display(), e))?;
    Ok(Box::new(core))
}

/// Elaborates the `after` entry as it existed at `rev`, reading the entry and its whole import
/// closure from that revision's tree; a module missing at `rev` is an error, never a silent
/// fallback to the working tree.
fn load_core_at_rev(after: &Path, rev: &str) -> Result<(String, Box<CoreProgram>), CliError> {
    let entry = resolve_entry(after)?
        .canonicalize()
        .map_err(|e| invalid(after.display(), e))?;
    let top = git_toplevel(entry.parent().unwrap_or_else(|| Path::new(".")))?;
    let entry_rel = entry
        .strip_prefix(&top)
        .map_err(|_| invalid(entry.display(), format!("not inside git work tree `{}`", top.display())))?
        .to_path_buf();
    let mut provider = GitRevSourceProvider::new(&top, rev).map_err(|e| invalid("kayo diff --git", e))?;
    let overrides = collect_import_closure(&mut provider, &top, &entry_rel)?;
    let label = format!("{rev}:{}", entry_rel.to_string_lossy().replace('\\', "/"));
    let (_, core) = load_and_elaborate_with_overrides(&entry, &overrides).map_err(|e| invalid(&label, e))?;
    Ok((label, Box::new(core)))
}

/// Reads `entry_rel` and every module it transitively imports from `provider`, keyed by the
/// absolute path the loader probes (`<dir of importer>/<module>.kayo` under `top`).
fn collect_import_closure(
    provider: &mut impl SourceProvider,
    top: &Path,
    entry_rel: &Path,
) -> Result<BTreeMap<PathBuf, String>, CliError> {
    let mut overrides = BTreeMap::new();
    let mut queue = vec![entry_rel.to_path_buf()];
    while let Some(rel) = queue.pop() {
        let abs = top.join(&rel);
        if overrides.contains_key(&abs) {
            continue;
        }
        let bytes = provider
            .read_required(&rel)
            .map_err(|e| invalid("kayo diff --git", e))?;
        let src = String::from_utf8(bytes).map_err(|_| invalid(rel.display(), format!("not UTF-8 in {}", provider.describe())))?;
        if let Ok(program) = parse_program(&src) {
            let dir = rel.parent().unwrap_or_else(|| Path::new(""));
            for item in &program.items {
                if let TopItem::Import { module, .. } = item {
                    queue.push(dir.join(format!("{module}.kayo")));
                }
            }
        }
        overrides.insert(abs, src);
    }
    Ok(overrides)
}

fn git_toplevel(dir: &Path) -> Result<PathBuf, CliError> {
    let out = kayo_process::run(
        &kayo_process::ProcessSpec::new("git")
            .arg("-C")
            .arg(dir)
            .args(["rev-parse", "--show-toplevel"]),
    )
    .map_err(|e| invalid("git rev-parse", e))?;
    if !out.success() {
        return Err(invalid(
            format!("kayo diff --git: `{}`", dir.display()),
            format!("not inside a git work tree: {}", out.stderr_lossy().trim()),
        ));
    }
    let root = PathBuf::from(out.stdout_lossy().trim_end_matches(['\n', '\r']));
    root.canonicalize().map_err(|e| invalid(root.display(), e))
}

#[cfg(test)]
mod tests {
    use super::{DiffArgs, collect_import_closure, run};
    use kayo_process::{FsSourceProvider, ProcessSpec};
    use std::fs;
    use std::path::{Path, PathBuf};
    use tempfile::tempdir;

    fn git(dir: &Path, args: &[&str]) -> bool {
        kayo_process::run(
            &ProcessSpec::new("git")
                .arg("-C")
                .arg(dir)
                .args(["-c", "user.name=kayo", "-c", "user.email=kayo@example.invalid"])
                .args(["-c", "commit.gpgsign=false"])
                .args(args),
        )
        .is_ok_and(|out| out.success())
    }

    #[test]
    fn import_closure_is_read_from_the_provider_and_missing_modules_fail_closed() {
        let dir = tempdir().expect("tempdir");
        let top = dir.path();
        fs::create_dir(top.join("src")).expect("mkdir");
        fs::write(top.join("src/main.kayo"), "import mid::{g};\nfn f(n: Int) -> Int { g(n) }\n").expect("main");
        fs::write(top.join("src/mid.kayo"), "import leaf::{h};\npub fn g(n: Int) -> Int { h(n) }\n").expect("mid");
        fs::write(top.join("src/leaf.kayo"), "pub fn h(n: Int) -> Int { n }\n").expect("leaf");
        let mut provider = FsSourceProvider::new(top);
        let overrides = collect_import_closure(&mut provider, top, Path::new("src/main.kayo")).expect("closure");
        let keys: Vec<PathBuf> = overrides.keys().cloned().collect();
        assert_eq!(
            keys,
            vec![top.join("src/leaf.kayo"), top.join("src/main.kayo"), top.join("src/mid.kayo")]
        );

        fs::remove_file(top.join("src/leaf.kayo")).expect("rm leaf");
        let err = collect_import_closure(&mut provider, top, Path::new("src/main.kayo"))
            .expect_err("missing module must not fall back");
        assert!(err.to_string().contains("leaf.kayo"), "{err}");
    }

    #[test]
    fn git_diff_loads_imported_modules_from_the_revision() {
        let dir = tempdir().expect("tempdir");
        let top = dir.path();
        if !git(top, &["init", "-q"]) {
            return;
        }
        let main = top.join("main.kayo");
        fs::write(&main, "import helper::{visible};\nfn entry(n: Int) -> Int { visible(n) }\n").expect("main");
        fs::write(top.join("helper.kayo"), "pub fn visible(n: Int) -> Int { n + 1 }\n").expect("helper");
        assert!(git(top, &["add", "-A"]) && git(top, &["commit", "-q", "-m", "base"]));

        let args = DiffArgs {
            before: "HEAD".to_owned(),
            after: main.clone(),
            git: true,
        };
        let (_, same) = run(&args, false).expect("diff HEAD unchanged");
        assert!(same.contains("UNCHANGED"), "{same}");

        fs::write(
            top.join("helper.kayo"),
            "pub fn visible(n: Int) -> Int { n + 2 }\npub fn fresh(n: Int) -> Int { n }\n",
        )
        .expect("helper edit");
        let (_, json) = run(&args, true).expect("diff HEAD changed");
        let report: serde_json::Value = serde_json::from_str(&json).expect("json");
        let list = |key: &str| -> Vec<String> {
            report[key]
                .as_array()
                .map(|a| a.iter().filter_map(|v| v.as_str().map(str::to_owned)).collect())
                .unwrap_or_default()
        };
        assert_eq!(report["world1_changed"], true, "{json}");
        assert!(list("semantic_changed").iter().any(|k| k.ends_with("::visible")), "{json}");
        assert!(list("added").iter().any(|k| k.ends_with("::fresh")), "{json}");
        for key in ["interface_changed", "semantic_changed", "transitive_changed"] {
            assert!(!list(key).iter().any(|k| k.ends_with("::fresh")), "added key leaked into {key}: {json}");
        }

        fs::write(
            top.join("main.kayo"),
            "import helper::{visible};\nimport extra::{more};\nfn entry(n: Int) -> Int { visible(more(n)) }\n",
        )
        .expect("main edit");
        fs::write(top.join("extra.kayo"), "pub fn more(n: Int) -> Int { n }\n").expect("extra");
        let (_, still_ok) = run(&args, false).expect("rev closure ignores working-tree-only modules");
        assert!(still_ok.contains("CHANGED"), "{still_ok}");
    }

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
