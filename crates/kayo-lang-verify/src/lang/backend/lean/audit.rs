//! Pinned Lean 4.37 verification via `lake check`, `lake comparator`, and streaming
//! `leanexport` NDJSON policy enforcement.
//!
//! Untrusted `.olean` files are never loaded into an in-process Lean verifier:
//! - `lake check [--paranoid] --json` builds, exports via `leanexport`, replays through Lean's
//!   kernel (and all bundled external checkers under `--paranoid`), and verifies axioms.
//! - `lake comparator --config <json> [--paranoid] --json` checks theorem statement preservation
//!   and axioms in an isolated kernel.
//! - A streaming Rust NDJSON pass over `leanexport` enforces Kayo's totality and isolation policy
//!   (no user-defined `opaque`, `partial`, `unsafe`, or `KoreLean` imports in user proof packages).

mod inputs;
pub use inputs::package_digest;

use super::TOOLCHAIN;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, BufRead as _, BufReader, Error};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Environment variable that explicitly opts into `lake check/comparator --inadvisably-no-sandbox`
/// for nested Linux sandbox environments where `bwrap` cannot create user namespaces.
pub const KAYO_LEAN_NO_SANDBOX_ENV: &str = "KAYO_LEAN_NO_SANDBOX";

/// Permitted standard Lean 4 kernel axioms.
pub const PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// All 6 pinned kernel checkers required when `lake check --paranoid` runs.
pub const PARANOID_CHECKERS: [&str; 6] = [
    "Lean default",
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
];

/// Operation on a pinned Lake package.
#[derive(Clone, Copy, Debug)]
pub enum Mode<'a> {
    /// Compile only, optionally enabling Lean's profiler (`--heartbeats`).
    Build(bool),
    /// Run `lake check [--paranoid] --json` plus the Rust `leanexport` policy pass.
    Audit {
        /// When true, also run bundled external checkers (`leanchecker-paranoid`, `lean4lean`,
        /// `nanoda`, `con-leche`, `con-ron`).
        paranoid: bool,
    },
    /// Run `lake comparator --config <path> [--paranoid] --json` plus the Rust `leanexport` policy pass.
    Compare {
        /// Path to a `comparator.json` manifest.
        config: &'a Path,
        /// When true, also run bundled external checkers.
        paranoid: bool,
    },
}

/// Package-level audit policy flags.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AuditPolicy {
    /// Allow `KoreLean.*` imports (true for `kayo-bridge` and `kore-in-lean`, false for user specs).
    pub allow_kore_lean: bool,
}

/// Structured outcome from a `lake check` / `lake comparator` + `leanexport` audit.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, Deserialize)]
pub struct AuditSummary {
    /// Top-level `judgement` from Lake (`"accepted"` on success).
    pub judgement: String,
    /// Whether Lake executed inside its `bwrap` sandbox (`report.sandboxed`).
    pub sandboxed: bool,
    /// Whether `--paranoid` external checkers were executed.
    pub paranoid: bool,
    /// Axioms reported by `lake check` / permitted by `lake comparator`.
    pub axioms: Vec<String>,
    /// Names of kernels that returned `"success"`.
    pub kernels: Vec<String>,
    /// Number of Lean source modules discovered in the package.
    pub modules: usize,
    /// Number of exported package theorems counted from `leanexport`.
    pub theorems: usize,
    /// Package declarations present in the export replayed by `lake check`.
    #[serde(default)]
    pub theorem_names: Vec<String>,
    /// Human-readable one-line summary for CLI/test logs.
    pub summary_line: String,
}

#[derive(Debug, Deserialize)]
struct LakeCheckJson {
    #[expect(dead_code, reason = "deserialized for schema validation")]
    version: String,
    sandboxed: bool,
    judgement: String,
    report: LakeCheckReportBody,
}

#[derive(Debug, Deserialize)]
struct LakeCheckReportBody {
    resolve_dependencies: StepOutcome,
    build_report: StepOutcome,
    check_axioms: StepOutcome,
    kernel_reports: BTreeMap<String, StepOutcome>,
}

#[derive(Debug, Deserialize)]
struct LakeComparatorJson {
    #[expect(dead_code, reason = "deserialized for schema validation")]
    version: String,
    sandboxed: bool,
    judgement: String,
    report: LakeComparatorReportBody,
}

#[derive(Debug, Deserialize)]
struct LakeComparatorReportBody {
    resolve_dependencies: StepOutcome,
    build_challenge: StepOutcome,
    export_challenge: StepOutcome,
    export_solution: StepOutcome,
    build_solution: StepOutcome,
    compare_statements: StepOutcome,
    check_axioms: StepOutcome,
    kernel_reports: BTreeMap<String, StepOutcome>,
    config: LakeComparatorConfigEcho,
}

#[derive(Debug, Deserialize)]
struct LakeComparatorConfigEcho {
    solution_module: String,
    permitted_axioms: Vec<String>,
    theorem_names: Vec<String>,
}

#[derive(Debug, Deserialize)]
struct StepOutcome {
    judgement: String,
    #[serde(default)]
    output: serde_json::Value,
}

impl StepOutcome {
    fn detail(&self) -> String {
        if let Some(s) = self
            .output
            .get("str")
            .and_then(|v| v.get("string"))
            .and_then(serde_json::Value::as_str)
        {
            return s.to_owned();
        }
        if let Some(proc_obj) = self.output.get("proc") {
            let out = proc_obj
                .get("stdout")
                .and_then(serde_json::Value::as_str)
                .unwrap_or_default();
            let err = proc_obj
                .get("stderr")
                .and_then(serde_json::Value::as_str)
                .unwrap_or_default();
            return format!("{out}{err}").trim().to_owned();
        }
        String::new()
    }
}

/// Whether the current verification request requires Lake sandbox evidence.
#[must_use]
pub fn sandbox_required() -> bool {
    !std::env::var(KAYO_LEAN_NO_SANDBOX_ENV)
        .is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

fn check_toolchain(dir: &Path) -> io::Result<()> {
    let actual = fs::read_to_string(dir.join("lean-toolchain"))?;
    if actual.trim() != TOOLCHAIN {
        return Err(Error::other(format!(
            "expected toolchain {TOOLCHAIN}, found {}",
            actual.trim()
        )));
    }
    Ok(())
}

/// Discover Lean modules, including declared source roots under the package tools directory
/// and declared source roots outside the package.
pub(crate) fn collect_modules(dir: &Path, prefix: &str, out: &mut Vec<String>) -> io::Result<()> {
    collect_module_tree(dir, prefix, true, out)?;
    for root in inputs::extra_source_roots(dir)? {
        collect_module_tree(&root, "", false, out)?;
    }
    Ok(())
}

fn collect_module_tree(
    dir: &Path,
    prefix: &str,
    skip_tools: bool,
    out: &mut Vec<String>,
) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if name == ".lake"
            || name == ".git"
            || name == "lakefile.lean"
            || (skip_tools && name == "tools")
        {
            continue;
        }
        if entry.file_type()?.is_symlink() && path.is_dir() {
            return Err(Error::other("unsupported linked Lean directory"));
        }
        if entry.file_type()?.is_dir() {
            // A nested directory containing its own lakefile is a separate Lake subpackage
            // (e.g. `Spec/` in `kayo certify`); its own manifest defines its module roots, so
            // do not prefix its files as `<dir>.<file>` in the parent package.
            if path.join("lakefile.lean").is_file() || path.join("lakefile.toml").is_file() {
                continue;
            }
            collect_module_tree(&path, &format!("{prefix}{name}."), false, out)?;
        } else if let Some(stem) = name.strip_suffix(".lean") {
            let module = format!("{prefix}{stem}");
            if module.split('.').any(|s| {
                s.is_empty()
                    || !s
                        .chars()
                        .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
            }) {
                return Err(Error::other(format!(
                    "unsupported Lean module path {}",
                    path.display()
                )));
            }
            out.push(module);
        }
    }
    Ok(())
}

fn uses_sources_config(dir: &Path) -> bool {
    fs::read_to_string(dir.join("lakefile.lean"))
        .is_ok_and(|src| src.contains("get_config? sources"))
}

fn checked_output(output: &kayo_process::ProcessOutput, label: &str) -> io::Result<String> {
    let text = format!("{}{}", output.stdout_lossy(), output.stderr_lossy());
    if output.success() {
        Ok(text)
    } else {
        Err(Error::other(format!(
            "{label} failed ({}): {text}",
            output.status
        )))
    }
}

fn proc_err(err: kayo_process::ProcessError) -> io::Error {
    Error::other(err)
}

/// Builds a `lake` subprocess pinned to [`TOOLCHAIN`], so an inherited `ELAN_TOOLCHAIN` can never
/// override the package's `lean-toolchain`.
pub(crate) fn lake_command() -> kayo_process::ProcessSpec {
    kayo_process::ProcessSpec::new("lake").env("ELAN_TOOLCHAIN", TOOLCHAIN)
}

/// Initialize a fresh Lake package before sealing its source and dependency fingerprint.
///
/// # Errors
/// Returns the same toolchain, target coverage and build errors as a live audit.
pub fn initialize_manifest(dir: &Path) -> io::Result<()> {
    if dir.join("lake-manifest.json").try_exists()? {
        return Ok(());
    }
    check_toolchain(dir)?;
    let mut modules = Vec::new();
    collect_modules(dir, "", &mut modules)?;
    modules.sort();
    verify_all_modules_are_default_targets(dir, &modules)?;
    ensure_lake_manifest(dir, &modules)
}

fn ensure_lake_manifest(dir: &Path, modules: &[String]) -> io::Result<()> {
    if dir.join("lake-manifest.json").try_exists()? {
        return Ok(());
    }
    let mut spec = lake_command()
        .current_dir(dir)
        .timeout(std::time::Duration::from_secs(600));
    if uses_sources_config(dir) && !modules.is_empty() {
        spec = spec
            .arg("-R")
            .arg(format!("-Ksources={}", modules.join(",")));
    }
    let out = spec.arg("build").run().map_err(proc_err)?;
    checked_output(&out, "lake build (manifest initialization)")?;
    Ok(())
}

/// Build exactly `targets` from their current sources.
///
/// The default targets of a package can omit a module, and an omitted module keeps whatever
/// `.olean` an earlier build left behind. Naming every audited module makes Lake rebuild each
/// one whose source changed, and fail for a module that no library of the package owns, before
/// `leanexport` reads it. `sources` is the full module list of a `-Ksources` configuration.
fn build_modules(
    dir: &Path,
    sources: &[String],
    targets: &[String],
    label: &str,
) -> io::Result<()> {
    if targets.is_empty() {
        return Err(Error::other("no Lean modules found to audit"));
    }
    let mut spec = lake_command()
        .current_dir(dir)
        .timeout(std::time::Duration::from_secs(600));
    if uses_sources_config(dir) && !sources.is_empty() {
        spec = spec
            .arg("-R")
            .arg(format!("-Ksources={}", sources.join(",")));
    }
    let out = spec
        .arg("build")
        .args(module_targets(targets))
        .run()
        .map_err(proc_err)?;
    checked_output(&out, label)?;
    Ok(())
}

/// Lake target specifiers that select the Lean artifacts of each module.
fn module_targets(modules: &[String]) -> Vec<String> {
    modules.iter().map(|module| format!("+{module}")).collect()
}

fn parse_lake_json<T: for<'de> Deserialize<'de>>(stdout: &str, label: &str) -> io::Result<T> {
    let trimmed = stdout.trim();
    if let Ok(parsed) = serde_json::from_str::<T>(trimmed) {
        return Ok(parsed);
    }
    // Lake occasionally emits info lines before the final JSON document.
    for (idx, _) in trimmed.match_indices("{\"version\"") {
        if let Ok(parsed) = serde_json::from_str::<T>(&trimmed[idx..]) {
            return Ok(parsed);
        }
    }
    Err(Error::other(format!(
        "{label} did not emit a valid JSON report:\n{trimmed}"
    )))
}

fn format_sandbox_hint(output: &kayo_process::ProcessOutput, label: &str) -> Error {
    let stdout = output.stdout_lossy();
    let stderr = output.stderr_lossy();
    let combined = format!("{stdout}{stderr}");
    if output.status.code() == Some(2)
        && (combined.contains("bwrap") || combined.contains("Creating new namespace failed"))
    {
        return Error::other(format!(
            "{label} could not start bwrap user namespace (exit 2). \
             In nested Linux sandboxes, set {KAYO_LEAN_NO_SANDBOX_ENV}=1 explicitly to run with \
             --inadvisably-no-sandbox.\n{combined}"
        ));
    }
    Error::other(format!("{label} failed ({}):\n{combined}", output.status))
}

fn parse_axioms_string(detail: &str) -> Vec<String> {
    let body = detail
        .trim()
        .strip_prefix("Uses axioms:")
        .unwrap_or(detail.trim());
    let mut out: Vec<String> = body
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty() && !s.eq_ignore_ascii_case("none"))
        .map(ToOwned::to_owned)
        .collect();
    out.sort();
    out.dedup();
    out
}

/// Stdlib roots whose exact `opaque` constants are permitted in an exported proof package.
const STDLIB_OPAQUE_ROOTS: [&str; 3] = ["Init", "Std", "Lean"];

/// Exact set of `opaque` constant names exported by `Init`, `Std` and `Lean` under the pinned
/// toolchain.
///
/// Lean's kernel forbids duplicate constant declarations, so a user `opaque` or `partial def`
/// (which elaborates to a kernel `opaque`) can never share an exact name with this set, even when
/// it is declared as `Std.loop` or generated by `macro_rules`.
/// Only a successful export is memoized; a failed export is retried by the next caller.
fn stdlib_opaques(dir: &Path) -> io::Result<&'static BTreeSet<String>> {
    static STDLIB_OPAQUES: OnceLock<BTreeSet<String>> = OnceLock::new();
    if let Some(set) = STDLIB_OPAQUES.get() {
        return Ok(set);
    }
    let roots = STDLIB_OPAQUE_ROOTS.map(str::to_owned);
    let set = collect_export_opaques(dir, &roots)?;
    Ok(STDLIB_OPAQUES.get_or_init(|| set))
}

fn collect_export_opaques(dir: &Path, modules: &[String]) -> io::Result<BTreeSet<String>> {
    let mut child = kayo_process::StreamingChild::spawn(
        &lake_command()
            .current_dir(dir)
            .args(["env", "leanexport"])
            .args(modules)
            .stderr_mode(kayo_process::StderrMode::Piped),
    )
    .map_err(proc_err)?;
    let stdout = child
        .take_stdout()
        .ok_or_else(|| Error::other("missing leanexport stdout pipe"))?;
    let stderr = child.take_stderr();
    let err_thread = std::thread::spawn(move || {
        let mut buf = String::new();
        if let Some(mut s) = stderr {
            let _ = std::io::Read::read_to_string(&mut s, &mut buf);
        }
        buf
    });
    let mut opaques = BTreeSet::new();
    let mut names = BTreeMap::<u64, String>::new();
    names.insert(0, String::new());
    for line in BufReader::new(stdout).lines() {
        let line = line?;
        if line.is_empty() || line.starts_with("{\"ie\":") || line.starts_with("{\"il\":") {
            continue;
        }
        let val: serde_json::Value = serde_json::from_str(&line)
            .map_err(|e| Error::other(format!("malformed leanexport NDJSON: {e}")))?;
        record_export_name(&val, &mut names);
        if let Some(op) = val.get("opaque")
            && let Some(id) = op.get("name").and_then(serde_json::Value::as_u64)
            && let Some(name) = names.get(&id)
        {
            opaques.insert(name.clone());
        }
    }
    let status = child.wait()?;
    let stderr_text = err_thread.join().unwrap_or_default();
    if !status.success() {
        return Err(Error::other(format!(
            "leanexport {modules:?} failed ({status}): {stderr_text}"
        )));
    }
    Ok(opaques)
}

fn record_export_name(val: &serde_json::Value, names: &mut BTreeMap<u64, String>) {
    let Some(id) = val.get("in").and_then(serde_json::Value::as_u64) else {
        return;
    };
    if let Some(s) = val.get("str")
        && let (Some(pre), Some(seg)) = (
            s.get("pre").and_then(serde_json::Value::as_u64),
            s.get("str").and_then(serde_json::Value::as_str),
        )
    {
        let full = match names.get(&pre) {
            Some(p) if !p.is_empty() => format!("{p}.{seg}"),
            _ => seg.to_owned(),
        };
        names.insert(id, full);
    } else if let Some(n) = val.get("num")
        && let (Some(pre), Some(seg)) = (
            n.get("pre").and_then(serde_json::Value::as_u64),
            n.get("i").and_then(serde_json::Value::as_u64),
        )
    {
        let full = match names.get(&pre) {
            Some(p) if !p.is_empty() => format!("{p}.{seg}"),
            _ => seg.to_string(),
        };
        names.insert(id, full);
    }
}

fn is_stdlib_namespace(name: &str) -> bool {
    const STDLIB_ROOTS: &[&str] = &[
        "Init", "Std", "Lean", "Lake", "Nat", "Int", "Bool", "Char", "String", "Substring",
        "List", "Array", "ByteArray", "Float", "Float32", "FloatArray", "Option", "Sum", "Prod",
        "PProd", "MProd", "Sigma", "PSigma", "Subtype", "Quot", "Quotient", "Eq", "HEq", "And",
        "Or", "Not", "Iff", "Exists", "Decidable", "UInt8", "UInt16", "UInt32", "UInt64", "USize",
        "Int8", "Int16", "Int32", "Int64", "ISize", "BitVec", "Fin", "IO", "BaseIO", "EIO", "EST",
        "ST", "Task", "System", "WellFounded", "Acc", "Empty", "PEmpty", "Unit", "PUnit", "ULift",
        "PLift", "Classical", "Function", "Functor", "Applicative", "Monad", "Bind", "Pure",
        "StateT", "ReaderT", "Except", "ExceptT", "Id", "BEq", "LawfulBEq", "Ord", "Hashable",
        "Repr", "ToString", "Inhabited", "Nonempty", "Lean", "KayoPrelude", "_private",
    ];
    let root = name.split('.').next().unwrap_or(name);
    STDLIB_ROOTS.contains(&root)
}

fn check_export_record(
    val: &serde_json::Value,
    names: &BTreeMap<u64, String>,
    mut check_opaque: impl FnMut(&str, &mut Vec<String>),
    policy: AuditPolicy,
    violations: &mut Vec<String>,
    mut record_theorem: impl FnMut(&str),
) {
    let resolve = |obj: &serde_json::Value| {
        obj.get("name")
            .and_then(serde_json::Value::as_u64)
            .and_then(|id| names.get(&id))
            .map_or("<unknown>", String::as_str)
    };
    if let Some(def) = val.get("def") {
        let name = resolve(def);
        if !policy.allow_kore_lean && name.starts_with("KoreLean.") {
            violations.push(format!("forbidden KoreLean import `{name}`"));
        }
        if def.get("safety").and_then(serde_json::Value::as_str) != Some("safe") {
            violations.push(format!(
                "non-safe definition `{name}` (safety={:?})",
                def.get("safety")
            ));
        }
    } else if let Some(op) = val.get("opaque") {
        let name = resolve(op);
        if !policy.allow_kore_lean && name.starts_with("KoreLean.") {
            violations.push(format!("forbidden KoreLean import `{name}`"));
        }
        let allowed_kore_repr = policy.allow_kore_lean && name.starts_with("KoreLean.instRepr");
        if !allowed_kore_repr {
            check_opaque(name, violations);
        }
    } else if let Some(ind) = val.get("inductive") {
        for field in ["types", "ctors", "recs"] {
            for item in ind
                .get(field)
                .and_then(serde_json::Value::as_array)
                .into_iter()
                .flatten()
            {
                let name = resolve(item);
                if !policy.allow_kore_lean && name.starts_with("KoreLean.") {
                    violations.push(format!("forbidden KoreLean import `{name}`"));
                }
                if item
                    .get("isUnsafe")
                    .and_then(serde_json::Value::as_bool)
                    .unwrap_or(false)
                {
                    violations.push(format!("unsafe inductive declaration `{name}`"));
                }
            }
        }
    } else if let Some(thm) = val.get("thm") {
        let name = resolve(thm);
        if !policy.allow_kore_lean && name.starts_with("KoreLean.") {
            violations.push(format!("forbidden KoreLean import `{name}`"));
        }
        if !is_stdlib_namespace(name) && !name.contains("._") {
            record_theorem(name);
        }
    }
}

/// Streaming Rust NDJSON pass over `leanexport` output enforcing Kayo's totality and isolation policy.
///
/// Rejects:
/// - Any `def` with `safety != "safe"` (`unsafe` or `partial`)
/// - Any `inductive` / `ctor` / `rec` with `isUnsafe == true`
/// - Any `opaque` whose exact name is not exported by the pinned `Init`/`Std`/`Lean` libraries
///   (catches `opaque` and `partial def`, even when named `Std.*` or generated by `macro_rules`)
/// - Any `KoreLean.*` declaration when `policy.allow_kore_lean == false`
///
/// Returns the declared package theorems found in the export.
fn verify_leanexport_policy(
    dir: &Path,
    modules: &[String],
    policy: AuditPolicy,
) -> io::Result<Vec<String>> {
    if modules.is_empty() {
        return Err(Error::other("no Lean modules found to audit"));
    }
    let stdlib = stdlib_opaques(dir)?;
    let mut child = kayo_process::StreamingChild::spawn(
        &lake_command()
            .current_dir(dir)
            .args(["env", "leanexport"])
            .args(modules)
            .stderr_mode(kayo_process::StderrMode::Piped),
    )
    .map_err(proc_err)?;
    let stdout = child
        .take_stdout()
        .ok_or_else(|| Error::other("missing leanexport stdout pipe"))?;
    let stderr = child.take_stderr();
    let err_thread = std::thread::spawn(move || {
        let mut buf = String::new();
        if let Some(mut s) = stderr {
            let _ = std::io::Read::read_to_string(&mut s, &mut buf);
        }
        buf
    });
    let mut names = BTreeMap::<u64, String>::new();
    names.insert(0, String::new());
    let mut violations = Vec::new();
    let declared = discover_package_theorems(dir)?;
    let mut package_theorems = BTreeSet::new();

    for line in BufReader::new(stdout).lines() {
        let line = line?;
        if line.is_empty() || line.starts_with("{\"ie\":") || line.starts_with("{\"il\":") {
            continue;
        }
        let val: serde_json::Value = serde_json::from_str(&line)
            .map_err(|e| Error::other(format!("malformed leanexport NDJSON: {e}")))?;
        record_export_name(&val, &mut names);
        check_export_record(
            &val,
            &names,
            |name, violations| {
                if !stdlib.contains(name) {
                    violations.push(format!("non-total opaque/partial declaration `{name}`"));
                }
            },
            policy,
            &mut violations,
            |name| {
                if declared.contains(name) {
                    package_theorems.insert(name.to_owned());
                }
            },
        );
    }

    let status = child.wait()?;
    let stderr_text = err_thread.join().unwrap_or_default();
    if !status.success() {
        return Err(Error::other(format!(
            "leanexport policy pass failed ({status}): {stderr_text}"
        )));
    }
    if !violations.is_empty() {
        violations.truncate(10);
        return Err(Error::other(format!(
            "Lean totality/isolation policy rejected package:\n  - {}",
            violations.join("\n  - ")
        )));
    }
    Ok(package_theorems.into_iter().collect())
}

/// Comment- and string-literal-aware source scan rejecting `@[implemented_by ...]` (which lives
/// outside the Lean kernel export and only affects compiled native codegen) and rejecting
/// user declarations placed inside reserved `Init`/`Std`/`Lean` namespaces.
fn scan_implemented_by(dir: &Path) -> io::Result<()> {
    let mut files = Vec::new();
    collect_lean_files(dir, &mut files)?;
    for path in files {
        let src = fs::read_to_string(&path)?;
        if contains_code_token(&src, "implemented_by") {
            return Err(Error::other(format!(
                "{} contains forbidden `implemented_by` attribute",
                path.display()
            )));
        }
        if declares_reserved_namespace(&src) {
            return Err(Error::other(format!(
                "{} declares into a reserved stdlib namespace (`Init`, `Std`, or `Lean`)",
                path.display()
            )));
        }
    }
    Ok(())
}

const DECLARATION_KEYWORDS: [&str; 11] = [
    "def",
    "theorem",
    "lemma",
    "abbrev",
    "opaque",
    "axiom",
    "instance",
    "structure",
    "inductive",
    "class",
    "example",
];

fn is_reserved_root(name: &str) -> bool {
    let name = name.strip_prefix("_root_.").unwrap_or(name);
    matches!(name.split('.').next(), Some("Init" | "Std" | "Lean"))
}

/// Returns `true` when `src` opens an `Init`/`Std`/`Lean` namespace or declares a qualified
/// `Init.*`/`Std.*`/`Lean.*` (optionally `_root_.`-prefixed) top-level name.
fn declares_reserved_namespace(src: &str) -> bool {
    let stripped = strip_comments_and_strings(src);
    let tokens: Vec<&str> = stripped.split_whitespace().collect();
    tokens.windows(2).enumerate().any(|(i, pair)| {
        let [keyword, name] = pair else {
            return false;
        };
        if *keyword == "namespace" {
            return is_reserved_root(name);
        }
        let derived = *keyword == "instance" && i > 0 && tokens[i - 1] == "deriving";
        DECLARATION_KEYWORDS.contains(keyword)
            && !derived
            && name.contains('.')
            && is_reserved_root(name)
    })
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    inputs::collect_inputs(dir, out)?;
    out.retain(|path| {
        path.extension().is_some_and(|e| e == "lean") && !path.ends_with("lakefile.lean")
    });
    Ok(())
}

fn strip_comments_and_strings(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut i = 0_usize;
    let mut block_depth = 0_usize;
    let mut code = String::with_capacity(src.len());
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            code.push('\n');
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            code.push(' ');
            i += 2;
            continue;
        }
        if bytes[i] == b'"' {
            code.push(' ');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        let ch = src[i..].chars().next().expect("remaining source");
        code.push(ch);
        i += ch.len_utf8();
    }
    code
}

fn contains_code_token(src: &str, needle: &str) -> bool {
    let code = strip_comments_and_strings(src);
    code.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|tok| tok == needle)
}

fn verify_all_modules_are_default_targets(dir: &Path, modules: &[String]) -> io::Result<()> {
    let mut top_roots = BTreeSet::new();
    for m in modules {
        let root = m.split('.').next().unwrap_or(m);
        top_roots.insert(root);
    }
    let lakefile_lean = dir.join("lakefile.lean");
    let lakefile_toml = dir.join("lakefile.toml");
    let manifest_text = if lakefile_lean.is_file() {
        fs::read_to_string(&lakefile_lean)?
    } else if lakefile_toml.is_file() {
        fs::read_to_string(&lakefile_toml)?
    } else {
        return Err(Error::other(format!(
            "missing lakefile.lean or lakefile.toml in {}",
            dir.display()
        )));
    };

    // Collect every identifier referenced by a `@[default_target]` / `defaultTargets` declaration.
    let mut missing = Vec::new();
    for root in top_roots {
        let covered = if lakefile_lean.is_file() {
            // Check if `@[default_target]` precedes a declaration mentioning `root` (as lib name,
            // root, or glob), e.g. `lean_lib Spec`, `lean_lib KayoBridgeExamples where globs := #[.submodules `examples]`.
            lakefile_lean_covers_root(&manifest_text, root)
        } else {
            // In lakefile.toml, check that `root` appears either directly in `defaultTargets` or
            // as `root = "<root>"` for an entry whose `name` is in `defaultTargets`.
            lakefile_toml_covers_root(&manifest_text, root)
        };
        if !covered {
            missing.push(root);
        }
    }
    if !missing.is_empty() {
        return Err(Error::other(format!(
            "untracked Lean module root(s) not covered by any @[default_target] in {}: {}",
            dir.display(),
            missing.join(", ")
        )));
    }
    Ok(())
}

fn lakefile_lean_covers_root(src: &str, root: &str) -> bool {
    let blocks: Vec<&str> = src.split("@[default_target]").skip(1).collect();
    for block in blocks {
        // Stop at the next top-level `lean_lib` / `lean_exe` without `@[default_target]`,
        // or check up to the first blank-line-separated non-indented declaration.
        let mut decl = String::new();
        let mut started = false;
        for line in block.lines() {
            let trimmed = line.trim();
            if started
                && !line.starts_with(' ')
                && !line.starts_with('\t')
                && !trimmed.is_empty()
                && !trimmed.starts_with("--")
            {
                break;
            }
            if !trimmed.is_empty() {
                started = true;
            }
            decl.push_str(line);
            decl.push('\n');
        }
        let has_token = decl
            .split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '\'')))
            .any(|tok| tok == root);
        if has_token {
            return true;
        }
    }
    false
}

fn lakefile_toml_covers_root(src: &str, root: &str) -> bool {
    let Ok(val) = toml::from_str::<toml::Value>(src) else {
        return false;
    };
    let defaults: BTreeSet<&str> = val
        .get("defaultTargets")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(toml::Value::as_str)
        .collect();
    if defaults.contains(root) {
        return true;
    }
    for section in ["lean_lib", "lean_exe"] {
        for item in val
            .get(section)
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            let name = item.get("name").and_then(toml::Value::as_str);
            let item_root = item.get("root").and_then(toml::Value::as_str);
            if name.is_some_and(|n| defaults.contains(n))
                && (name == Some(root) || item_root == Some(root))
            {
                return true;
            }
        }
    }
    false
}

/// Stream `leanexport` once into an immutable file `export_out` while simultaneously enforcing
/// Kayo's totality and isolation policy on those exact bytes.
fn export_and_verify_policy(
    dir: &Path,
    modules: &[String],
    policy: AuditPolicy,
    export_out: &Path,
) -> io::Result<Vec<String>> {
    if modules.is_empty() {
        return Err(Error::other("no Lean modules found to audit"));
    }
    std::thread::scope(|scope| {
        let stdlib = scope.spawn(|| stdlib_opaques(dir));
        let mut opaques = Vec::new();
        let names = export_package(dir, modules, policy, export_out, &mut opaques)?;
        let stdlib = stdlib
            .join()
            .map_err(|_| Error::other("stdlib export panicked"))??;
        if let Some(name) = opaques.iter().find(|name| !stdlib.contains(*name)) {
            return Err(Error::other(format!(
                "Lean totality/isolation policy rejected package:\n  - non-total opaque/partial declaration `{name}`"
            )));
        }
        Ok(names)
    })
}

fn export_package(
    dir: &Path,
    modules: &[String],
    policy: AuditPolicy,
    export_out: &Path,
    opaques: &mut Vec<String>,
) -> io::Result<Vec<String>> {
    use std::io::Write as _;
    let mut child = kayo_process::StreamingChild::spawn(
        &lake_command()
            .current_dir(dir)
            .args(["env", "leanexport"])
            .args(modules)
            .stderr_mode(kayo_process::StderrMode::Piped),
    )
    .map_err(proc_err)?;
    let stdout = child
        .take_stdout()
        .ok_or_else(|| Error::other("missing leanexport stdout pipe"))?;
    let stderr = child.take_stderr();
    let err_thread = std::thread::spawn(move || {
        let mut buf = String::new();
        if let Some(mut s) = stderr {
            let _ = std::io::Read::read_to_string(&mut s, &mut buf);
        }
        buf
    });
    let mut writer = io::BufWriter::new(fs::File::create(export_out)?);
    let mut names = BTreeMap::<u64, String>::new();
    names.insert(0, String::new());
    let mut violations = Vec::new();
    let declared = discover_package_theorems(dir)?;
    let mut package_theorems = BTreeSet::new();

    for line in BufReader::new(stdout).lines() {
        let line = line?;
        writer.write_all(line.as_bytes())?;
        writer.write_all(b"\n")?;
        if line.is_empty() || line.starts_with("{\"ie\":") || line.starts_with("{\"il\":") {
            continue;
        }
        let val: serde_json::Value = serde_json::from_str(&line)
            .map_err(|e| Error::other(format!("malformed leanexport NDJSON: {e}")))?;
        record_export_name(&val, &mut names);
        check_export_record(
            &val,
            &names,
            |name, _| opaques.push(name.to_owned()),
            policy,
            &mut violations,
            |name| {
                if declared.contains(name) {
                    package_theorems.insert(name.to_owned());
                }
            },
        );
    }
    writer.flush()?;

    let status = child.wait()?;
    let stderr_text = err_thread.join().unwrap_or_default();
    if !status.success() {
        return Err(Error::other(format!(
            "leanexport policy pass failed ({status}): {stderr_text}"
        )));
    }
    if !violations.is_empty() {
        violations.truncate(10);
        return Err(Error::other(format!(
            "Lean totality/isolation policy rejected package:\n  - {}",
            violations.join("\n  - ")
        )));
    }
    Ok(package_theorems.into_iter().collect())
}

fn verify_kernel_reports(
    reports: &BTreeMap<String, StepOutcome>,
    paranoid: bool,
    label: &str,
) -> io::Result<Vec<String>> {
    if reports.is_empty() {
        return Err(Error::other(format!("{label} ran zero kernel checkers")));
    }
    let required: &[&str] = if paranoid {
        &PARANOID_CHECKERS
    } else {
        &["Lean default"]
    };
    for req in required {
        match reports.get(*req) {
            Some(step) if step.judgement == "success" => {}
            Some(step) => {
                return Err(Error::other(format!(
                    "{label} required kernel `{req}` rejected package ({}): {}",
                    step.judgement,
                    step.detail()
                )));
            }
            None => {
                return Err(Error::other(format!(
                    "{label} omitted required kernel checker `{req}` (saw: {:?})",
                    reports.keys().collect::<Vec<_>>()
                )));
            }
        }
    }
    let mut kernels = Vec::with_capacity(reports.len());
    for (name, step) in reports {
        if step.judgement != "success" {
            return Err(Error::other(format!(
                "{label} kernel `{name}` rejected package ({}): {}",
                step.judgement,
                step.detail()
            )));
        }
        kernels.push(name.clone());
    }
    Ok(kernels)
}

fn validate_sandbox(sandboxed: bool, label: &str) -> io::Result<()> {
    if sandbox_required() && !sandboxed {
        return Err(Error::other(format!(
            "{label} ran without the required sandbox"
        )));
    }
    Ok(())
}

fn validate_lake_check_json(
    parsed: &LakeCheckJson,
    paranoid: bool,
    from_export: bool,
) -> io::Result<(Vec<String>, Vec<String>)> {
    validate_sandbox(parsed.sandboxed, "lake check")?;
    if parsed.judgement != "accepted" {
        return Err(Error::other(format!(
            "lake check rejected package: judgement={}",
            parsed.judgement
        )));
    }
    let step_ok = |s: &StepOutcome| {
        s.judgement == "success" || (from_export && s.judgement == "skipped")
    };
    if !step_ok(&parsed.report.resolve_dependencies)
        || !step_ok(&parsed.report.build_report)
        || parsed.report.check_axioms.judgement != "success"
    {
        return Err(Error::other(format!(
            "lake check step failed: resolve={}, build={}, axioms={} ({})",
            parsed.report.resolve_dependencies.judgement,
            parsed.report.build_report.judgement,
            parsed.report.check_axioms.judgement,
            parsed.report.check_axioms.detail()
        )));
    }
    let kernels = verify_kernel_reports(&parsed.report.kernel_reports, paranoid, "lake check")?;
    let axioms = parse_axioms_string(&parsed.report.check_axioms.detail());
    for ax in &axioms {
        if !PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(Error::other(format!(
                "lake check reported non-standard axiom `{ax}`"
            )));
        }
    }
    Ok((kernels, axioms))
}

fn run_lake_check(
    dir: &Path,
    modules: &[String],
    paranoid: bool,
    policy: AuditPolicy,
) -> io::Result<AuditSummary> {
    verify_all_modules_are_default_targets(dir, modules)?;
    ensure_lake_manifest(dir, modules)?;
    scan_implemented_by(dir)?;

    // Build every audited module, export once to an immutable file (simultaneously enforcing the
    // Rust policy pass), and replay that exact immutable export through
    // `lake check --from-export [--paranoid] --json`.
    build_modules(dir, modules, modules, "lake build (audited modules)")?;

    let export_tmp = tempfile::Builder::new()
        .prefix("kayo-lean-export-")
        .suffix(".ndjson")
        .tempfile()?;
    let theorem_names = export_and_verify_policy(dir, modules, policy, export_tmp.path())?;
    let theorems = theorem_names.len();

    let mut spec = lake_command()
        .current_dir(dir)
        .arg("check")
        .arg("--from-export")
        .arg(export_tmp.path())
        .timeout(std::time::Duration::from_secs(600));
    if paranoid {
        spec = spec.arg("--paranoid");
    }
    if !sandbox_required() {
        spec = spec.arg("--inadvisably-no-sandbox");
    }
    let output = spec.arg("--json").run().map_err(proc_err)?;
    if !output.success() {
        return Err(format_sandbox_hint(&output, "lake check --from-export"));
    }
    let parsed: LakeCheckJson = parse_lake_json(
        &String::from_utf8_lossy(&output.stdout),
        "lake check --from-export",
    )?;
    let (kernels, axioms) = validate_lake_check_json(&parsed, paranoid, true)?;

    let summary_line = format!(
        "lake check accepted ({} modules, {} theorems, kernels=[{}], axioms=[{}], sandboxed={})",
        modules.len(),
        theorems,
        kernels.join(", "),
        axioms.join(", "),
        parsed.sandboxed,
    );
    Ok(AuditSummary {
        judgement: parsed.judgement,
        sandboxed: parsed.sandboxed,
        paranoid,
        axioms,
        kernels,
        modules: modules.len(),
        theorems,
        theorem_names,
        summary_line,
    })
}

fn validate_lake_comparator_json(
    parsed: &LakeComparatorJson,
    paranoid: bool,
    expected_solution: &str,
) -> io::Result<Vec<String>> {
    validate_sandbox(parsed.sandboxed, "lake comparator")?;
    if parsed.judgement != "accepted" {
        return Err(Error::other(format!(
            "lake comparator rejected package: judgement={}",
            parsed.judgement
        )));
    }
    for (step_name, step) in [
        ("resolve_dependencies", &parsed.report.resolve_dependencies),
        ("build_challenge", &parsed.report.build_challenge),
        ("build_solution", &parsed.report.build_solution),
        ("export_challenge", &parsed.report.export_challenge),
        ("export_solution", &parsed.report.export_solution),
        ("compare_statements", &parsed.report.compare_statements),
        ("check_axioms", &parsed.report.check_axioms),
    ] {
        if step.judgement != "success" {
            return Err(Error::other(format!(
                "lake comparator `{step_name}` failed ({}): {}",
                step.judgement,
                step.detail()
            )));
        }
    }
    if parsed.report.config.solution_module != expected_solution || expected_solution.is_empty() {
        return Err(Error::other(
            "lake comparator reported unexpected solution module",
        ));
    }
    for ax in &parsed.report.config.permitted_axioms {
        if !PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(Error::other(format!(
                "lake comparator permitted non-standard axiom {ax}"
            )));
        }
    }
    let detail = parsed.report.check_axioms.detail();
    for ax in parse_axioms_string(&detail) {
        if !PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(Error::other(format!(
                "lake comparator reported non-standard axiom {ax}"
            )));
        }
    }
    verify_kernel_reports(&parsed.report.kernel_reports, paranoid, "lake comparator")
}

/// Run `lake comparator --config <config> [--paranoid] --json` in `dir` and parse its report.
fn lake_comparator(dir: &Path, config: &Path, paranoid: bool) -> io::Result<LakeComparatorJson> {
    let mut spec = lake_command()
        .current_dir(dir)
        .arg("comparator")
        .arg("--config")
        .arg(config)
        .timeout(std::time::Duration::from_secs(600));
    if paranoid {
        spec = spec.arg("--paranoid");
    }
    if !sandbox_required() {
        spec = spec.arg("--inadvisably-no-sandbox");
    }
    let output = spec.arg("--json").run().map_err(proc_err)?;
    if !output.success() {
        return Err(format_sandbox_hint(&output, "lake comparator"));
    }
    parse_lake_json(&String::from_utf8_lossy(&output.stdout), "lake comparator")
}

fn run_lake_comparator(
    dir: &Path,
    config: &Path,
    modules: &[String],
    paranoid: bool,
    policy: AuditPolicy,
) -> io::Result<AuditSummary> {
    let config_path = if config.is_absolute() {
        config.to_owned()
    } else {
        dir.join(config)
    };
    let expected: LakeComparatorConfigEcho =
        serde_json::from_slice(&fs::read(config_path)?).map_err(Error::other)?;
    ensure_lake_manifest(dir, modules)?;
    scan_implemented_by(dir)?;

    let parsed = lake_comparator(dir, config, paranoid)?;
    let kernels = validate_lake_comparator_json(&parsed, paranoid, &expected.solution_module)?;
    if expected.theorem_names != parsed.report.config.theorem_names
        || expected.permitted_axioms != parsed.report.config.permitted_axioms
    {
        return Err(Error::other(
            "lake comparator echoed different obligations or permitted axioms",
        ));
    }
    let solution_modules = vec![parsed.report.config.solution_module.clone()];
    build_modules(
        dir,
        modules,
        &solution_modules,
        "lake build (comparator solution module)",
    )?;
    let theorem_names = verify_leanexport_policy(dir, &solution_modules, policy)?;
    let theorems = theorem_names.len();
    let axioms = PERMITTED_AXIOMS
        .iter()
        .map(|s| (*s).to_owned())
        .collect::<Vec<_>>();
    let summary_line = format!(
        "lake comparator accepted ({} modules, {} theorems, kernels=[{}], sandboxed={})",
        modules.len(),
        theorems,
        kernels.join(", "),
        parsed.sandboxed,
    );
    Ok(AuditSummary {
        judgement: parsed.judgement,
        sandboxed: parsed.sandboxed,
        paranoid,
        axioms,
        kernels,
        modules: modules.len(),
        theorems,
        theorem_names,
        summary_line,
    })
}

/// Run Lake in the pinned project (`Build`, `Audit`, or `Compare`) with default user-spec policy.
///
/// # Errors
/// Returns diagnostics from the build, `lake check`, `lake comparator`, or `leanexport` policy pass.
pub fn run(dir: &Path, mode: Mode<'_>) -> io::Result<String> {
    let summary = run_with_policy(dir, mode, AuditPolicy::default())?;
    Ok(summary.summary_line)
}

/// Run Lake in the pinned project and return structured [`AuditSummary`] evidence.
///
/// # Errors
/// Returns diagnostics from the build, `lake check`, `lake comparator`, or `leanexport` policy pass.
pub fn run_with_policy(
    dir: &Path,
    mode: Mode<'_>,
    policy: AuditPolicy,
) -> io::Result<AuditSummary> {
    check_toolchain(dir)?;
    let mut modules = Vec::new();
    collect_modules(dir, "", &mut modules)?;
    modules.sort();

    match mode {
        Mode::Build(heartbeats) => {
            let mut build = lake_command()
                .current_dir(dir)
                .timeout(std::time::Duration::from_secs(600));
            if uses_sources_config(dir) && !modules.is_empty() {
                build = build
                    .arg("-R")
                    .arg(format!("-Ksources={}", modules.join(",")));
            }
            if heartbeats {
                build = build.arg("-Kheartbeats=true");
            }
            let out = build.arg("build").run().map_err(proc_err)?;
            let log = checked_output(&out, "lake build")?;
            Ok(AuditSummary {
                judgement: "built".to_owned(),
                sandboxed: false,
                paranoid: false,
                axioms: Vec::new(),
                kernels: Vec::new(),
                modules: modules.len(),
                theorems: 0,
                theorem_names: Vec::new(),
                summary_line: log,
            })
        }
        Mode::Audit { paranoid } => run_lake_check(dir, &modules, paranoid, policy),
        Mode::Compare { config, paranoid } => {
            run_lake_comparator(dir, config, &modules, paranoid, policy)
        }
    }
}

fn stage_pkg_tree(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == ".git" {
            continue;
        }
        let from = entry.path();
        let to = dst.join(&name);
        let ty = entry.file_type()?;
        if ty.is_dir() {
            stage_pkg_tree(&from, &to)?;
        } else if ty.is_file() {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}

/// Lake package and root module of the prelude that law statements are compared against.
const PRELUDE_PACKAGE: &str = "kayo-prelude";
const PRELUDE_MODULE: &str = "KayoPrelude";

/// The prelude shipped with this toolchain. A law comparison never takes the prelude from the
/// package under test.
fn trusted_prelude() -> io::Result<PathBuf> {
    kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
        .ok_or_else(|| {
            Error::other("cannot locate lean/kayo-prelude (set KAYO_PRELUDE_DIR or KAYO_REPO_ROOT)")
        })?
        .canonicalize()
}

/// Lake configuration of the comparator workspace.
///
/// The workspace requires the trusted prelude itself and before the target, so the prelude
/// requirement of the target configuration does not choose the prelude of either side.
fn comparator_lakefile(prelude: &str, target: &str) -> io::Result<String> {
    let prelude = serde_json::to_string(prelude).map_err(Error::other)?;
    let target = serde_json::to_string(target).map_err(Error::other)?;
    Ok(format!(
        "import Lake\nopen Lake DSL\n\npackage «kayo-law-compare»\nrequire «{PRELUDE_PACKAGE}» from {prelude}\nrequire «kayo-target» from {target}\n\nlean_lib KayoLawChallenge\nlean_lib KayoLawSolution\n"
    ))
}

/// Challenge module stating each law with a `sorry` proof.
///
/// It imports the trusted prelude before the generated spec. A target module that declares a
/// prelude name again then fails to import, instead of defining that name for both sides.
fn challenge_source(spec_mod: &str, spec_ns: &str, obligations: &[(String, String)]) -> String {
    let mut src = format!("import {PRELUDE_MODULE}\nimport {spec_mod}\nopen {spec_ns}\n");
    for (thm_name, spec_law_ident) in obligations {
        if let Some((ns, leaf)) = thm_name.rsplit_once('.') {
            let _ = writeln!(
                src,
                "namespace {ns}\ntheorem {leaf} : {spec_ns}.{spec_law_ident} := sorry\nend {ns}"
            );
        } else {
            let _ = writeln!(
                src,
                "theorem {thm_name} : {spec_ns}.{spec_law_ident} := sorry"
            );
        }
    }
    src
}

#[derive(Deserialize)]
struct ResolvedManifest {
    #[serde(rename = "packagesDir")]
    packages_dir: Option<PathBuf>,
    #[serde(default)]
    packages: Vec<ResolvedPackage>,
}

#[derive(Deserialize)]
struct ResolvedPackage {
    name: String,
    dir: Option<PathBuf>,
}

/// Whether `dir` holds a file or directory that Lake can resolve as the module `module`.
fn declares_module(dir: &Path, module: &str) -> io::Result<bool> {
    let source = format!("{module}.lean");
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == ".lake" || name == ".git" {
            continue;
        }
        if name == module || name == source.as_str() {
            return Ok(true);
        }
        let ty = entry.file_type()?;
        if ty.is_symlink() && entry.path().is_dir() {
            return Err(Error::other(format!(
                "unsupported linked Lean directory {}",
                entry.path().display()
            )));
        }
        if ty.is_dir() && declares_module(&entry.path(), module)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Check the dependency resolution Lake recorded for the comparator workspace `ws`.
///
/// The prelude package must be the trusted prelude, and no other resolved package, including
/// the target, may provide a `KayoPrelude` module. Otherwise a tampered target configuration
/// or source tree could define the arithmetic of both the challenge and the solution.
fn verify_prelude_resolution(ws: &Path, prelude: &Path) -> io::Result<()> {
    let manifest: ResolvedManifest =
        serde_json::from_slice(&fs::read(ws.join("lake-manifest.json"))?).map_err(Error::other)?;
    let trusted = prelude.canonicalize()?;
    let packages_dir = manifest
        .packages_dir
        .unwrap_or_else(|| PathBuf::from(".lake/packages"));
    let mut pinned = false;
    for package in &manifest.packages {
        let name = package.name.trim_matches(['«', '»']);
        let dir = ws.join(
            package
                .dir
                .clone()
                .unwrap_or_else(|| packages_dir.join(name)),
        );
        let resolved = dir.canonicalize()?;
        if name == PRELUDE_PACKAGE {
            if resolved != trusted {
                return Err(Error::other(format!(
                    "law comparison resolved {PRELUDE_PACKAGE} to {} instead of the trusted {}",
                    resolved.display(),
                    trusted.display()
                )));
            }
            pinned = true;
        } else if resolved != trusted && declares_module(&resolved, PRELUDE_MODULE)? {
            return Err(Error::other(format!(
                "package {name} shadows the trusted {PRELUDE_MODULE} module in a law comparison"
            )));
        }
    }
    if !pinned {
        return Err(Error::other(format!(
            "law comparison did not resolve the trusted {PRELUDE_PACKAGE} package"
        )));
    }
    Ok(())
}

fn write_comparator_workspace(
    ws: &Path,
    pkg_abs: &Path,
    prelude: &Path,
    solution_imports: &[&str],
    obligations: &[(String, String)],
) -> io::Result<PathBuf> {
    fs::write(ws.join("lean-toolchain"), format!("{TOOLCHAIN}\n"))?;
    // `lake comparator`'s bwrap sandbox mounts a fresh tmpfs over `/tmp`, which hides external
    // `/tmp/...` dependencies; stage temp packages (including prebuilt `.lake/build`) inside `ws`
    // under a relative path and ensure it is built before sandboxed read-only replay.
    let pkg_ref = if pkg_abs.starts_with(std::env::temp_dir()) || pkg_abs.starts_with("/tmp") {
        let staged = ws.join("kayo-target");
        stage_pkg_tree(pkg_abs, &staged)?;
        if !staged.join(".lake/build").is_dir() {
            let build = lake_command()
                .current_dir(&staged)
                .arg("build")
                .timeout(std::time::Duration::from_secs(600))
                .run()
                .map_err(proc_err)?;
            checked_output(&build, "lake build (staged comparator target)")?;
        }
        "kayo-target".to_owned()
    } else {
        pkg_abs.to_string_lossy().into_owned()
    };
    fs::write(
        ws.join("lakefile.lean"),
        comparator_lakefile(&prelude.to_string_lossy(), &pkg_ref)?,
    )?;

    let (spec_mod, spec_ns) = detect_spec_root(pkg_abs);
    let theorem_names: Vec<&String> = obligations.iter().map(|(name, _)| name).collect();
    fs::write(
        ws.join("KayoLawChallenge.lean"),
        challenge_source(&spec_mod, &spec_ns, obligations),
    )?;

    let mut sol_src = String::new();
    for m in solution_imports {
        let _ = writeln!(sol_src, "import {m}");
    }
    fs::write(ws.join("KayoLawSolution.lean"), sol_src)?;

    let cfg_path = ws.join("comparator.json");
    let cfg = serde_json::json!({
        "challenge_module": "KayoLawChallenge",
        "solution_module": "KayoLawSolution",
        "theorem_names": theorem_names,
        "permitted_axioms": PERMITTED_AXIOMS,
    });
    fs::write(&cfg_path, serde_json::to_string_pretty(&cfg).map_err(Error::other)?)?;
    Ok(cfg_path)
}

/// Verify that handwritten theorems in `dir` prove the exact statements of generated `KayoSpec`
/// laws by synthesizing an out-of-tree `lake comparator` challenge workspace (leaving `dir`
/// untouched).
///
/// # Errors
/// Returns an error if `lake comparator` rejects statement equality, axioms, or kernel replay.
pub fn verify_law_statements(
    dir: &Path,
    obligations: &[(String, String)],
    paranoid: bool,
) -> io::Result<AuditSummary> {
    check_toolchain(dir)?;
    if obligations.is_empty() {
        return run_with_policy(dir, Mode::Audit { paranoid }, AuditPolicy::default());
    }
    let pkg_abs = dir.canonicalize()?;
    let prelude = trusted_prelude()?;
    let mut modules = Vec::new();
    collect_modules(&pkg_abs, "", &mut modules)?;
    modules.sort();
    ensure_lake_manifest(&pkg_abs, &modules)?;
    scan_implemented_by(&pkg_abs)?;
    build_modules(
        &pkg_abs,
        &modules,
        &modules,
        "lake build (law proof modules)",
    )?;

    let solution_imports: Vec<&str> = modules
        .iter()
        .map(String::as_str)
        .filter(|m| !m.starts_with("Spec.") && *m != "Spec")
        .collect();
    if solution_imports.is_empty() {
        return Err(Error::other(
            "no handwritten proof modules found in Lean package to discharge laws",
        ));
    }

    let tmp = tempfile::tempdir()?;
    let ws = tmp.path();
    let cfg_path =
        write_comparator_workspace(ws, &pkg_abs, &prelude, &solution_imports, obligations)?;
    let upd = lake_command()
        .current_dir(ws)
        .arg("update")
        .timeout(std::time::Duration::from_secs(300))
        .run()
        .map_err(proc_err)?;
    checked_output(&upd, "lake update (comparator workspace)")?;
    verify_prelude_resolution(ws, &prelude)?;

    let parsed = lake_comparator(ws, &cfg_path, paranoid)?;
    let kernels = validate_lake_comparator_json(&parsed, paranoid, "KayoLawSolution")?;
    if !parsed
        .report
        .config
        .theorem_names
        .iter()
        .eq(obligations.iter().map(|(name, _)| name))
    {
        return Err(Error::other(
            "lake comparator echoed different law obligations",
        ));
    }
    let theorem_names = verify_leanexport_policy(&pkg_abs, &modules, AuditPolicy::default())?;
    for (theorem, _) in obligations {
        if theorem_names.binary_search(theorem).is_err() {
            return Err(Error::other(format!(
                "law theorem missing from package export: {theorem}"
            )));
        }
    }
    let theorems = theorem_names.len();
    Ok(AuditSummary {
        judgement: parsed.judgement,
        sandboxed: parsed.sandboxed,
        paranoid,
        axioms: PERMITTED_AXIOMS.iter().map(|s| (*s).to_owned()).collect(),
        kernels,
        modules: modules.len(),
        theorems,
        theorem_names,
        summary_line: format!(
            "lake comparator verified {} law theorem(s) ({} modules, sandboxed={})",
            obligations.len(),
            modules.len(),
            parsed.sandboxed,
        ),
    })
}

/// Find theorem declarations in non-`Spec` `.lean` files whose name ends with `target_leaf`.
#[doc(hidden)]
pub fn discover_law_theorems(
    dir: &Path,
    target_leaves: &BTreeSet<String>,
) -> io::Result<BTreeMap<String, String>> {
    let mut candidates = BTreeMap::<String, BTreeSet<String>>::new();
    visit_theorems(dir, false, |leaf, fq| {
        if target_leaves.contains(leaf) {
            candidates.entry(leaf.to_owned()).or_default().insert(fq);
        }
    })?;
    candidates
        .into_iter()
        .map(|(leaf, mut names)| {
            if names.len() != 1 {
                return Err(Error::other(format!(
                    "ambiguous law theorem {leaf}: {names:?}"
                )));
            }
            Ok((leaf, names.pop_first().expect("nonempty candidate set")))
        })
        .collect()
}

/// Discover candidate names only. Verification requires the kernel-checked export.
#[doc(hidden)]
pub fn discover_package_theorems(dir: &Path) -> io::Result<BTreeSet<String>> {
    let mut names = BTreeSet::new();
    visit_theorems(dir, true, |_, fq| {
        names.insert(fq);
    })?;
    Ok(names)
}

/// Detect the generated spec module root (`Spec` or relocated e.g. `IrSpec`) and its Lean
/// namespace (`KayoSpec` or `KayoSpec.<Root>`) for a Lean proof package directory.
#[must_use]
pub fn detect_spec_root(dir: &Path) -> (String, String) {
    if let Ok(entries) = fs::read_dir(dir) {
        let mut candidates: Vec<String> = entries
            .flatten()
            .filter_map(|entry| {
                let path = entry.path();
                if path.is_dir() && path.join(".kayo-generated").is_file() {
                    path.file_name()
                        .and_then(|n| n.to_str())
                        .map(str::to_owned)
                } else {
                    None
                }
            })
            .collect();
        candidates.sort();
        if let Some(root) = candidates.into_iter().next() {
            let ns = if root == "Spec" {
                "KayoSpec".to_owned()
            } else {
                format!("KayoSpec.{root}")
            };
            return (root, ns);
        }
    }
    if dir.join("IrSpec.lean").is_file() && !dir.join("Spec.lean").is_file() {
        return ("IrSpec".to_owned(), "KayoSpec.IrSpec".to_owned());
    }
    ("Spec".to_owned(), "KayoSpec".to_owned())
}

fn visit_theorems(
    dir: &Path,
    include_generated: bool,
    mut visit: impl FnMut(&str, String),
) -> io::Result<()> {
    let (spec_mod, _) = detect_spec_root(dir);
    let spec_root_file = format!("{spec_mod}.lean");
    let mut files = Vec::new();
    collect_lean_files(dir, &mut files)?;
    files.sort();
    for path in files {
        let rel = path.strip_prefix(dir).unwrap_or(&path);
        if !include_generated
            && (rel.starts_with(&spec_mod)
                || rel == Path::new(&spec_root_file)
                || rel.starts_with("Spec")
                || rel == Path::new("Spec.lean"))
        {
            continue;
        }
        let src = strip_comments_and_strings(&fs::read_to_string(&path)?);
        let mut ns_stack: Vec<String> = Vec::new();
        for raw in src.lines() {
            let mut line = raw.trim();
            while let Some((_, rest)) = line.strip_prefix("@[").and_then(|s| s.split_once(']')) {
                line = rest.trim_start();
            }
            if let Some(rest) = line.strip_prefix("namespace ") {
                if let Some(ns) = rest.split_whitespace().next() {
                    ns_stack.push(ns.to_owned());
                }
            } else if let Some(rest) = line.strip_prefix("end ") {
                let end_ns = rest.split_whitespace().next().unwrap_or_default();
                if ns_stack.last().is_some_and(|top| top == end_ns) {
                    ns_stack.pop();
                }
            } else if let Some(rest) = line
                .strip_prefix("theorem ")
                .or_else(|| line.strip_prefix("public theorem "))
                .or_else(|| line.strip_prefix("protected theorem "))
                .or_else(|| line.strip_prefix("lemma "))
                && let Some(ident) = rest.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\''))).next()
                && !ident.is_empty()
            {
                let leaf = ident.rsplit('.').next().unwrap_or(ident);
                let fq = if ns_stack.is_empty() {
                    ident.to_owned()
                } else {
                    format!("{}.{ident}", ns_stack.join("."))
                };
                visit(leaf, fq);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "test fixtures assert expected success directly")]
mod tests {
    use super::*;

    #[test]
    fn contains_code_token_ignores_strings_and_comments() {
        assert!(!contains_code_token(
            r#"-- implemented_by in line comment
/- implemented_by in block comment -/
def s : String := "implemented_by"
"#,
            "implemented_by"
        ));
        assert!(contains_code_token(
            "@[implemented_by fastFoo]\ndef foo : Nat := 0\n",
            "implemented_by"
        ));
    }

    #[test]
    fn reserved_stdlib_declarations_are_rejected() {
        for src in [
            "namespace Std\nend Std\n",
            "namespace Lean.Elab\nend Lean.Elab\n",
            "partial def Std.loop : Nat → Nat := Std.loop\n",
            "opaque Lean.secret : Nat\n",
            "@[simp] theorem Init.foo : True := trivial\n",
            "noncomputable def _root_.Std.bar : Nat := 0\n",
            "private abbrev\n  Lean.baz := Nat\n",
        ] {
            assert!(declares_reserved_namespace(src), "{src}");
        }
        for src in [
            "namespace Spec\ndef Std : Nat := 0\nend Spec\n",
            "def foo : Std.HashMap Nat Nat := {}\n",
            "-- def Std.loop : Nat := 0\n",
            "def s : String := \"opaque Lean.secret\"\n",
            "deriving instance Lean.ToJson for Foo\n",
            "instance : Lean.ToJson Foo := ⟨fun _ => .null⟩\n",
            "theorem StdLike.x : True := trivial\n",
        ] {
            assert!(!declares_reserved_namespace(src), "{src}");
        }
    }

    #[test]
    fn stdlib_named_opaques_are_checked_against_exact_export() {
        let mut names = BTreeMap::new();
        names.insert(1, "Std.loop".to_owned());
        names.insert(2, "Lean.secret".to_owned());
        names.insert(3, "Std.Internal.realOpaque".to_owned());
        let stdlib: BTreeSet<String> = ["Std.Internal.realOpaque".to_owned()].into();
        let mut violations = Vec::new();
        for id in [1_u64, 2, 3] {
            check_export_record(
                &serde_json::json!({"opaque": {"name": id}}),
                &names,
                |name, violations| {
                    if !stdlib.contains(name) {
                        violations.push(name.to_owned());
                    }
                },
                AuditPolicy::default(),
                &mut violations,
                |_| {},
            );
        }
        assert_eq!(violations, vec!["Std.loop".to_owned(), "Lean.secret".to_owned()]);
        assert_eq!(STDLIB_OPAQUE_ROOTS, ["Init", "Std", "Lean"]);
    }

    #[test]
    fn lake_command_pins_elan_toolchain() {
        let rendered = format!("{:?}", lake_command());
        assert!(rendered.contains("ELAN_TOOLCHAIN"), "{rendered}");
        assert!(rendered.contains(TOOLCHAIN), "{rendered}");
        let source = include_str!("audit.rs");
        let unpinned = ["kayo_process::ProcessSpec::new(", "\"lake\")"].concat();
        assert_eq!(source.matches(unpinned.as_str()).count(), 1);
    }

    #[test]
    fn parse_axioms_string_extracts_sorted_names() {
        assert_eq!(
            parse_axioms_string("Uses axioms: Quot.sound, propext, Classical.choice"),
            vec![
                "Classical.choice".to_owned(),
                "Quot.sound".to_owned(),
                "propext".to_owned()
            ]
        );
        assert!(parse_axioms_string("Uses axioms: none").is_empty());
    }

    #[test]
    fn core_ir_proofs_four_laws_discovered_and_verified_by_lake_comparator() {
        let pkg = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang-ir/lean");
        if !pkg.is_dir() {
            return;
        }
        let targets: BTreeSet<String> = [
            "law_mask_u8_range",
            "law_signed_i64_range",
            "law_narrow_u64_to_u8",
            "law_euclidean_reconstruction",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        let discovered = discover_law_theorems(&pkg, &targets).expect("discover CoreIrProofs laws");
        for leaf in &targets {
            assert_eq!(
                discovered.get(leaf).map(String::as_str),
                Some(format!("CoreIrProofs.{leaf}").as_str()),
                "missing checked wrapper for {leaf}"
            );
        }
        let obligations: Vec<(String, String)> = targets
            .iter()
            .map(|leaf| (discovered[leaf].clone(), leaf.clone()))
            .collect();
        let summary =
            verify_law_statements(&pkg, &obligations, true).expect("lake comparator on CoreIrProofs");
        assert_eq!(summary.judgement, "accepted");
    }

    #[test]
    fn language_alias_has_the_exported_law_statement() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/lean");
        let law = "law_kayo_u256_wrapping_add_sub_inverse".to_owned();
        let name = format!("KayoLangProofs.{law}");
        let aliases = discover_law_theorems(&dir, &BTreeSet::from([law.clone()])).unwrap();
        assert_eq!(aliases[&law], name);
        let report = verify_law_statements(&dir, &[(name.clone(), law)], true).unwrap();
        assert!(report.theorem_names.contains(&name));
        for kernel in PARANOID_CHECKERS {
            assert!(report.kernels.iter().any(|name| name == kernel));
        }
    }

    #[test]
    fn comparator_requires_complete_kernel_evidence() {
        let success = serde_json::json!({"judgement": "success"});
        let mut json = serde_json::json!({
            "version": "0.1.0",
            "sandboxed": true,
            "judgement": "accepted",
            "report": {
                "resolve_dependencies": success,
                "build_challenge": success,
                "export_challenge": success,
                "export_solution": success,
                "build_solution": success,
                "compare_statements": success,
                "check_axioms": success,
                "config": {"solution_module": "Proofs", "permitted_axioms": PERMITTED_AXIOMS, "theorem_names": ["Proofs.law_x"]}
            }
        });
        assert!(serde_json::from_value::<LakeComparatorJson>(json.clone()).is_err());
        json["report"]["kernel_reports"] = serde_json::json!({});
        let mut parsed: LakeComparatorJson = serde_json::from_value(json).expect("empty reports");
        assert!(validate_lake_comparator_json(&parsed, false, "Proofs").is_err());
        for name in PARANOID_CHECKERS.into_iter().rev() {
            assert!(validate_lake_comparator_json(&parsed, false, "Proofs").is_err());
            parsed.report.kernel_reports.insert(
                name.to_owned(),
                serde_json::from_value(success.clone()).expect("success"),
            );
        }
        assert!(validate_lake_comparator_json(&parsed, true, "Proofs").is_ok());
        assert!(validate_lake_comparator_json(&parsed, true, "Other").is_err());
        for name in PARANOID_CHECKERS {
            let mut step = parsed.report.kernel_reports.remove(name).unwrap();
            assert!(
                validate_lake_comparator_json(&parsed, true, "Proofs").is_err(),
                "{name}"
            );
            assert_eq!(
                validate_lake_comparator_json(&parsed, false, "Proofs").is_ok(),
                name != "Lean default"
            );
            step.judgement = "rejected".into();
            parsed.report.kernel_reports.insert(name.to_owned(), step);
            assert!(
                validate_lake_comparator_json(&parsed, true, "Proofs").is_err(),
                "{name}"
            );
            parsed
                .report
                .kernel_reports
                .get_mut(name)
                .unwrap()
                .judgement = "success".into();
        }
        for stage in [
            "resolve_dependencies",
            "build_challenge",
            "build_solution",
            "export_challenge",
            "export_solution",
            "compare_statements",
            "check_axioms",
        ] {
            let step = |p: &mut LakeComparatorJson, status: &str| {
                let target = match stage {
                    "resolve_dependencies" => &mut p.report.resolve_dependencies,
                    "build_challenge" => &mut p.report.build_challenge,
                    "build_solution" => &mut p.report.build_solution,
                    "export_challenge" => &mut p.report.export_challenge,
                    "export_solution" => &mut p.report.export_solution,
                    "compare_statements" => &mut p.report.compare_statements,
                    _ => &mut p.report.check_axioms,
                };
                target.judgement = status.to_owned();
            };
            step(&mut parsed, "skipped");
            assert!(
                validate_lake_comparator_json(&parsed, true, "Proofs").is_err(),
                "{stage}"
            );
            step(&mut parsed, "success");
        }
        parsed.report.check_axioms.output =
            serde_json::json!({"str":{"string":"Uses axioms: untrusted"}});
        assert!(validate_lake_comparator_json(&parsed, true, "Proofs").is_err());
    }

    #[test]
    fn comparator_rejects_true_and_extra_assumptions_under_the_right_leaf() {
        for (ty, proof, valid) in [
            ("KayoSpec.law_x", "fun _ => rfl", true),
            ("True", "trivial", false),
            ("False → KayoSpec.law_x", "fun _ _ => rfl", false),
        ] {
            let tmp = tempfile::tempdir().unwrap();
            let dir = tmp.path();
            fs::write(dir.join("lean-toolchain"), TOOLCHAIN).unwrap();
            fs::write(dir.join("lakefile.lean"),
                "import Lake\nopen Lake DSL\npackage «kayo-target»\n@[default_target] lean_lib Spec\n@[default_target] lean_lib Proofs\n").unwrap();
            fs::write(
                dir.join("Spec.lean"),
                "def KayoSpec.law_x : Prop := ∀ n : Nat, n = n\n",
            )
            .unwrap();
            fs::write(
                dir.join("Proofs.lean"),
                format!("import Spec\ntheorem Proofs.law_x : {ty} := {proof}\n"),
            )
            .unwrap();
            let result =
                verify_law_statements(dir, &[("Proofs.law_x".into(), "law_x".into())], false);
            if valid {
                assert!(
                    result
                        .unwrap()
                        .theorem_names
                        .contains(&"Proofs.law_x".into())
                );
            } else {
                let error = result.unwrap_err().to_string();
                let start = error.find('{').expect("comparator JSON report");
                let rejected = serde_json::Deserializer::from_str(&error[start..])
                    .into_iter::<LakeComparatorJson>()
                    .next()
                    .expect("one comparator report")
                    .unwrap_or_else(|e| panic!("{e}: {error}"));
                assert_eq!(rejected.report.compare_statements.judgement, "failure", "{error}");
            }
        }
    }

    #[test]
    fn comparator_workspace_pins_the_trusted_prelude_before_the_target() {
        let lakefile = comparator_lakefile("/trusted/kayo-prelude", "kayo-target").unwrap();
        let prelude = lakefile
            .find("require «kayo-prelude» from \"/trusted/kayo-prelude\"")
            .expect("trusted prelude requirement");
        let target = lakefile
            .find("require «kayo-target» from \"kayo-target\"")
            .expect("target requirement");
        assert!(prelude < target, "{lakefile}");
        assert_eq!(lakefile.matches("require ").count(), 2, "{lakefile}");

        let challenge = challenge_source(
            "IrSpec",
            "KayoSpec.IrSpec",
            &[
                ("Proofs.law_x".to_owned(), "law_x".to_owned()),
                ("law_y".to_owned(), "law_y".to_owned()),
            ],
        );
        assert_eq!(
            challenge,
            "import KayoPrelude\nimport IrSpec\nopen KayoSpec.IrSpec\n\
             namespace Proofs\ntheorem law_x : KayoSpec.IrSpec.law_x := sorry\nend Proofs\n\
             theorem law_y : KayoSpec.IrSpec.law_y := sorry\n"
        );
    }

    #[test]
    fn comparator_rejects_a_prelude_that_the_target_redirects_or_shadows() {
        let tmp = tempfile::tempdir().unwrap();
        let ws = tmp.path().join("ws");
        let trusted = tmp.path().join("trusted");
        let target = tmp.path().join("target");
        let tampered = tmp.path().join("tampered");
        for dir in [&ws, &trusted, &target, &tampered] {
            fs::create_dir(dir).unwrap();
        }
        for dir in [&trusted, &tampered] {
            fs::write(dir.join("KayoPrelude.lean"), "").unwrap();
        }
        fs::write(target.join("Spec.lean"), "").unwrap();
        let resolve = |packages: serde_json::Value| {
            let manifest = serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": packages,
            });
            fs::write(ws.join("lake-manifest.json"), manifest.to_string()).unwrap();
            verify_prelude_resolution(&ws, &trusted)
        };
        let path = |name: &str, dir: &str| {
            serde_json::json!({"type": "path", "name": name, "dir": dir})
        };
        let pinned = path("kayo-prelude", "../trusted");
        let package = path("kayo-target", "../target");

        resolve(serde_json::json!([pinned, package])).unwrap();
        resolve(serde_json::json!([path("«kayo-prelude»", "../trusted"), package])).unwrap();

        let redirected = resolve(serde_json::json!([path("kayo-prelude", "../tampered"), package]))
            .unwrap_err()
            .to_string();
        assert!(redirected.contains("instead of the trusted"), "{redirected}");

        let unpinned = resolve(serde_json::json!([package])).unwrap_err().to_string();
        assert!(unpinned.contains("did not resolve"), "{unpinned}");

        let renamed = resolve(serde_json::json!([pinned, package, path("helper", "../tampered")]))
            .unwrap_err()
            .to_string();
        assert!(renamed.contains("helper shadows"), "{renamed}");

        fs::create_dir_all(ws.join(".lake/packages/remote/src/KayoPrelude")).unwrap();
        let remote = serde_json::json!({
            "type": "git",
            "name": "remote",
            "url": "https://example.invalid/remote",
        });
        let fetched = resolve(serde_json::json!([pinned, package, remote]))
            .unwrap_err()
            .to_string();
        assert!(fetched.contains("remote shadows"), "{fetched}");

        fs::create_dir_all(target.join(".lake/build/KayoPrelude")).unwrap();
        resolve(serde_json::json!([pinned, package])).unwrap();
        fs::create_dir(target.join("Spec")).unwrap();
        fs::write(target.join("Spec/KayoPrelude.lean"), "").unwrap();
        let shadowed = resolve(serde_json::json!([pinned, package]))
            .unwrap_err()
            .to_string();
        assert!(shadowed.contains("kayo-target shadows"), "{shadowed}");

        fs::remove_file(ws.join("lake-manifest.json")).unwrap();
        assert!(verify_prelude_resolution(&ws, &trusted).is_err());
    }

    #[test]
    fn audited_modules_are_built_as_explicit_lake_targets() {
        assert_eq!(
            module_targets(&["Spec".to_owned(), "Proofs.Laws".to_owned()]),
            ["+Spec", "+Proofs.Laws"]
        );
        let tmp = tempfile::tempdir().unwrap();
        let err = build_modules(tmp.path(), &[], &[], "lake build").unwrap_err();
        assert!(err.to_string().contains("no Lean modules"), "{err}");
    }

    #[test]
    fn duplicate_law_leaves_are_ambiguous() {
        let temp = tempfile::tempdir().unwrap();
        fs::write(
            temp.path().join("A.lean"),
            "theorem A.law_x : True := trivial\ntheorem B.law_x : True := trivial\n",
        )
        .unwrap();
        assert!(discover_law_theorems(temp.path(), &BTreeSet::from(["law_x".into()])).is_err());
    }

    #[test]
    fn validate_lake_check_json_handles_replay_mode_and_enforces_all_paranoid_checkers() {
        let replay_json = r#"{
            "version": "0.1.0",
            "sandboxed": true,
            "judgement": "accepted",
            "report": {
                "resolve_dependencies": {"judgement": "skipped", "output": {}},
                "build_report": {"judgement": "skipped", "output": {}},
                "check_axioms": {"judgement": "success", "output": {"str": {"string": "Uses axioms: propext, Classical.choice, Quot.sound"}}},
                "kernel_reports": {
                    "Lean default": {"judgement": "success", "output": {}},
                    "Lean paranoid": {"judgement": "success", "output": {}},
                    "lean4lean": {"judgement": "success", "output": {}},
                    "nanoda": {"judgement": "success", "output": {}},
                    "con-leche": {"judgement": "success", "output": {}},
                    "con-ron": {"judgement": "success", "output": {}}
                }
            }
        }"#;
        let parsed: LakeCheckJson = serde_json::from_str(replay_json).expect("parse replay json");
        let (kernels, axioms) =
            validate_lake_check_json(&parsed, true, true).expect("valid paranoid replay");
        assert_eq!(kernels.len(), 6);
        assert_eq!(axioms.len(), 3);

        // Skipped build_report must be rejected when not in `--from-export` replay mode.
        let err = validate_lake_check_json(&parsed, true, false)
            .expect_err("non-replay mode must reject skipped build_report");
        assert!(err.to_string().contains("build=skipped"), "{err}");

        // Omitting any pinned paranoid checker must fail closed.
        let mut missing_one: LakeCheckJson = serde_json::from_str(replay_json).expect("reparse");
        missing_one.report.kernel_reports.remove("nanoda");
        let err = validate_lake_check_json(&missing_one, true, true)
            .expect_err("omitted paranoid checker must fail closed");
        assert!(err.to_string().contains("nanoda"), "{err}");
    }
}
