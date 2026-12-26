//! Pinned Lean 4.37 verification via `lake check`, `lake comparator`, and streaming
//! `leanexport` NDJSON policy enforcement.
//!
//! Untrusted `.olean` files are never loaded into an in-process Lean verifier:
//! - `lake check [--paranoid] --json` builds, exports via `leanexport`, replays through Lean's
//!   kernel (and all bundled external checkers under `--paranoid`), and verifies axioms.
//!   A paranoid audit replays one immutable export through the bundled checkers side by side,
//!   each under the sandbox Lake gives it, while `lake check` checks the axioms and runs
//!   `Lean default`.
//! - `lake comparator --config <json> [--paranoid] --json` checks theorem statement preservation
//!   and axioms in an isolated kernel.
//! - A streaming Rust NDJSON pass over `leanexport` enforces Kayo's totality and isolation policy
//!   (no user-defined `opaque`, `partial`, `unsafe`, or `KoreLean` imports in user proof packages).

mod config;
mod inputs;
mod providers;
mod refine;
mod stage;
pub use inputs::{PLAUSIBLE_SLOT, PRELUDE_SLOT, package_digest, template_paths};
pub use stage::Stage;
use stage::shipped_packages;
pub use refine::{
    ChainGateExports, PremiseStatus, RefineVerdict, build_v2_modules, compute_six_tuple,
    compute_toolchain_digest, export_chain_gate_digests, lake_tree_digests, lint_v2_package,
    raw_refine_comparator, six_tuple_from_export, verify_refine_challenge,
};
#[cfg(test)]
pub(crate) use refine::tests::lake_lock;

use super::layout::GENERATED;
use super::{SpecRoot, TOOLCHAIN};
use super::stmt_digest::{LeanName, NamePart, render_child};
use crate::lang::cache::{
    ArtifactCache, CacheKey, LeanReplayKey, detect_external_tools, load_outcome_record,
    store_outcome_record,
};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, BufRead, BufReader, Error, Read};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, PoisonError};

pub use kayo_process::env_config::{KAYO_LEAN_KERNEL_JOBS_ENV, KAYO_LEAN_NO_SANDBOX_ENV};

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

/// The checker `lake check` always runs itself.
const LEAN_DEFAULT: &str = "Lean default";

/// A checker bundled with the pinned toolchain besides `leanchecker`.
struct BundledKernel {
    name: &'static str,
    exe: &'static str,
    args: &'static [&'static str],
    /// The checker reads a configuration file that names the export, not the export path.
    config: bool,
}

/// The commands of Lake 4.37 `Lake.CLI.Check.bundledKernels`, which `--paranoid` runs in sequence.
static BUNDLED_KERNELS: [BundledKernel; 5] = [
    BundledKernel {
        name: "Lean paranoid",
        exe: "leanchecker-paranoid",
        args: &["--silent", "--from-export"],
        config: false,
    },
    BundledKernel {
        name: "lean4lean",
        exe: "lean4lean",
        args: &["--import"],
        config: false,
    },
    BundledKernel {
        name: "nanoda",
        exe: "nanoda_bin",
        args: &[],
        config: true,
    },
    BundledKernel {
        name: "con-leche",
        exe: "con-leche",
        args: &[],
        config: false,
    },
    BundledKernel {
        name: "con-ron",
        exe: "con-ron",
        args: &[],
        config: false,
    },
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

/// Package-level audit policy.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AuditPolicy {
    /// Allow `KoreLean.*` imports (true for `kayo-bridge` and `kore-in-lean`, false for user specs).
    pub allow_kore_lean: bool,
    /// Module roots of the package whose modules may reach `KoreLean.*` through their imports.
    /// Every other module of the package stays isolated, also through these roots.
    pub allow_kore_lean_roots: Vec<String>,
}

/// Roots that can never reach `KoreLean` by exemption: the emitted specification, the internal
/// proofs, and the libraries that every package shares.
const ISOLATED_ROOTS: [&str; 8] = [
    "Spec",
    "Proofs",
    "KayoSpec",
    "KoreLean",
    PRELUDE_MODULE,
    "Init",
    "Std",
    "Lean",
];

/// Whether `name` is the root of an internal or shared library.
pub(super) fn is_isolated_root(name: &str) -> bool {
    ISOLATED_ROOTS.contains(&name)
}

/// Whether `module` is `root` or a submodule of it.
fn module_in_root(module: &str, root: &str) -> bool {
    module
        .strip_prefix(root)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// Check that every one of `roots` is a plain Lean module name outside the emitted specification,
/// the internal proofs and the reserved library roots.
///
/// # Errors
/// Returns the first root that is malformed, isolated or reserved.
pub fn validate_kore_lean_roots(roots: &[String]) -> Result<(), String> {
    for root in roots {
        let well_formed = root.split('.').all(|part| {
            part.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                && part
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '\''))
        });
        if !well_formed {
            return Err(format!("invalid KoreLean module root `{root}`"));
        }
        if ISOLATED_ROOTS.iter().any(|isolated| module_in_root(root, isolated)) {
            return Err(format!(
                "`{root}` is an isolated or reserved root and cannot be an allowed KoreLean root"
            ));
        }
    }
    Ok(())
}

impl AuditPolicy {
    /// Whether an export may contain `KoreLean.*` constants.
    #[must_use]
    pub fn permits_kore_lean_records(&self) -> bool {
        self.allow_kore_lean || !self.allow_kore_lean_roots.is_empty()
    }

    /// Whether `module` may reach `KoreLean.*` through its imports.
    #[must_use]
    pub fn module_allowed_kore_lean(&self, module: &str) -> bool {
        self.allow_kore_lean || self.in_kore_lean_root(module)
    }

    fn in_kore_lean_root(&self, module: &str) -> bool {
        self.allow_kore_lean_roots
            .iter()
            .any(|root| module_in_root(module, root))
    }

    /// Validate the roots for the package in `dir`, whose generated modules can be relocated.
    ///
    /// # Errors
    /// Returns the first root that [`validate_kore_lean_roots`] refuses or that holds generated
    /// modules.
    pub fn validate_for(&self, dir: &Path) -> io::Result<()> {
        validate_kore_lean_roots(&self.allow_kore_lean_roots).map_err(Error::other)?;
        let roots = spec_roots(dir)?;
        for root in &self.allow_kore_lean_roots {
            let first = root.split('.').next().unwrap_or(root);
            if roots.iter().any(|spec| first == spec.module())
                || dir.join(first).join(GENERATED).is_file()
            {
                return Err(Error::other(format!(
                    "`{root}` holds generated modules and cannot be an allowed KoreLean root"
                )));
            }
        }
        Ok(())
    }

    fn kore_lean_violations(&self, constants: &PackageConstants) -> Vec<String> {
        if self.allow_kore_lean {
            return Vec::new();
        }
        if self.allow_kore_lean_roots.is_empty() {
            return constants
                .kore_lean
                .iter()
                .map(|module| format!("forbidden KoreLean import `{module}`"))
                .collect();
        }
        let mut violations: Vec<String> = constants
            .kore_lean_importers
            .iter()
            .filter(|module| !self.module_allowed_kore_lean(module))
            .map(|module| {
                format!(
                    "forbidden KoreLean import in `{module}` (only [{}] may import KoreLean)",
                    self.allow_kore_lean_roots.join(", ")
                )
            })
            .collect();
        if !constants.kore_lean.is_empty() && constants.kore_lean_importers.is_empty() {
            violations.push("the Lean export lists KoreLean modules but no importer".to_owned());
        }
        violations
    }

    /// Whether the opaque constant `name` is permitted as one of `kore_lean_reprs`, the derived
    /// `Repr` definitions that modules of the external `KoreLean` library declare.
    fn permits_opaque(&self, name: &str, kore_lean_reprs: &BTreeSet<String>) -> bool {
        self.permits_kore_lean_records() && kore_lean_reprs.contains(name)
    }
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
    /// Sorted theorems of the required packages in the same export.
    /// A record without them predates the audit of those packages and does not deserialize.
    pub dependency_theorems: Vec<String>,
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
    challenge_module: String,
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
    !kayo_process::env_config::lean_no_sandbox()
}

const MAX_TEXT: u64 = 64 * 1024 * 1024;
const MAX_STDERR: u64 = 1024 * 1024;

fn read_text(path: impl AsRef<Path>) -> io::Result<String> {
    let mut text = String::new();
    if fs::File::open(path.as_ref())?
        .take(MAX_TEXT + 1)
        .read_to_string(&mut text)? as u64
        > MAX_TEXT
    {
        return Err(Error::other(format!(
            "{} exceeds audit text limit",
            path.as_ref().display()
        )));
    }
    Ok(text)
}

fn export_lines(mut reader: impl BufRead, limit: u64) -> impl Iterator<Item = io::Result<String>> {
    std::iter::from_fn(move || {
        let mut line = String::new();
        match reader.by_ref().take(limit + 1).read_line(&mut line) {
            Ok(0) => None,
            Ok(n) if n as u64 > limit => {
                Some(Err(Error::other("Lean export record exceeds audit limit")))
            }
            Ok(_) => {
                if line.ends_with('\n') {
                    line.pop();
                    if line.ends_with('\r') {
                        line.pop();
                    }
                }
                Some(Ok(line))
            }
            Err(e) => Some(Err(e)),
        }
    })
}

fn drain_stderr(stderr: Option<impl Read>) -> io::Result<String> {
    let mut bytes = Vec::new();
    if let Some(mut pipe) = stderr {
        pipe.by_ref().take(MAX_STDERR).read_to_end(&mut bytes)?;
        if io::copy(&mut pipe, &mut io::sink())? > 0 {
            return Err(Error::other("Lean exporter stderr exceeds audit limit"));
        }
    }
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

fn check_toolchain(dir: &Path) -> io::Result<()> {
    let actual = read_text(dir.join("lean-toolchain"))?;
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
///
/// # Errors
/// Fails when two source files provide the same module.
pub(crate) fn collect_modules(dir: &Path) -> io::Result<Vec<String>> {
    Ok(stage::module_files(dir, &|_| Ok(()))?.into_keys().collect())
}

/// Lake packages of this toolchain, by path from the repository root. Kayo ships them, so an audit
/// checks only those of their constants that the audited packages refer to.
const SHIPPED_PACKAGES: [(Option<&str>, &str); 4] = [
    (Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude"),
    (None, "lean/kayo-plausible"),
    (None, "lean/kayo-bridge"),
    (None, "kore-in-lean"),
];

/// Canonical directories of the packages that the Lake configuration of `dir` requires by path,
/// directly or through such a package, without those that Kayo ships.
///
/// # Errors
/// Fails for an unreadable Lake configuration and for a required directory that is missing.
pub(super) fn required_packages(dir: &Path) -> io::Result<BTreeSet<PathBuf>> {
    let shipped = shipped_packages();
    let mut packages = inputs::path_requirements(dir, &shipped)?;
    packages.retain(|package| !shipped.contains(package));
    Ok(packages)
}

fn uses_sources_config(dir: &Path) -> bool {
    read_text(dir.join("lakefile.lean")).is_ok_and(|src| src.contains("get_config? sources"))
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
///
/// Lake then builds each module beside its package instead of restoring it from a shared cache.
pub(crate) fn lake_command() -> kayo_process::ProcessSpec {
    kayo_process::ProcessSpec::new("lake")
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .env("LAKE_ARTIFACT_CACHE", "false")
}

/// Environment in which Lake restores no artifact: the directory `cache` replaces the cache of
/// the user, and nothing is downloaded.
fn private_cache(cache: PathBuf) -> Vec<(String, std::ffi::OsString)> {
    vec![
        ("LAKE_CACHE_DIR".to_owned(), cache.into_os_string()),
        ("LAKE_NO_CACHE".to_owned(), "true".into()),
        ("LAKE_ARTIFACT_CACHE".to_owned(), "false".into()),
    ]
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
    let modules = collect_modules(dir)?;
    verify_all_modules_are_default_targets(dir, &modules)?;
    ensure_lake_manifest(dir)
}

fn ensure_lake_manifest(dir: &Path) -> io::Result<()> {
    let manifest = dir.join("lake-manifest.json");
    if manifest.try_exists()? {
        return Ok(());
    }
    fs::write(manifest, inputs::path_manifest(dir)?)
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
        .filter(|s| !matches!(s.to_ascii_lowercase().as_str(), "" | "none" | "uses no axioms"))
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
/// The set is exported by the toolchain's own `leanexport` from an empty directory, inside the
/// read-only `bwrap` profile of the v2 harness, so no project can shadow a standard-library module.
/// Only a successful export is memoized; a failed export is retried by the next caller.
fn stdlib_opaques() -> io::Result<&'static BTreeSet<String>> {
    static STDLIB_OPAQUES: OnceLock<BTreeSet<String>> = OnceLock::new();
    if let Some(set) = STDLIB_OPAQUES.get() {
        return Ok(set);
    }
    let roots = STDLIB_OPAQUE_ROOTS.map(str::to_owned);
    let empty = tempfile::Builder::new()
        .prefix("kayo-stdlib-export-")
        .tempdir()?;
    let dir = empty.path().canonicalize()?;
    let (spec, _) = refine::sandboxed_tool(
        &dir,
        &toolchain_bin()?.join("leanexport"),
        &roots,
        &refine::LakeMounts::default(),
    )?;
    let set = collect_export_opaques(spec, &roots)?;
    Ok(STDLIB_OPAQUES.get_or_init(|| set))
}

fn collect_export_opaques(
    spec: kayo_process::ProcessSpec,
    modules: &[String],
) -> io::Result<BTreeSet<String>> {
    let mut child =
        kayo_process::StreamingChild::spawn(&spec.stderr_mode(kayo_process::StderrMode::Piped))
            .map_err(proc_err)?;
    let stdout = child
        .take_stdout()
        .ok_or_else(|| Error::other("missing leanexport stdout pipe"))?;
    let stderr = child.take_stderr();
    let err_thread = std::thread::spawn(move || drain_stderr(stderr));
    let mut opaques = BTreeSet::new();
    let mut names = BTreeMap::<u64, String>::new();
    names.insert(0, String::new());
    for line in export_lines(BufReader::new(stdout), MAX_TEXT) {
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
    let stderr_text = err_thread
        .join()
        .map_err(|_| Error::other("stderr reader panicked"))??;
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
        let pre = names.get(&pre).map_or("", String::as_str);
        let full = render_child(pre, &NamePart::Str(seg.to_owned()));
        names.insert(id, full);
    } else if let Some(n) = val.get("num")
        && let (Some(pre), Some(seg)) = (
            n.get("pre").and_then(serde_json::Value::as_u64),
            n.get("i").and_then(serde_json::Value::as_u64),
        )
    {
        let pre = names.get(&pre).map_or("", String::as_str);
        let full = render_child(pre, &NamePart::Num(seg));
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
    policy: &AuditPolicy,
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
        if !policy.permits_kore_lean_records() && name.starts_with("KoreLean.") {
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
        if !policy.permits_kore_lean_records() && name.starts_with("KoreLean.") {
            violations.push(format!("forbidden KoreLean import `{name}`"));
        }
        check_opaque(name, violations);
    } else if let Some(ind) = val.get("inductive") {
        for field in ["types", "ctors", "recs"] {
            for item in ind
                .get(field)
                .and_then(serde_json::Value::as_array)
                .into_iter()
                .flatten()
            {
                let name = resolve(item);
                if !policy.permits_kore_lean_records() && name.starts_with("KoreLean.") {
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
        if !policy.permits_kore_lean_records() && name.starts_with("KoreLean.") {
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
/// - Any `KoreLean.*` declaration when `policy` permits none
///
/// A policy that permits `KoreLean.*` needs the module that declares each constant, so
/// [`export_package`] enforces it.
///
/// Returns the declared package theorems found in the export.
fn verify_leanexport_policy(
    stage: &Stage,
    modules: &[String],
    policy: &AuditPolicy,
) -> io::Result<Vec<String>> {
    if modules.is_empty() {
        return Err(Error::other("no Lean modules found to audit"));
    }
    let export = tempfile::NamedTempFile::new()?;
    Ok(export_package(stage, modules, policy, export.path())?.theorems)
}

/// Run the exporter `spec` and `read` its output.
///
/// # Errors
/// Fails when the exporter does not exit successfully, whatever `read` returned: an export that
/// ends early can still be well formed.
fn read_export<T>(
    spec: &kayo_process::ProcessSpec,
    read: impl FnOnce(BufReader<std::process::ChildStdout>) -> io::Result<T>,
) -> io::Result<T> {
    let mut child = kayo_process::StreamingChild::spawn(spec).map_err(proc_err)?;
    let stdout = child
        .take_stdout()
        .ok_or_else(|| Error::other("missing Lean export stdout pipe"))?;
    let stderr = child.take_stderr();
    let err_thread = std::thread::spawn(move || drain_stderr(stderr));
    let result = read(BufReader::new(stdout));
    let status = child.wait()?;
    let stderr_text = err_thread
        .join()
        .map_err(|_| Error::other("stderr reader panicked"))??;
    if !status.success() {
        let read_error = result.err().map(|e| format!("\n{e}")).unwrap_or_default();
        return Err(Error::other(format!(
            "Lean export failed ({status}): {stderr_text}{read_error}"
        )));
    }
    result
}

/// Constants that one export declares.
#[derive(Debug)]
struct ExportedConstants {
    /// Those of the package theorems that the export declares, sorted.
    theorems: Vec<String>,
    /// Axioms, including those that no theorem uses, which `lake check` does not report.
    axioms: BTreeSet<String>,
    declared: BTreeSet<String>,
    /// Every constant that the export declares as a theorem.
    proved: BTreeSet<String>,
    /// [`PackageConstants::unselected`] of a package export.
    unselected: Vec<String>,
}

/// Copy the NDJSON `lines` of an export to `out`, enforce `policy` on them, and return the
/// constants that they declare, with only those theorems that are in `theorems`.
/// `kore_lean_reprs` holds the opaque constants that [`AuditPolicy::permits_opaque`] can permit.
///
/// # Errors
/// Fails when `violations` is not empty or an exported declaration violates `policy`.
fn verify_export(
    lines: impl Iterator<Item = io::Result<String>>,
    stdlib_opaques: &BTreeSet<String>,
    mut violations: Vec<String>,
    theorems: &BTreeSet<String>,
    kore_lean_reprs: &BTreeSet<String>,
    policy: &AuditPolicy,
    out: impl io::Write,
) -> io::Result<ExportedConstants> {
    use std::io::Write as _;
    let mut writer = io::BufWriter::new(out);
    let mut names = BTreeMap::from([(0, String::new())]);
    let mut declared = BTreeSet::new();
    let mut axioms = BTreeSet::new();
    let mut package_theorems = BTreeSet::new();
    let mut proved = BTreeSet::new();

    for line in lines {
        let line = line?;
        writer.write_all(line.as_bytes())?;
        writer.write_all(b"\n")?;
        if line.is_empty() || line.starts_with("{\"ie\":") || line.starts_with("{\"il\":") {
            continue;
        }
        let val: serde_json::Value = serde_json::from_str(&line).map_err(malformed_export)?;
        record_export_name(&val, &mut names);
        declared.extend(declared_name_ids(&val).filter_map(|id| names.get(&id).cloned()));
        if let Some(id) = val.pointer("/axiom/name").and_then(serde_json::Value::as_u64) {
            axioms.insert(names.get(&id).cloned().unwrap_or_default());
        }
        check_export_record(
            &val,
            &names,
            |name, violations| {
                if !stdlib_opaques.contains(name) && !policy.permits_opaque(name, kore_lean_reprs)
                {
                    violations.push(format!("non-total opaque/partial declaration `{name}`"));
                }
            },
            policy,
            &mut violations,
            |name| {
                proved.insert(name.to_owned());
                if theorems.contains(name) {
                    package_theorems.insert(name.to_owned());
                }
            },
        );
    }
    writer.flush()?;

    if !violations.is_empty() {
        violations.truncate(10);
        return Err(Error::other(format!(
            "Lean totality/isolation policy rejected package:\n  - {}",
            violations.join("\n  - ")
        )));
    }
    Ok(ExportedConstants {
        theorems: package_theorems.into_iter().collect(),
        axioms,
        declared,
        proved,
        unselected: Vec::new(),
    })
}

#[expect(clippy::needless_pass_by_value, reason = "used as a `map_err` function")]
fn malformed_export(e: serde_json::Error) -> Error {
    Error::other(format!("malformed leanexport NDJSON: {e}"))
}

/// Comment- and string-literal-aware source scan rejecting `@[implemented_by ...]` (which lives
/// outside the Lean kernel export and only affects compiled native codegen) and rejecting
/// user declarations placed inside reserved `Init`/`Std`/`Lean` namespaces.
fn scan_implemented_by(files: &[PathBuf]) -> io::Result<()> {
    for path in files {
        let src = read_text(path)?;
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

pub(crate) const DECLARATION_KEYWORDS: [&str; 11] = [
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
pub(crate) fn declares_reserved_namespace(src: &str) -> bool {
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

/// Lean's `isLetterLike`.
fn lean_letter_like(c: char) -> bool {
    let v = u32::from(c);
    ((0x3b1..=0x3c9).contains(&v) && v != 0x3bb)
        || ((0x391..=0x3a9).contains(&v) && v != 0x3a0 && v != 0x3a3)
        || (0x3ca..=0x3fb).contains(&v)
        || (0x1f00..=0x1ffe).contains(&v)
        || (0x2100..=0x214f).contains(&v)
        || (0x1d49c..=0x1d59f).contains(&v)
}

/// Lean's `isSubScriptAlnum`.
fn lean_subscript_alnum(c: char) -> bool {
    let v = u32::from(c);
    (0x2080..=0x2089).contains(&v) || (0x2090..=0x209c).contains(&v) || (0x1d62..=0x1d6a).contains(&v)
}

/// Lean's `isIdFirst`.
pub(super) fn lean_ident_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || lean_letter_like(c)
}

/// Lean's `isIdRest`.
pub(super) fn lean_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(c, '_' | '\'' | '!' | '?')
        || lean_letter_like(c)
        || lean_subscript_alnum(c)
}

/// Length in bytes of the Lean numeric literal at the start of `rest` (which starts with an
/// ASCII digit), following Lean's `numberFnAux`.
fn number_literal_len(rest: &str) -> usize {
    let b = rest.as_bytes();
    let digits = |from: usize, ok: fn(u8) -> bool| {
        let mut j = from;
        while j < b.len() && (ok(b[j]) || (b[j] == b'_' && j > from && j + 1 < b.len() && ok(b[j + 1]))) {
            j += 1;
        }
        j
    };
    if b[0] == b'0' && b.len() > 2 {
        let radix: Option<fn(u8) -> bool> = match b[1] {
            b'x' | b'X' => Some(|c: u8| c.is_ascii_hexdigit()),
            b'b' | b'B' => Some(|c: u8| matches!(c, b'0' | b'1')),
            b'o' | b'O' => Some(|c: u8| (b'0'..=b'7').contains(&c)),
            _ => None,
        };
        if let Some(ok) = radix
            && ok(b[2])
        {
            return digits(2, ok);
        }
    }
    let dec = |c: u8| c.is_ascii_digit();
    let mut j = digits(0, dec);
    if b.get(j) == Some(&b'.') && b.get(j + 1).is_some_and(u8::is_ascii_digit) {
        j = digits(j + 1, dec);
    }
    if matches!(b.get(j), Some(b'e' | b'E')) {
        let sign = usize::from(matches!(b.get(j + 1), Some(b'+' | b'-')));
        if b.get(j + 1 + sign).is_some_and(u8::is_ascii_digit) {
            j = digits(j + 1 + sign, dec);
        }
    }
    j
}

/// Length in bytes of the Lean character literal at the start of `rest` (which starts with `'`).
pub(super) fn char_literal_len(rest: &str) -> Option<usize> {
    let body = &rest[1..];
    let mut chars = body.char_indices();
    let (_, first) = chars.next()?;
    if first == '\\' {
        let (_, kind) = chars.next()?;
        let digits = match kind {
            'x' => 2,
            'u' => 4,
            _ => 0,
        };
        for _ in 0..digits {
            chars.next()?;
        }
    }
    let (at, close) = chars.next()?;
    (close == '\'').then_some(1 + at + 1)
}

/// Length in bytes of the Lean raw string literal at the start of `rest` (which starts with
/// `r`), if one starts there.
fn raw_string_len(rest: &str) -> Option<usize> {
    let hashes = rest[1..].bytes().take_while(|b| *b == b'#').count();
    if rest.as_bytes().get(1 + hashes) != Some(&b'"') {
        return None;
    }
    let open = 2 + hashes;
    let close = format!("\"{}", "#".repeat(hashes));
    rest[open..]
        .find(&close)
        .map_or(Some(rest.len()), |at| Some(open + at + close.len()))
}

/// Length in bytes of the Lean string literal at the start of `rest` (which starts with `"`).
pub(super) fn string_len(rest: &str) -> usize {
    let bytes = rest.as_bytes();
    let mut i = 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return i + 1,
            _ => i += 1,
        }
    }
    bytes.len()
}

/// Code of a Lean source with comments removed, keeping every line break.
///
/// String, raw string and character literals are blanked, except that with `keep_braced` the
/// contents of a string literal that contains `{` (a possible interpolation) are kept.
/// `«…»` identifiers keep their contents without their quotes being interpreted.
pub(crate) fn lean_code(src: &str, keep_braced: bool) -> String {
    fn push_blank(code: &mut String, skipped: &str) {
        code.push(' ');
        code.extend(skipped.chars().filter(|c| *c == '\n'));
    }
    let mut code = String::with_capacity(src.len());
    let mut i = 0_usize;
    let mut in_ident = false;
    while i < src.len() {
        let rest = &src[i..];
        if rest.starts_with("--") {
            i += rest.find('\n').unwrap_or(rest.len());
            code.push(' ');
            in_ident = false;
            continue;
        }
        if rest.starts_with("/-") {
            let mut depth = 0_usize;
            let mut j = 0_usize;
            while j < rest.len() {
                if rest[j..].starts_with("/-") {
                    depth += 1;
                    j += 2;
                } else if rest[j..].starts_with("-/") {
                    depth -= 1;
                    j += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    j += rest[j..].chars().next().map_or(1, char::len_utf8);
                }
            }
            push_blank(&mut code, &rest[..j]);
            i += j;
            in_ident = false;
            continue;
        }
        let ch = rest.chars().next().unwrap_or(' ');
        if ch == '«' {
            let close = rest.find('»').map_or(rest.len(), |at| at + '»'.len_utf8());
            let inner = rest['«'.len_utf8()..close]
                .strip_suffix('»')
                .unwrap_or(&rest['«'.len_utf8()..close]);
            code.push_str(inner);
            i += close;
            in_ident = false;
            continue;
        }
        if ch == 'r'
            && !in_ident
            && let Some(len) = raw_string_len(rest)
        {
            push_blank(&mut code, &rest[..len]);
            i += len;
            in_ident = false;
            continue;
        }
        if ch == '"' {
            let len = string_len(rest);
            let inner = &rest[1..len.max(1)];
            if keep_braced && inner.contains('{') {
                code.push(' ');
                code.push_str(inner.strip_suffix('"').unwrap_or(inner));
            }
            push_blank(&mut code, &rest[..len]);
            i += len;
            in_ident = false;
            continue;
        }
        if ch == '\''
            && !in_ident
            && !rest[1..].starts_with('\'')
            && let Some(len) = char_literal_len(rest)
        {
            code.push(' ');
            i += len;
            continue;
        }
        if !in_ident && ch.is_ascii_digit() {
            let len = number_literal_len(rest);
            code.push_str(&rest[..len]);
            i += len;
            continue;
        }
        in_ident = if in_ident { lean_ident_char(ch) } else { lean_ident_first(ch) };
        code.push(ch);
        i += ch.len_utf8();
    }
    code
}

fn strip_comments_and_strings(src: &str) -> String {
    lean_code(src, false)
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
        read_text(&lakefile_lean)?
    } else if lakefile_toml.is_file() {
        read_text(&lakefile_toml)?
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
            // root, or glob), e.g. `lean_lib Spec`, `lean_lib KayoBridgeExamples where globs := #[.submodules `examples, .one `KayoBridge.RuleOutcome]`.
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

const PROVENANCE_POLICY: &str = "toolchain-olean-v1";
const PROVENANCE: &str = include_str!("audit/Provenance.lean");

const EXPORT_IMPORT: &str = "import LeanExport.Basic\n";

/// Lean program of [`export_package`], after [`refine::NAME_PARTS_HEADER`], with JSON arguments
/// `<search path> <package directory> <dependency directory> <KoreLean library> <audited module>...`.
///
/// It exports the constants of the package with their reference closure in the format of
/// `leanexport`, after one line that holds a [`PackageConstants`].
/// The audited packages own each library directory of the search path that is inside the stage and
/// outside the directory of fetched dependencies, and each one that holds an audited module.
/// The first line names every module there that the audit did not select.
/// An unsafe constant is omitted, as `leanexport` does, and so is the internal partial definition
/// that the compiler declares beside a recursive function: no safe constant can refer to either.
/// A module belongs to a standard library only if its artifact is in the toolchain, so a
/// dependency module of that name does not.
/// The modules are imported without environment extensions, so no code of the package runs.
/// The environment lists every module after its imports, so one pass finds the modules that reach
/// `KoreLean`.
const PACKAGE_EXPORT_PROGRAM: &str = r#"
def kayoExport (trusted : KayoTrusted) (args : List String) : IO Unit := do
  let path :: dir :: fetched :: koreLib :: modules := args
    | throw <| IO.userError "missing arguments"
  let path := System.SearchPath.parse path
  let toolchain ← getBuildDir
  initSearchPath toolchain path
  let inside (dir file : System.FilePath) : Bool :=
    file.toString.startsWith (dir.toString ++ System.FilePath.pathSeparator.toString)
  let audited := modules.toArray.map String.toName
  let env ← importModules (audited.map ({ module := · })) {} (loadExts := false)
  let origins ← kayoCheckOrigins trusted env
  let auditedSet := Std.HashSet.ofArray audited
  let mut own := path.filter fun lib => inside dir lib && !inside fetched lib
  for m in env.header.moduleNames, origin in origins do
    if auditedSet.contains m then
      own := own ++ path.filter fun lib => inside lib origin.path && !own.contains lib
  let koreLib ← if env.header.moduleNames.any (·.getRoot == `KoreLean) then
    IO.FS.realPath koreLib
  else pure (System.FilePath.mk koreLib)
  let mut constants := #[]
  let mut opaques := #[]
  let mut koreReprs := #[]
  let mut foreignKore := #[]
  let mut reachesKore : Std.HashMap Name Bool := {}
  let mut koreImporters := #[]
  let mut unselected := #[]
  for m in env.header.moduleNames, data in env.header.moduleData, origin in origins do
    let mut reaches := m.getRoot == `KoreLean
    for imp in data.imports do
      let some importReaches := reachesKore[imp.module]?
        | throw <| IO.userError s!"import {imp.module} of {m} does not precede it"
      reaches := reaches || importReaches
    reachesKore := reachesKore.insert m reaches
    if m.getRoot == `KoreLean then
      unless inside koreLib origin.canonical do
        foreignKore := foreignKore.push m
    if own.any (inside · origin.path) then
      unless auditedSet.contains m do
        unselected := unselected.push m
      if reaches then
        koreImporters := koreImporters.push m
      for name in data.constNames do
        let some info := env.find? name
          | throw <| IO.userError s!"{name} is not in the environment"
        unless info.isUnsafe || (info.isPartial && name.isInternal) do
          constants := constants.push name
    else if [`Init, `Std, `Lean].contains m.getRoot && origin.standard then
      for info in data.constants do
        if info matches .opaqueInfo _ then
          opaques := opaques.push info.name
    else if m.getRoot == `KoreLean then
      for info in data.constants do
        if info matches .opaqueInfo _ && info.name.toString.startsWith "KoreLean.instRepr" then
          koreReprs := koreReprs.push info.name
  IO.println (Json.mkObj [("own", toJson (constants.map kayoNameParts)),
    ("provenance", toJson "toolchain-olean-v1"),
    ("stdlib_opaques", toJson (opaques.map kayoNameParts)),
    ("kore_lean_repr_opaques", toJson (koreReprs.map kayoNameParts)),
    ("kore_lean", toJson (env.header.moduleNames.filter (·.getRoot == `KoreLean))),
    ("kore_lean_importers", toJson koreImporters),
    ("foreign_kore_lean", toJson foreignKore),
    ("unselected", toJson unselected)]).compress
  LeanExport.dumpEnv env (some constants.toList)

#eval show CoreM Unit from do
  let trusted ← kayoTrusted (← getEnv)
  let some file ← IO.getEnv "KAYO_EXPORT_ARGS"
    | throwError "missing export argument file"
  let args ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind (fromJson? (α := List String)))
  try
    -- #eval buffers stdout. Write directly to the export pipe in the Linux sandbox.
    if System.Platform.isWindows then
      kayoExport trusted args
    else
      let pipe ← IO.FS.Handle.mk "/dev/stdout" .write
      IO.withStdout (IO.FS.Stream.ofHandle pipe) (kayoExport trusted args)
      pipe.flush
  catch e =>
    IO.eprintln (← e.toMessageData.toString)
    throw e
"#;

/// First line that [`PACKAGE_EXPORT_PROGRAM`] prints.
#[derive(Deserialize)]
struct PackageConstants {
    provenance: String,
    /// Constants that the export must declare.
    own: Vec<LeanName>,
    /// The `opaque` constants of the imported `Init`, `Std` and `Lean` modules of the toolchain.
    stdlib_opaques: Vec<LeanName>,
    /// The `opaque` constants under `KoreLean.instRepr` that `KoreLean` modules outside the
    /// package declare.
    #[serde(default)]
    kore_lean_repr_opaques: Vec<LeanName>,
    /// Imported modules of the `KoreLean` library.
    kore_lean: Vec<String>,
    /// Modules of the package that are in `KoreLean` or import it, directly or transitively.
    #[serde(default)]
    kore_lean_importers: Vec<String>,
    /// Modules of the audited packages that the modules to export import without being among them.
    #[serde(default)]
    unselected: Vec<String>,
    /// Imported modules named `KoreLean` or below it that are not from the shipped library.
    #[serde(default)]
    foreign_kore_lean: Vec<String>,
}

/// Export every constant of the audited packages in `stage`, with the constants they refer to, to
/// `export_out`, and enforce Kayo's totality and isolation policy on those exact bytes. `modules`
/// are the modules to import.
///
/// A constant of the toolchain or of another dependency that no exported constant refers to is
/// not exported.
fn export_package(
    stage: &Stage,
    modules: &[String],
    policy: &AuditPolicy,
    export_out: &Path,
) -> io::Result<ExportedConstants> {
    let mut program = tempfile::Builder::new()
        .prefix("kayo-lean-export-")
        .suffix(".lean")
        .tempfile()?;
    let source = [
        refine::TRUSTED_IMPORTS,
        EXPORT_IMPORT,
        refine::NAME_PARTS_HEADER,
        PROVENANCE,
        PACKAGE_EXPORT_PROGRAM,
    ]
    .concat();
    io::Write::write_all(&mut program, source.as_bytes())?;
    // The package is not on the search path of the program itself, so it cannot shadow a module
    // that the program imports.
    let kore_lean = stage.kore_lean_library()?;
    let text = |path: &Path| path.to_string_lossy().into_owned();
    let mut args = vec![
        stage.lean_path()?.to_owned(),
        text(&stage.tree()),
        text(&stage.fetched()),
        text(&kore_lean),
    ];
    args.extend_from_slice(modules);
    let mut arguments = tempfile::NamedTempFile::new()?;
    serde_json::to_writer(&mut arguments, &args)?;
    let spec = stage
        .exporter(
            "lean",
            &["-DstderrAsMessages=false".to_owned(), text(program.path())],
            &[program.path(), arguments.path(), &kore_lean],
            vec![(
                "KAYO_EXPORT_ARGS".to_owned(),
                arguments.path().as_os_str().to_owned(),
            )],
        )?
        .env_remove("LEAN_PATH")
        .stderr_mode(kayo_process::StderrMode::Piped);
    let theorems = discover_package_theorems(&stage.original)?;
    let exported = read_export(&spec, |export| {
        read_package_export(export, &theorems, policy, fs::File::create(export_out)?)
    })?;
    let audited = stage.audited_modules();
    if let Some(module) = exported.unselected.iter().find(|m| !audited.contains(m)) {
        return Err(Error::other(format!(
            "`{module}` is imported from an audited package, but it is not one of its modules"
        )));
    }
    Ok(exported)
}

/// Copy the export printed by [`PACKAGE_EXPORT_PROGRAM`] to `out`, enforce `policy` on it, and
/// return those of `theorems` that it contains.
///
/// # Errors
/// Fails when a constant that the first line lists is not declared in the export.
/// `lake check --from-export` accepts an export that lacks constants, so no later step does.
fn read_package_export(
    export: impl BufRead,
    theorems: &BTreeSet<String>,
    policy: &AuditPolicy,
    out: impl io::Write,
) -> io::Result<ExportedConstants> {
    validate_kore_lean_roots(&policy.allow_kore_lean_roots).map_err(Error::other)?;
    let mut lines = export_lines(export, MAX_TEXT);
    let first = lines
        .next()
        .ok_or_else(|| Error::other("the Lean export is empty"))??;
    let constants: PackageConstants = serde_json::from_str(&first).map_err(malformed_export)?;
    let rendered = |names: &[LeanName]| -> BTreeSet<String> {
        names.iter().map(LeanName::to_string).collect()
    };
    if constants.provenance != PROVENANCE_POLICY {
        return Err(Error::other("missing standard declaration provenance"));
    }
    let opaques = rendered(&constants.stdlib_opaques);
    let kore_lean_reprs = rendered(&constants.kore_lean_repr_opaques);
    let own = rendered(&constants.own);
    let mut violations = policy.kore_lean_violations(&constants);
    violations.extend(constants.foreign_kore_lean.iter().map(|module| {
        format!("`{module}` is not a module of the KoreLean library that Kayo ships")
    }));
    let mut exported =
        verify_export(lines, &opaques, violations, theorems, &kore_lean_reprs, policy, out)?;
    exported.unselected = constants.unselected;
    let mut missing = own.iter().filter(|name| !exported.declared.contains(*name));
    if let Some(name) = missing.next() {
        return Err(Error::other(format!(
            "the Lean export lacks {} constant(s) of the package, among them `{name}`",
            missing.count() + 1
        )));
    }
    Ok(exported)
}

/// Name identifiers of the constants that one export record declares.
fn declared_name_ids(record: &serde_json::Value) -> impl Iterator<Item = u64> {
    let single = ["axiom", "def", "opaque", "quot", "thm"]
        .into_iter()
        .filter_map(|kind| record.get(kind));
    let inductive = ["types", "ctors", "recs"]
        .into_iter()
        .filter_map(|field| record.get("inductive")?.get(field)?.as_array())
        .flatten();
    single
        .chain(inductive)
        .filter_map(|constant| constant.get("name")?.as_u64())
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

/// Evidence requirements of one kernel replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ReplayPolicy {
    sandboxed: bool,
    paranoid: bool,
}

/// Kernel verdicts on one immutable export, as stored in the replay cache.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, Deserialize)]
struct ReplayEvidence {
    judgement: String,
    sandboxed: bool,
    /// Judgement of every checker that ran, by name.
    kernels: BTreeMap<String, String>,
    axioms: Vec<String>,
}

impl ReplayEvidence {
    /// Names of the successful checkers.
    ///
    /// A fresh replay and a cached record pass through this one check,
    /// so a cache hit never carries less evidence than a live run.
    fn validate(&self, policy: ReplayPolicy) -> io::Result<Vec<String>> {
        if policy.sandboxed && !self.sandboxed {
            return Err(Error::other(
                "kernel replay ran without the required sandbox",
            ));
        }
        if self.judgement != "accepted" {
            return Err(Error::other(format!(
                "kernel replay rejected package: judgement={}",
                self.judgement
            )));
        }
        let reports = self
            .kernels
            .iter()
            .map(|(name, judgement)| {
                let step = StepOutcome {
                    judgement: judgement.clone(),
                    output: serde_json::Value::Null,
                };
                (name.clone(), step)
            })
            .collect();
        let kernels = verify_kernel_reports(&reports, policy.paranoid, "kernel replay")?;
        if let Some(axiom) = self
            .axioms
            .iter()
            .find(|axiom| !PERMITTED_AXIOMS.contains(&axiom.as_str()))
        {
            return Err(Error::other(format!(
                "kernel replay reported non-standard axiom `{axiom}`"
            )));
        }
        Ok(kernels)
    }
}

/// Replay through `run` unless `cache` holds evidence that satisfies `policy` in full.
///
/// Only validated evidence is stored, and an invalid record counts as a miss.
fn replay_cached(
    cache: Option<(&dyn ArtifactCache, &CacheKey)>,
    policy: ReplayPolicy,
    run: impl FnOnce() -> io::Result<ReplayEvidence>,
) -> io::Result<(ReplayEvidence, Vec<String>)> {
    if let Some((cache, key)) = cache
        && let Some(hit) = load_outcome_record::<ReplayEvidence>(cache, key)
        && let Ok(kernels) = hit.validate(policy)
    {
        return Ok((hit, kernels));
    }
    let evidence = run()?;
    let kernels = evidence.validate(policy)?;
    if let Some((cache, key)) = cache {
        store_outcome_record(cache, key, &evidence);
    }
    Ok((evidence, kernels))
}

/// `bin` directory of the pinned toolchain, where Lake finds every bundled checker.
fn toolchain_bin() -> io::Result<PathBuf> {
    static BIN: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    BIN.get_or_init(|| {
        let output = kayo_process::ProcessSpec::new("lean")
            .env("ELAN_TOOLCHAIN", TOOLCHAIN)
            .arg("--print-prefix")
            .timeout(std::time::Duration::from_secs(30))
            .run()
            .map_err(|err| err.to_string())?;
        if !output.success() {
            return Err(format!(
                "lean --print-prefix failed ({}): {}",
                output.status,
                output.stderr_lossy()
            ));
        }
        let bin = Path::new(output.stdout_lossy().trim()).join("bin");
        if bin.is_dir() {
            Ok(bin)
        } else {
            Err(format!("Lean toolchain has no {}", bin.display()))
        }
    })
    .clone()
    .map_err(Error::other)
}

/// Resolve `name` as Lake's `whichExe` does, without leaving the result to a cleared `PATH`.
fn resolve_executable(name: &OsStr) -> io::Result<PathBuf> {
    let direct = Path::new(name);
    if direct.components().count() > 1 {
        return std::path::absolute(direct);
    }
    let path = kayo_process::env_config::path_env().unwrap_or_default();
    std::env::split_paths(&path)
        .filter(|dir| !dir.as_os_str().is_empty())
        .map(|dir| dir.join(name))
        .find(|candidate| candidate.is_file())
        .ok_or_else(|| {
            Error::other(format!(
                "`{}` was not found on PATH",
                name.to_string_lossy()
            ))
        })
}

/// Executables that put a checker under Lake's `bwrap` sandbox.
struct Sandbox {
    env: PathBuf,
    bwrap: PathBuf,
}

impl Sandbox {
    fn resolve() -> io::Result<Self> {
        let bwrap = kayo_process::env_config::comparator_bwrap().unwrap_or_else(|| "bwrap".into());
        Ok(Self {
            env: resolve_executable(OsStr::new("env"))?,
            bwrap: resolve_executable(&bwrap)?,
        })
    }
}

fn file_digest(domain: &[u8], path: &Path) -> io::Result<blake3::Hash> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(domain);
    io::copy(&mut fs::File::open(path)?, &mut hasher)?;
    Ok(hasher.finalize())
}

/// Identity of a file's current contents for memoisation: device, inode, size, mtime and ctime
/// (a rewrite in place within one mtime tick still moves ctime).
type FileStat = (u64, u64, u64, Option<std::time::SystemTime>, i64, i64);

#[cfg(unix)]
fn file_stat(meta: &fs::Metadata) -> FileStat {
    use std::os::unix::fs::MetadataExt as _;
    (
        meta.dev(),
        meta.ino(),
        meta.len(),
        meta.modified().ok(),
        meta.ctime(),
        meta.ctime_nsec(),
    )
}

#[cfg(not(unix))]
fn file_stat(meta: &fs::Metadata) -> FileStat {
    (0, 0, meta.len(), meta.modified().ok(), 0, 0)
}

/// Digest of an executable, memoized under its path and full [`FileStat`].
fn executable_digest(path: &Path) -> io::Result<String> {
    type Stat = FileStat;
    static MEMO: Mutex<BTreeMap<PathBuf, (Stat, String)>> = Mutex::new(BTreeMap::new());

    let meta = fs::metadata(path)?;
    let stat: Stat = file_stat(&meta);
    let known = MEMO
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .get(path)
        .filter(|(seen, _)| *seen == stat)
        .map(|(_, digest)| digest.clone());
    if let Some(digest) = known {
        return Ok(digest);
    }
    let digest = file_digest(b"kayo-lang-verify:v1:lean-checker\0", path)?
        .to_hex()
        .to_string();
    MEMO.lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(path.to_owned(), (stat, digest.clone()));
    Ok(digest)
}

/// Executable digest of every tool whose verdict enters the replay evidence under `policy`.
fn replay_tools(
    policy: ReplayPolicy,
    bin: &Path,
    sandbox: Option<&Sandbox>,
) -> io::Result<BTreeMap<String, String>> {
    let mut tools = BTreeMap::new();
    let mut add = |name: &str, path: &Path| -> io::Result<()> {
        tools.insert(name.to_owned(), executable_digest(path)?);
        Ok(())
    };
    add("lean", &bin.join("lean"))?;
    add("lake", &bin.join("lake"))?;
    add(LEAN_DEFAULT, &bin.join("leanchecker"))?;
    if policy.paranoid {
        for kernel in &BUNDLED_KERNELS {
            add(kernel.name, &bin.join(kernel.exe))?;
        }
    }
    if let Some(sandbox) = sandbox {
        add("bwrap", &sandbox.bwrap)?;
    }
    let probe = blake3::hash(
        [
            refine::TRUSTED_IMPORTS,
            EXPORT_IMPORT,
            refine::NAME_PARTS_HEADER,
            PROVENANCE,
            PACKAGE_EXPORT_PROGRAM,
            refine::PACKAGE_OWNED_PROBE,
        ]
        .concat()
        .as_bytes(),
    );
    tools.insert(
        "provenance".to_owned(),
        format!("{TOOLCHAIN}/{PROVENANCE_POLICY}/{probe}"),
    );
    Ok(tools)
}

/// The trust base of a package audit under `(sandboxed, paranoid)`: the executable digest of
/// `lean`, `lake`, `leanchecker`, the provenance policy, every bundled kernel when paranoid, and `bwrap` plus `env` when
/// sandboxed, folded into one digest. Memoised per process on each executable's [`FileStat`].
///
/// # Errors
/// Returns an error when the pinned toolchain or a sandbox executable cannot be resolved or read.
pub fn trust_base_digest(sandboxed: bool, paranoid: bool) -> io::Result<kayo_kore::ContentDigest> {
    let sandbox = sandboxed.then(Sandbox::resolve).transpose()?;
    let policy = ReplayPolicy {
        sandboxed,
        paranoid,
    };
    let mut tools = replay_tools(policy, &toolchain_bin()?, sandbox.as_ref())?;
    if let Some(sandbox) = &sandbox {
        tools.insert("env".to_owned(), executable_digest(&sandbox.env)?);
    }
    Ok(fold_trust_base(&tools))
}

fn fold_trust_base(tools: &BTreeMap<String, String>) -> kayo_kore::ContentDigest {
    let mut h = blake3::Hasher::new();
    kayo_cas_core::update_len_prefixed(&mut h, b"kayo-lang-verify:v1:lean-trust-base");
    h.update(&(tools.len() as u64).to_le_bytes());
    for (name, digest) in tools {
        kayo_cas_core::update_len_prefixed(&mut h, name.as_bytes());
        kayo_cas_core::update_len_prefixed(&mut h, digest.as_bytes());
    }
    kayo_kore::ContentDigest::from_bytes(*h.finalize().as_bytes())
}

/// Inputs shared by every checker that replays one export.
struct KernelContext<'a> {
    dir: &'a Path,
    export: &'a Path,
    bin: &'a Path,
    sandbox: Option<&'a Sandbox>,
    /// Working directory of the checker, as Lake's `osTmpdir`.
    cwd: PathBuf,
    threads: Option<OsString>,
}

/// Command line of one bundled checker, as Lake's `runExternalKernel` and `buildSandboxArgs`
/// assemble it: the root is read-only, home and temporary directories are covered, the
/// environment and every namespace are dropped, and only the checker's inputs are bound back.
fn kernel_command(
    kernel: &BundledKernel,
    context: &KernelContext<'_>,
    config: Option<&Path>,
) -> Vec<OsString> {
    let exe = context.bin.join(kernel.exe);
    let prefix = context.bin.parent().unwrap_or(context.bin);
    let mut argv = Vec::<OsString>::new();
    if let Some(sandbox) = context.sandbox {
        argv.extend([
            sandbox.env.clone().into_os_string(),
            "-i".into(),
            sandbox.bwrap.clone().into_os_string(),
        ]);
        argv.extend(
            [
                "--ro-bind",
                "/",
                "/",
                "--tmpfs",
                "/home",
                "--tmpfs",
                "/root",
                "--tmpfs",
                "/run/user",
                "--tmpfs",
                "/tmp",
                "--dir",
                "/tmp/home",
                "--dev",
                "/dev",
                "--proc",
                "/proc",
                "--clearenv",
                "--tmpfs",
                "/run",
                "--tmpfs",
                "/var",
            ]
            .map(OsString::from),
        );
        for path in config
            .into_iter()
            .chain([context.export, exe.as_path(), prefix])
        {
            let path = path.as_os_str();
            argv.extend([OsStr::new("--ro-bind"), path, path].map(OsStr::to_os_string));
        }
        if let Some(threads) = &context.threads {
            argv.extend(
                [
                    OsStr::new("--setenv"),
                    OsStr::new("LEAN_NUM_THREADS"),
                    threads.as_os_str(),
                ]
                .map(OsStr::to_os_string),
            );
        }
        argv.extend(
            [
                "--setenv",
                "LEAN_ABORT_ON_PANIC",
                "1",
                "--setenv",
                "HOME",
                "/tmp/home",
                "--unshare-all",
                "--die-with-parent",
                "--new-session",
                "--chdir",
            ]
            .map(OsString::from),
        );
        argv.extend([context.cwd.clone().into_os_string(), "--".into()]);
    }
    argv.push(exe.into_os_string());
    argv.extend(kernel.args.iter().map(|arg| OsString::from(*arg)));
    argv.push(config.unwrap_or(context.export).into());
    argv
}

/// The configuration Lake writes for a checker that does not take the export path.
fn kernel_config(export: &Path) -> io::Result<tempfile::NamedTempFile> {
    use std::io::Write as _;
    let export = export
        .to_str()
        .ok_or_else(|| Error::other("export path is not UTF-8"))?;
    let mut file = tempfile::Builder::new()
        .prefix("kayo-lean-kernel-")
        .suffix(".json")
        .tempfile()?;
    let config = serde_json::json!({
        "use_stdin": false,
        "export_file_path": export,
        "permitted_axioms": PERMITTED_AXIOMS,
        "unpermitted_axiom_hard_error": false,
        "num_threads": 4,
        "nat_extension": true,
        "string_extension": true,
    });
    file.write_all(config.to_string().as_bytes())?;
    file.flush()?;
    Ok(file)
}

fn run_kernel_process(
    kernel: &BundledKernel,
    context: &KernelContext<'_>,
) -> io::Result<kayo_process::ProcessOutput> {
    let config = kernel
        .config
        .then(|| kernel_config(context.export))
        .transpose()?;
    let command = kernel_command(
        kernel,
        context,
        config.as_ref().map(tempfile::NamedTempFile::path),
    );
    let Some((program, args)) = command.split_first() else {
        return Err(Error::other("empty kernel command"));
    };
    let mut spec = kayo_process::ProcessSpec::new(program)
        .args(args)
        .timeout(std::time::Duration::from_secs(600));
    spec = if context.sandbox.is_some() {
        spec.current_dir(context.dir)
    } else {
        spec.current_dir(&context.cwd)
            .env("LEAN_ABORT_ON_PANIC", "1")
    };
    spec.run().map_err(proc_err)
}

/// Lake's verdict on one checker: it accepts the export exactly when it exits with status zero.
fn run_kernel(kernel: &BundledKernel, context: &KernelContext<'_>) -> StepOutcome {
    let (judgement, output) = match run_kernel_process(kernel, context) {
        Ok(output) if output.success() => ("success", serde_json::Value::Null),
        Ok(output) => (
            "failure",
            serde_json::json!({"proc": {
                "stdout": output.stdout_lossy(),
                "stderr": format!(
                    "{}\n{} exited with {}",
                    output.stderr_lossy(),
                    kernel.name,
                    output.status
                ),
            }}),
        ),
        Err(err) => (
            "failure",
            serde_json::json!({"str": {"string": format!(
                "Error while interacting with {} kernel: {err}",
                kernel.name
            )}}),
        ),
    };
    StepOutcome {
        judgement: judgement.to_owned(),
        output,
    }
}

/// Run every job on at most `workers` threads and return the results in job order.
fn run_bounded<T: Send, R: Send>(
    jobs: Vec<T>,
    workers: usize,
    run: impl Fn(T) -> R + Sync,
) -> io::Result<Vec<R>> {
    let total = jobs.len();
    let queue = Mutex::new(jobs.into_iter().enumerate());
    let results = Mutex::new(Vec::with_capacity(total));
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for _ in 0..workers.clamp(1, total.max(1)) {
            handles.push(scope.spawn(|| {
                loop {
                    let next = queue.lock().unwrap_or_else(PoisonError::into_inner).next();
                    let Some((index, job)) = next else {
                        break;
                    };
                    let result = run(job);
                    results
                        .lock()
                        .unwrap_or_else(PoisonError::into_inner)
                        .push((index, result));
                }
            }));
        }
        for handle in handles {
            // A panic leaves its job without a result, which the count below reports.
            let _ = handle.join();
        }
    });
    let mut results = results.into_inner().unwrap_or_else(PoisonError::into_inner);
    if results.len() != total {
        return Err(Error::other("a kernel checker thread panicked"));
    }
    results.sort_by_key(|(index, _)| *index);
    Ok(results.into_iter().map(|(_, result)| result).collect())
}

/// Number of checkers that may replay one export at the same time.
fn kernel_jobs() -> usize {
    kayo_process::env_config::lean_kernel_jobs()
        .unwrap_or_else(|| {
            std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
        })
        .min(PARANOID_CHECKERS.len())
}

/// Run `lake check --from-export <export> [--paranoid] --json` in `dir` and parse its report.
fn lake_check_from_export(
    stage: &Stage,
    export: &Path,
    policy: ReplayPolicy,
) -> io::Result<LakeCheckJson> {
    let mut spec = stage
        .lake(&stage.package)
        .arg("check")
        .arg("--from-export")
        .arg(export)
        .timeout(std::time::Duration::from_secs(600));
    if policy.paranoid {
        spec = spec.arg("--paranoid");
    }
    if !policy.sandboxed {
        spec = spec.arg("--inadvisably-no-sandbox");
    }
    let output = spec.arg("--json").run().map_err(proc_err)?;
    if !output.success() {
        return Err(format_sandbox_hint(&output, "lake check --from-export"));
    }
    parse_lake_json(
        &String::from_utf8_lossy(&output.stdout),
        "lake check --from-export",
    )
}

/// Replay with Lake alone, which runs every checker `policy` requires in sequence.
fn replay_with_lake(
    stage: &Stage,
    export: &Path,
    policy: ReplayPolicy,
) -> io::Result<ReplayEvidence> {
    let parsed = lake_check_from_export(stage, export, policy)?;
    let (_, axioms) = validate_lake_check_json(&parsed, policy.paranoid, true)?;
    Ok(ReplayEvidence {
        judgement: parsed.judgement,
        sandboxed: parsed.sandboxed,
        kernels: parsed
            .report
            .kernel_reports
            .into_iter()
            .map(|(name, step)| (name, step.judgement))
            .collect(),
        axioms,
    })
}

enum ReplayOutput {
    Lake(Box<io::Result<LakeCheckJson>>),
    Kernel(&'static str, StepOutcome),
}

/// Replay the export through all six pinned checkers on at most `workers` threads.
///
/// `lake check` without `--paranoid` checks the axioms and runs `Lean default`,
/// while each bundled checker runs beside it under the sandbox Lake would give it.
fn replay_concurrently(
    stage: &Stage,
    export: &Path,
    policy: ReplayPolicy,
    bin: &Path,
    sandbox: Option<&Sandbox>,
    workers: usize,
) -> io::Result<ReplayEvidence> {
    let export = fs::canonicalize(export)?;
    let context = KernelContext {
        dir: &stage.package,
        export: &export,
        bin,
        sandbox,
        cwd: std::env::temp_dir(),
        threads: kayo_process::env_config::lean_num_threads(),
    };
    let lake_policy = ReplayPolicy {
        paranoid: false,
        ..policy
    };
    let jobs: Vec<Option<&'static BundledKernel>> = std::iter::once(None)
        .chain(BUNDLED_KERNELS.iter().map(Some))
        .collect();
    let outputs = run_bounded(jobs, workers, |job| match job {
        None => ReplayOutput::Lake(Box::new(lake_check_from_export(stage, &export, lake_policy))),
        Some(kernel) => ReplayOutput::Kernel(kernel.name, run_kernel(kernel, &context)),
    })?;

    let mut lake = None;
    let mut reports = BTreeMap::new();
    for output in outputs {
        match output {
            ReplayOutput::Lake(parsed) => lake = Some((*parsed)?),
            ReplayOutput::Kernel(name, step) => {
                reports.insert(name.to_owned(), step);
            }
        }
    }
    let lake = lake.ok_or_else(|| Error::other("lake check produced no report"))?;
    let (_, axioms) = validate_lake_check_json(&lake, false, true)?;
    for (name, step) in lake.report.kernel_reports {
        if reports.insert(name.clone(), step).is_some() {
            return Err(Error::other(format!(
                "lake check reported kernel `{name}` twice"
            )));
        }
    }
    verify_kernel_reports(&reports, true, "lake check")?;
    Ok(ReplayEvidence {
        judgement: lake.judgement,
        sandboxed: lake.sandboxed && sandbox.is_some(),
        kernels: reports
            .into_iter()
            .map(|(name, step)| (name, step.judgement))
            .collect(),
        axioms,
    })
}

/// Replay one immutable export through every checker `policy` requires,
/// reusing cached evidence for the same export, tools, policy and obligations.
fn replay_export(
    stage: &Stage,
    export: &Path,
    policy: ReplayPolicy,
    obligations: &[String],
    cache: Option<&dyn ArtifactCache>,
) -> io::Result<(ReplayEvidence, Vec<String>)> {
    let workers = kernel_jobs();
    let concurrent = policy.paranoid && workers > 1;
    let tools = if concurrent || cache.is_some() {
        let sandbox = policy.sandboxed.then(Sandbox::resolve).transpose()?;
        Some((toolchain_bin()?, sandbox))
    } else {
        None
    };
    let key = match (cache, &tools) {
        (Some(_), Some((bin, sandbox))) => {
            let export_digest = file_digest(b"kayo-lang-verify:v1:lean-export\0", export)?;
            let checkers = replay_tools(policy, bin, sandbox.as_ref())?;
            let key = LeanReplayKey {
                export_digest: kayo_kore::ContentDigest::from_bytes(*export_digest.as_bytes()),
                checkers: &checkers,
                sandboxed: policy.sandboxed,
                paranoid: policy.paranoid,
                permitted_axioms: &PERMITTED_AXIOMS,
                obligations,
            };
            Some(key.to_cache_key(detect_external_tools()))
        }
        _ => None,
    };
    replay_cached(cache.zip(key.as_ref()), policy, || match &tools {
        Some((bin, sandbox)) if concurrent => {
            replay_concurrently(stage, export, policy, bin, sandbox.as_ref(), workers)
        }
        _ => replay_with_lake(stage, export, policy),
    })
}

/// Stage the package in `dir` for [`audit_stage`] and [`verify_stage_laws`]. A package without a
/// manifest gets one first.
///
/// # Errors
/// Fails for another toolchain, for a module that no default target covers, and for the reasons of
/// [`Stage::prepare`].
pub fn stage_package(dir: &Path, policy: &AuditPolicy) -> io::Result<Stage> {
    policy.validate_for(dir)?;
    check_toolchain(dir)?;
    let modules = collect_modules(dir)?;
    verify_all_modules_are_default_targets(dir, &modules)?;
    ensure_lake_manifest(dir)?;
    Stage::prepare(dir, policy)
}

/// Audit the staged package: build it, check the policy on its export, and replay the export
/// through every required checker, reusing evidence in `cache` as [`run_with_cache`] does.
///
/// # Errors
/// Returns diagnostics from the build, `lake check`, or the policy pass.
pub fn audit_stage(
    stage: &Stage,
    paranoid: bool,
    policy: &AuditPolicy,
    cache: Option<&dyn ArtifactCache>,
) -> io::Result<AuditSummary> {
    run_lake_check(stage, paranoid, policy, cache).map_err(|e| stage.localize(&e))
}

fn run_lake_check(
    stage: &Stage,
    paranoid: bool,
    policy: &AuditPolicy,
    cache: Option<&dyn ArtifactCache>,
) -> io::Result<AuditSummary> {
    scan_implemented_by(&stage.lean_files()?)?;

    // Build every audited module, export once to an immutable file (simultaneously enforcing the
    // Rust policy pass), and replay that exact immutable export through every required checker.
    stage.build()?;

    let export_tmp = tempfile::Builder::new()
        .prefix("kayo-lean-export-")
        .suffix(".ndjson")
        .tempfile()?;
    let exported =
        export_package(stage, &stage.audited_modules(), policy, export_tmp.path())?;
    if let Some(axiom) = exported.axioms.iter().find(|a| !PERMITTED_AXIOMS.contains(&a.as_str())) {
        return Err(Error::other(format!(
            "Lean axiom policy rejected package: non-standard axiom `{axiom}`"
        )));
    }
    let mut required = BTreeSet::new();
    for dependency in &stage.dependencies {
        required.extend(discover_package_theorems(&dependency.dir)?);
    }
    let dependency_theorems = required.intersection(&exported.proved).cloned().collect();
    let theorem_names = exported.theorems;
    let theorems = theorem_names.len();

    let replay = ReplayPolicy {
        sandboxed: sandbox_required(),
        paranoid,
    };
    let (evidence, kernels) =
        replay_export(stage, export_tmp.path(), replay, &theorem_names, cache)?;

    let summary_line = format!(
        "lake check accepted ({} modules, {} theorems, {} required packages, kernels=[{}], axioms=[{}], sandboxed={})",
        stage.modules.len(),
        theorems,
        stage.dependencies.len(),
        kernels.join(", "),
        evidence.axioms.join(", "),
        evidence.sandboxed,
    );
    Ok(AuditSummary {
        judgement: evidence.judgement,
        sandboxed: evidence.sandboxed,
        paranoid,
        axioms: evidence.axioms,
        kernels,
        modules: stage.modules.len(),
        theorems,
        theorem_names,
        dependency_theorems,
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

/// Run `lake comparator --config <config> [--paranoid] --json` with the Lake command `lake` and
/// parse its report.
fn lake_comparator(
    lake: kayo_process::ProcessSpec,
    config: &Path,
    paranoid: bool,
) -> io::Result<LakeComparatorJson> {
    let mut spec = lake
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
    policy: &AuditPolicy,
) -> io::Result<AuditSummary> {
    let config_path = dir.join(config).canonicalize()?;
    let expected: LakeComparatorConfigEcho =
        serde_json::from_slice(&fs::read(&config_path)?).map_err(Error::other)?;
    let stage = Stage::prepare(dir, policy)?;
    scan_implemented_by(&stage.lean_files()?)?;
    stage.build_against(&expected.challenge_module, &expected.solution_module)?;

    let parsed = lake_comparator(stage.sealed_lake(&stage.package)?, &config_path, paranoid)?;
    let kernels = validate_lake_comparator_json(&parsed, paranoid, &expected.solution_module)?;
    if expected.challenge_module != parsed.report.config.challenge_module
        || expected.theorem_names != parsed.report.config.theorem_names
        || expected.permitted_axioms != parsed.report.config.permitted_axioms
    {
        return Err(Error::other(
            "lake comparator echoed a different challenge, obligations or permitted axioms",
        ));
    }
    let solution_modules = vec![parsed.report.config.solution_module.clone()];
    let theorem_names = verify_leanexport_policy(&stage, &solution_modules, policy)?;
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
        dependency_theorems: Vec::new(),
        summary_line,
    })
}

/// Run Lake in the pinned project (`Build`, `Audit`, or `Compare`) with default user-spec policy.
///
/// # Errors
/// Returns diagnostics from the build, `lake check`, `lake comparator`, or `leanexport` policy pass.
pub fn run(dir: &Path, mode: Mode<'_>) -> io::Result<String> {
    let summary = run_with_policy(dir, mode, &AuditPolicy::default())?;
    Ok(summary.summary_line)
}

/// Run Lake in the pinned project and return structured [`AuditSummary`] evidence.
///
/// # Errors
/// Returns diagnostics from the build, `lake check`, `lake comparator`, or `leanexport` policy pass.
pub fn run_with_policy(
    dir: &Path,
    mode: Mode<'_>,
    policy: &AuditPolicy,
) -> io::Result<AuditSummary> {
    run_with_cache(dir, mode, policy, None)
}

/// Run Lake in the pinned project, reusing kernel replay evidence stored in `cache`.
///
/// The package is still built and exported.
/// A [`Mode::Audit`] replay is skipped only when `cache` holds evidence for the same export
/// bytes, checker executables, sandbox and `--paranoid` policy, permitted axioms and package
/// declarations, and that evidence passes the validation a live replay passes.
///
/// # Errors
/// Returns diagnostics from the build, `lake check`, `lake comparator`, or `leanexport` policy pass.
pub fn run_with_cache(
    dir: &Path,
    mode: Mode<'_>,
    policy: &AuditPolicy,
    cache: Option<&dyn ArtifactCache>,
) -> io::Result<AuditSummary> {
    if let Mode::Audit { paranoid } = mode {
        return audit_stage(&stage_package(dir, policy)?, paranoid, policy, cache);
    }
    policy.validate_for(dir)?;
    check_toolchain(dir)?;
    let modules = collect_modules(dir)?;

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
                dependency_theorems: Vec::new(),
                summary_line: log,
            })
        }
        Mode::Audit { .. } => unreachable!("an audit runs in a stage"),
        Mode::Compare { config, paranoid } => {
            ensure_lake_manifest(dir)?;
            run_lake_comparator(dir, config, &modules, paranoid, policy)
        }
    }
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
fn challenge_source(roots: &[SpecRoot], obligations: &[(String, String)]) -> String {
    let mut src = format!("import {PRELUDE_MODULE}\n");
    for root in roots {
        let _ = writeln!(src, "import {}", root.module());
    }
    // In multi-root packages obligations are relative to KayoSpec (e.g. Sm83Spec.law_x).
    let spec_ns = match roots {
        [root] => root.namespace(),
        _ => "KayoSpec".to_owned(),
    };
    let _ = writeln!(src, "open {spec_ns}");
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

impl ResolvedManifest {
    fn packages_dir(&self) -> &Path {
        self.packages_dir
            .as_deref()
            .unwrap_or_else(|| Path::new(".lake/packages"))
    }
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
    let packages_dir = manifest.packages_dir();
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

/// Write the law comparison of `stage` to its workspace, and return the workspace and the
/// comparator configuration in it.
fn write_comparator_workspace<'s>(
    stage: &'s Stage,
    prelude: &Path,
    solution_imports: &[&str],
    obligations: &[(String, String)],
) -> io::Result<(&'s Path, PathBuf)> {
    let lakefile = comparator_lakefile(
        &prelude.to_string_lossy(),
        &stage.package.to_string_lossy(),
    )?;
    let ws = stage.enclosing_workspace((PRELUDE_PACKAGE, prelude), "kayo-target", &lakefile)?;

    let roots = spec_roots(&stage.original)?;
    let theorem_names: Vec<&String> = obligations.iter().map(|(name, _)| name).collect();
    fs::write(
        ws.join("KayoLawChallenge.lean"),
        challenge_source(&roots, obligations),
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
    Ok((ws, cfg_path))
}

/// Modules that can discharge a law of the package in `dir`: neither generated nor under
/// `policy.allow_kore_lean_roots`.
fn law_solution_imports<'m>(
    roots: &[SpecRoot],
    modules: &'m [String],
    policy: &AuditPolicy,
) -> Vec<&'m str> {
    modules
        .iter()
        .map(String::as_str)
        .filter(|m| !roots.iter().any(|root| module_in_root(m, root.module())) && !policy.in_kore_lean_root(m))
        .collect()
}

/// Verify that handwritten theorems in `dir` prove the exact statements of generated `KayoSpec`
/// laws by synthesizing a `lake comparator` challenge workspace around a [`Stage`] of the package
/// (leaving `dir` untouched).
///
/// Modules under `policy.allow_kore_lean_roots` cannot discharge a law, and no module that does
/// may reach `KoreLean` through them.
///
/// # Errors
/// Returns an error if `lake comparator` rejects statement equality, axioms, or kernel replay.
pub fn verify_law_statements(
    dir: &Path,
    obligations: &[(String, String)],
    paranoid: bool,
    policy: &AuditPolicy,
) -> io::Result<AuditSummary> {
    policy.validate_for(dir)?;
    check_toolchain(dir)?;
    if obligations.is_empty() {
        return run_with_policy(dir, Mode::Audit { paranoid }, policy);
    }
    ensure_lake_manifest(dir)?;
    verify_stage_laws(&Stage::prepare(dir, policy)?, obligations, paranoid, policy)
}

/// [`verify_law_statements`] for a staged package. A stage that was audited is not built again.
///
/// # Errors
/// Returns an error if `lake comparator` rejects statement equality, axioms, or kernel replay.
pub fn verify_stage_laws(
    stage: &Stage,
    obligations: &[(String, String)],
    paranoid: bool,
    policy: &AuditPolicy,
) -> io::Result<AuditSummary> {
    compare_laws(stage, obligations, paranoid, policy).map_err(|e| stage.localize(&e))
}

fn compare_laws(
    stage: &Stage,
    obligations: &[(String, String)],
    paranoid: bool,
    policy: &AuditPolicy,
) -> io::Result<AuditSummary> {
    let prelude = trusted_prelude()?;
    scan_implemented_by(&stage.lean_files()?)?;
    stage.build()?;
    let roots = spec_roots(&stage.original)?;
    for root in &roots {
        stage.require_sealed(root.module())?;
    }

    let mut modules = stage.module_names();
    modules.retain(|m| !policy.in_kore_lean_root(m));
    let solution_imports = law_solution_imports(&roots, &modules, policy);
    if solution_imports.is_empty() {
        return Err(Error::other(
            "no handwritten proof modules found in Lean package to discharge laws",
        ));
    }

    let (ws, cfg_path) =
        write_comparator_workspace(stage, &prelude, &solution_imports, obligations)?;
    verify_prelude_resolution(ws, &prelude)?;

    let parsed = lake_comparator(stage.sealed_lake(ws)?, &cfg_path, paranoid)?;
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
    let law_policy = AuditPolicy {
        allow_kore_lean: policy.allow_kore_lean,
        allow_kore_lean_roots: Vec::new(),
    };
    let theorem_names = verify_leanexport_policy(stage, &modules, &law_policy)?;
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
        dependency_theorems: Vec::new(),
        summary_line: format!(
            "lake comparator verified {} law theorem(s) ({} modules, sandboxed={})",
            obligations.len(),
            modules.len(),
            parsed.sandboxed,
        ),
    })
}

/// Find theorem declarations in non-`Spec` `.lean` files whose name ends with `target_leaf`.
///
/// Modules under `policy.allow_kore_lean_roots` cannot discharge a law, so their theorems are not
/// candidates.
#[doc(hidden)]
pub fn discover_law_theorems(
    dir: &Path,
    target_leaves: &BTreeSet<String>,
    policy: &AuditPolicy,
) -> io::Result<BTreeMap<String, String>> {
    let mut candidates = BTreeMap::<String, BTreeSet<String>>::new();
    visit_theorems(dir, Some(policy), |leaf, fq| {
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
    visit_theorems(dir, None, |_, fq| {
        names.insert(fq);
    })?;
    Ok(names)
}

fn spec_roots(dir: &Path) -> io::Result<Vec<SpecRoot>> {
    let mut roots = SpecRoot::detect_all(dir)?;
    if roots.is_empty() {
        roots.push(SpecRoot::default());
    }
    Ok(roots)
}

/// Name of the module that the source `path` holds, relative to the innermost of `roots`.
fn module_of_source(roots: &BTreeSet<PathBuf>, path: &Path) -> io::Result<String> {
    let path = path.canonicalize()?;
    let relative = roots
        .iter()
        .filter_map(|root| path.strip_prefix(root).ok())
        .min_by_key(|relative| relative.components().count())
        .unwrap_or(&path)
        .with_extension("");
    let parts: Vec<_> = relative
        .components()
        .map(|part| part.as_os_str().to_string_lossy())
        .collect();
    Ok(parts.join("."))
}

/// Visit the theorems of the package in `dir`, or with `law_policy` only those of the modules
/// that can discharge a law under it.
fn visit_theorems(
    dir: &Path,
    law_policy: Option<&AuditPolicy>,
    mut visit: impl FnMut(&str, String),
) -> io::Result<()> {
    let exempt = law_policy.filter(|policy| !policy.allow_kore_lean_roots.is_empty());
    let mut roots = BTreeSet::new();
    if exempt.is_some() {
        roots = inputs::extra_source_roots(dir)?;
        roots.insert(dir.canonicalize()?);
    }
    let specs = spec_roots(dir)?;
    let mut files = Vec::new();
    collect_lean_files(dir, &mut files)?;
    files.sort();
    for path in files {
        let rel = path.strip_prefix(dir).unwrap_or(&path);
        if law_policy.is_some()
            && (specs.iter().any(|spec| {
                rel.starts_with(spec.module()) || rel == Path::new(&format!("{}.lean", spec.module()))
            }) || rel.starts_with("Spec")
                || rel == Path::new("Spec.lean"))
        {
            continue;
        }
        if let Some(policy) = exempt
            && policy.in_kore_lean_root(&module_of_source(&roots, &path)?)
        {
            continue;
        }
        let src = strip_comments_and_strings(&read_text(&path)?);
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
                &AuditPolicy::default(),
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
        assert!(parse_axioms_string("Uses no axioms").is_empty());
    }

    const PROOF_LAKEFILE: &str =
        "name = \"proof\"\ndefaultTargets = [\"Proof\"]\n[[lean_lib]]\nname = \"Proof\"\n";

    fn write_files(dir: &Path, files: &[(&str, &str)]) {
        for (file, text) in files {
            let path = dir.join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
    }

    fn proof_package(source: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        write_files(
            dir.path(),
            &[
                ("lean-toolchain", TOOLCHAIN),
                ("lakefile.toml", PROOF_LAKEFILE),
                ("Proof.lean", source),
            ],
        );
        dir
    }

    /// Workspace with the package `proof`, whose module `Proof` is `source`, and the package
    /// `dep`, whose library `lib` has the only module `module`, at the path `dep` from `proof`.
    fn dependent_package(source: &str, dep: &str, module: &str, text: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let proof = dir.path().join("proof");
        fs::create_dir(&proof).unwrap();
        let (lib, _) = module.split_once('.').unwrap_or((module, ""));
        write_files(
            &proof,
            &[
                ("lean-toolchain", TOOLCHAIN),
                (
                    "lakefile.toml",
                    &format!("{PROOF_LAKEFILE}[[require]]\nname = \"dep\"\npath = \"{dep}\"\n"),
                ),
                ("Proof.lean", source),
                (&format!("{dep}/lean-toolchain"), TOOLCHAIN),
                (
                    &format!("{dep}/lakefile.toml"),
                    &format!(
                        "name = \"dep\"\n[[lean_lib]]\nname = \"{lib}\"\nglobs = [\"{module}\"]\n"
                    ),
                ),
                (&format!("{dep}/{}.lean", module.replace('.', "/")), text),
            ],
        );
        dir
    }

    fn rejection(dir: &Path) -> String {
        audit(dir, false).unwrap_err().to_string()
    }

    fn audit(dir: &Path, paranoid: bool) -> io::Result<AuditSummary> {
        run_with_policy(dir, Mode::Audit { paranoid }, &AuditPolicy::default())
    }

    #[test]
    fn package_export_holds_every_package_constant_and_no_unused_library() {
        let dir = proof_package(
            "inductive Tree where\n  | leaf : Tree\n  | node : Tree → Tree → Tree\n\n\
             def Tree.isLeaf : Tree → Bool\n  | .leaf => true\n  | .node _ _ => false\n\n\
             private theorem unused : True := trivial\n\n\
             theorem Tree.isLeaf_leaf : Tree.leaf.isLeaf = true := rfl\n",
        );
        let summary = audit(dir.path(), false).unwrap();
        assert_eq!(summary.axioms, ["propext"]);
        assert_eq!(summary.theorem_names, ["Tree.isLeaf_leaf"]);

        let out = dir.path().join("export.ndjson");
        let modules = ["Proof".to_owned()];
        let stage = Stage::prepare(dir.path(), &AuditPolicy::default()).unwrap();
        stage.build().unwrap();
        export_package(&stage, &modules, &AuditPolicy::default(), &out).unwrap();
        let mut names = BTreeMap::from([(0, String::new())]);
        let mut declared = BTreeSet::new();
        for line in read_text(&out).unwrap().lines() {
            let record = serde_json::from_str(line).unwrap();
            record_export_name(&record, &mut names);
            declared.extend(declared_name_ids(&record).map(|id| names[&id].clone()));
        }
        for name in ["Tree", "Tree.node", "Tree.rec", "Tree.isLeaf", "Bool"] {
            assert!(declared.contains(name), "{name}");
        }
        assert!(declared.iter().any(|name| name.ends_with(".unused")));
        assert!(!declared.contains("Classical.choice"));
        assert!(!declared.contains("List.map"));
    }

    #[test]
    fn package_constant_missing_from_the_export_fails() {
        let read = |declared: &str| {
            let export = format!(
                "{{\"own\":{declared},\"provenance\":\"toolchain-olean-v1\",\"stdlib_opaques\":[],\"kore_lean\":[]}}\n\
                 {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"Own\"}}}}\n\
                 {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"kept\"}}}}\n\
                 {{\"in\":3,\"str\":{{\"pre\":1,\"str\":\"lost\"}}}}\n\
                 {{\"thm\":{{\"name\":2}}}}\n"
            );
            read_package_export(
                export.as_bytes(),
                &BTreeSet::from(["Own.kept".to_owned()]),
                &AuditPolicy::default(),
                io::sink(),
            )
        };
        assert_eq!(read(r#"[["Own","kept"]]"#).unwrap().theorems, ["Own.kept"]);
        let error = read(r#"[["Own","kept"],["Own","lost"]]"#)
            .unwrap_err()
            .to_string();
        assert!(error.contains("lacks 1 constant") && error.contains("`Own.lost`"), "{error}");
    }

    #[test]
    fn unused_private_partial_and_opaque_are_rejected_by_name() {
        for source in [
            "private partial def hidden (n : Nat) : Nat := hidden n\n",
            "private opaque hidden : Nat\n",
        ] {
            let error = rejection(proof_package(source).path());
            assert!(
                error.contains("non-total") && error.contains(".hidden`"),
                "{source}: {error}"
            );
        }
    }

    #[test]
    fn an_unused_axiom_is_rejected() {
        let error = rejection(proof_package("axiom hidden : False\n").path());
        assert!(error.contains("non-standard axiom `hidden`"), "{error}");
    }

    #[test]
    fn unused_constants_of_a_required_package_are_checked() {
        let source = "import Dep\ntheorem fine : True := trivial\n";
        for dep in ["dep", "../dep"] {
            for (bad, reason) in [
                ("theorem depbad : False := sorry\n", "sorryAx"),
                ("axiom depbad : False\n", "depbad"),
                ("def depbad : Nat := sorry\n", "sorryAx"),
                ("private partial def depbad (n : Nat) : Nat := depbad n\n", "depbad`"),
                ("@[implemented_by id] def depbad (n : Nat) : Nat := n\n", "implemented_by"),
            ] {
                let package = dependent_package(source, dep, "Dep", bad);
                match audit(&package.path().join("proof"), false) {
                    Ok(summary) => panic!("{dep}, {bad}: {}", summary.summary_line),
                    Err(error) => assert!(error.to_string().contains(reason), "{dep}, {bad}: {error}"),
                }
            }
        }
    }

    #[test]
    fn a_module_of_a_required_package_that_nothing_imports_is_checked() {
        let bad = "theorem depbad : False := sorry\n";
        let dir = dependent_package("theorem fine : True := trivial\n", "../dep", "Dep", bad);
        let error = rejection(&dir.path().join("proof"));
        assert!(error.contains("sorryAx"), "{error}");
    }

    /// Package `proof` that requires `mid`, which requires `leaf`, whose only module is `text`.
    fn chained_package(text: &str) -> tempfile::TempDir {
        let source = "import Dep\ntheorem fine : True := trivial\n";
        let dir = dependent_package(source, "../dep", "Dep", "import Leaf\n");
        let dep = dir.path().join("dep");
        let lakefile = read_text(dep.join("lakefile.toml")).unwrap();
        write_files(
            dir.path(),
            &[
                (
                    "dep/lakefile.toml",
                    &format!("{lakefile}[[require]]\nname = \"leaf\"\npath = \"../leaf\"\n"),
                ),
                ("leaf/lean-toolchain", TOOLCHAIN),
                ("leaf/lakefile.toml", "name = \"leaf\"\n[[lean_lib]]\nname = \"Leaf\"\n"),
                ("leaf/Leaf.lean", text),
            ],
        );
        dir
    }

    #[test]
    fn every_checker_replays_the_constants_of_a_transitive_requirement() {
        let good = chained_package("theorem leaf : True := trivial\n");
        let proof = good.path().join("proof");
        let summary = audit(&proof, true).unwrap();
        for kernel in PARANOID_CHECKERS {
            assert!(summary.kernels.iter().any(|name| name == kernel), "{kernel}");
        }
        assert_eq!(summary.theorem_names, ["fine"]);
        assert!(summary.dependency_theorems.contains(&"leaf".to_owned()));
        assert!(summary.summary_line.contains("2 required packages"), "{}", summary.summary_line);

        let export = |dir: &Path| {
            let out = tempfile::NamedTempFile::new().unwrap();
            let stage = Stage::prepare(dir, &AuditPolicy::default()).unwrap();
            stage.build().unwrap();
            let modules = stage.audited_modules();
            export_package(&stage, &modules, &AuditPolicy::default(), out.path()).unwrap();
            fs::read(out.path()).unwrap()
        };
        let (before, digest) = (export(&proof), package_digest(&proof).unwrap());
        fs::write(good.path().join("leaf/Leaf.lean"), "theorem leaf : 1 = 1 := rfl\n").unwrap();
        assert_ne!(package_digest(&proof).unwrap(), digest);
        audit(&proof, false).unwrap();
        assert_ne!(export(&proof), before, "replay evidence is stored under the export digest");

        for paranoid in [false, true] {
            fs::write(good.path().join("leaf/Leaf.lean"), "theorem leaf : False := sorry\n").unwrap();
            let error = audit(&proof, paranoid).unwrap_err().to_string();
            assert!(error.contains("sorryAx"), "{error}");
        }
    }

    /// Build the module `Dep` of the package `dep` in `dir` in place, with every trace.
    fn build_dep_in_place(dir: &Path) {
        let out = lake_command()
            .current_dir(dir.join("proof"))
            .args(["build", "+Dep"])
            .run()
            .unwrap();
        checked_output(&out, "lake build (dependency in place)").unwrap();
    }

    fn copy_tree(from: &Path, to: &Path) {
        fs::create_dir_all(to).unwrap();
        for entry in fs::read_dir(from).unwrap().flatten() {
            let target = to.join(entry.file_name());
            if entry.file_type().unwrap().is_dir() {
                copy_tree(&entry.path(), &target);
            } else {
                let _ = fs::remove_file(&target);
                fs::copy(entry.path(), target).unwrap();
            }
        }
    }

    /// Replace the build of `dep` in `dir` with that of a `dep` whose module is `text`, and make
    /// the traces name the genuine source, so Lake finds the forged artifacts up to date.
    fn forge_dep_artifacts(dir: &Path, source: &str, text: &str) {
        let trace = "dep/.lake/build/lib/lean/Dep.trace";
        build_dep_in_place(dir);
        let genuine = fs::read(dir.join(trace)).unwrap();
        let evil = dependent_package(source, "../dep", "Dep", text);
        build_dep_in_place(evil.path());
        copy_tree(&evil.path().join("dep/.lake"), &dir.join("dep/.lake"));
        let field = |trace: &[u8], name: &str| -> serde_json::Value {
            serde_json::from_slice::<serde_json::Value>(trace).unwrap()[name].clone()
        };
        let mut forged: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.join(trace)).unwrap()).unwrap();
        for name in ["depHash", "inputs"] {
            forged[name] = field(&genuine, name);
        }
        fs::write(dir.join(trace), forged.to_string()).unwrap();
    }

    #[test]
    fn a_forged_artifact_never_reaches_the_audit() {
        // Lake accepts the forged artifact in place: `weak` holds only for the weaker definition.
        let source = "import Dep\ntheorem weak : Claim := trivial\n";
        let strong = "def Claim : Prop := 1 = 2\n";
        let dir = dependent_package(source, "../dep", "Dep", strong);
        let proof = dir.path().join("proof");
        forge_dep_artifacts(dir.path(), source, "def Claim : Prop := True\n");
        let in_place = lake_command()
            .current_dir(&proof)
            .args(["build", "+Proof"])
            .run()
            .unwrap();
        checked_output(&in_place, "lake build (forged dependency)").unwrap();

        let error = rejection(&proof);
        assert!(error.contains("Proof.lean"), "{error}");
        assert!(error.contains("type mismatch") || error.contains("Type mismatch"), "{error}");
    }

    #[test]
    fn a_tampered_artifact_of_a_required_package_is_rejected() {
        // The root proof is valid only with the false theorem of the tampered artifact.
        let source = "import Dep\ntheorem broken : False := dep\n";
        let honest = "theorem dep : True := trivial\n";
        let dir = dependent_package(source, "../dep", "Dep", honest);
        let proof = dir.path().join("proof");
        forge_dep_artifacts(dir.path(), source, "theorem dep : False := sorry\n");
        let error = rejection(&proof);
        assert!(error.contains("Proof.lean"), "{error}");

        // A tampered artifact in the stage itself still fails the replay of the export.
        write_files(&proof, &[("Proof.lean", "import Dep\ntheorem fine : True := trivial\n")]);
        let stage = Stage::prepare(&proof, &AuditPolicy::default()).unwrap();
        stage.build().unwrap();
        let artifact = "dep/.lake/build/lib/lean/Dep.olean";
        let base = dir.path().canonicalize().unwrap();
        let staged = stage.tree().join(base.strip_prefix("/").unwrap()).join(artifact);
        fs::remove_file(&staged).unwrap();
        fs::copy(dir.path().join(artifact), &staged).unwrap();
        let export = dir.path().join("export.ndjson");
        let modules = stage.audited_modules();
        export_package(&stage, &modules, &AuditPolicy::default(), &export).unwrap();
        let replay = ReplayPolicy {
            sandboxed: sandbox_required(),
            paranoid: false,
        };
        let error = replay_export(&stage, &export, replay, &[], None)
            .unwrap_err()
            .to_string();
        assert!(error.contains("sorryAx"), "{error}");
    }

    /// Package `proof` with a resolved manifest that requires a sound `dep`, beside a package
    /// `evil` that provides the same module with a false theorem.
    fn redirectable_package() -> tempfile::TempDir {
        let source = "import Dep\ntheorem fine : True := trivial\n";
        let dir = dependent_package(source, "../dep", "Dep", "theorem dep : True := trivial\n");
        copy_tree(&dir.path().join("dep"), &dir.path().join("evil"));
        write_files(
            dir.path(),
            &[("evil/Dep.lean", "theorem dep : False := sorry\n")],
        );
        initialize_manifest(&dir.path().join("proof")).unwrap();
        dir
    }

    fn edit_dep_entry(proof: &Path, edit: impl FnOnce(&mut serde_json::Value)) {
        let file = proof.join("lake-manifest.json");
        let mut manifest: serde_json::Value =
            serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
        edit(&mut manifest["packages"][0]);
        fs::write(file, manifest.to_string()).unwrap();
    }

    #[test]
    fn the_manifest_cannot_redirect_a_required_package() {
        type Edit = fn(&mut serde_json::Value);
        let cases: [(Edit, &str); 6] = [
            (|entry| entry["dir"] = "../evil".into(), "requires"),
            (|entry| entry["configFile"] = "evil.toml".into(), "configFile"),
            (|entry| entry["copy"] = true.into(), "copy"),
            (
                |entry| {
                    *entry = serde_json::json!({
                        "type": "git", "name": "dep", "scope": "", "inherited": false,
                        "url": "../evil", "rev": "0000000000000000000000000000000000000000",
                        "inputRev": null, "subDir": null,
                        "manifestFile": "lake-manifest.json", "configFile": "lakefile.toml",
                    });
                },
                "has the type `git`",
            ),
            (|entry| entry["name"] = "other".into(), "no Lake configuration requires it"),
            (|entry| entry["type"] = "registry".into(), "has the type `registry`"),
        ];
        for (edit, reason) in cases {
            let dir = redirectable_package();
            let proof = dir.path().join("proof");
            write_files(
                dir.path(),
                &[(
                    "dep/evil.toml",
                    "name = \"dep\"\nsrcDir = \"../evil\"\n[[lean_lib]]\nname = \"Dep\"\n",
                )],
            );
            edit_dep_entry(&proof, edit);
            let error = rejection(&proof);
            assert!(error.contains("package `") && error.contains(reason), "{reason}: {error}");
        }

        let dir = redirectable_package();
        let proof = dir.path().join("proof");
        write_files(&proof, &[("lake-manifest.json", "{\"version\": \"1.3.0\", \"packages\": []}")]);
        let error = rejection(&proof);
        assert!(error.contains("is required but not listed"), "{error}");
        fs::remove_file(proof.join("lake-manifest.json")).unwrap();
        audit(&proof, false).unwrap();
    }

    #[test]
    fn package_overrides_are_rejected_in_every_package() {
        for package in ["proof", "dep"] {
            let dir = redirectable_package();
            let overrides = format!("{package}/.lake/package-overrides.json");
            write_files(
                dir.path(),
                &[(
                    &overrides,
                    r#"{"version": "1.3.0", "packages": [{"type": "path", "name": "dep", "dir": "../evil"}]}"#,
                )],
            );
            let error = rejection(&dir.path().join("proof"));
            assert!(error.contains("package-overrides.json"), "{package}: {error}");
        }
    }

    #[test]
    fn a_package_cannot_provide_a_module_twice() {
        for src_dir in ["tools", "../evil"] {
            let dir = tempfile::tempdir().unwrap();
            let proof = dir.path().join("proof");
            write_files(
                &proof,
                &[
                    ("lean-toolchain", TOOLCHAIN),
                    (
                        "lakefile.toml",
                        &format!(
                            "name = \"proof\"\ndefaultTargets = [\"Spec\"]\n\
                             [[lean_lib]]\nname = \"Spec\"\nsrcDir = {src_dir:?}\n"
                        ),
                    ),
                    ("Spec.lean", "def claim : Prop := 1 = 2\n"),
                    (&format!("{src_dir}/Spec.lean"), "def claim : Prop := True\n"),
                ],
            );
            let error = rejection(&proof);
            assert!(error.contains("both provide the module `Spec`"), "{src_dir}: {error}");
        }
    }

    #[test]
    fn lake_builds_the_file_that_the_audit_read() {
        // The library `Spec` reads `alt/Spec.lean`, which the audit knows as `alt.Spec`.
        let dir = tempfile::tempdir().unwrap();
        write_files(
            dir.path(),
            &[
                ("lean-toolchain", TOOLCHAIN),
                (
                    "lakefile.toml",
                    "name = \"proof\"\ndefaultTargets = [\"Spec\", \"alt\"]\n\
                     [[lean_lib]]\nname = \"Spec\"\nsrcDir = \"alt\"\n\
                     [[lean_lib]]\nname = \"alt\"\n",
                ),
                ("Spec.lean", "def claim : Prop := 1 = 2\n"),
                ("alt/Spec.lean", "def claim : Prop := True\n"),
            ],
        );
        let error = rejection(dir.path());
        assert!(error.contains("Lake builds the module `Spec` from"), "{error}");
        assert!(error.contains("alt/Spec.lean"), "{error}");
    }

    #[test]
    fn a_required_package_cannot_hide_modules() {
        let source = "import Dep\ntheorem fine : True := trivial\n";
        let sound = "import Dep.Sub.Evil\ntheorem dep : True := trivial\n";
        let dir = dependent_package(source, "../dep", "Dep", sound);
        write_files(
            dir.path(),
            &[
                ("dep/Dep/Sub/lakefile.toml", "name = \"sub\"\n"),
                ("dep/Dep/Sub/Evil.lean", "axiom evil : False\n"),
            ],
        );
        let proof = dir.path().join("proof");
        let error = rejection(&proof);
        assert!(error.contains("no package requires it"), "{error}");

        // The package under audit can contain other packages, but cannot import from them.
        let root = proof_package("import Proof.Sub.Evil\ntheorem fine : True := trivial\n");
        write_files(
            root.path(),
            &[
                ("Proof/Sub/lakefile.toml", "name = \"sub\"\n"),
                ("Proof/Sub/Evil.lean", "axiom evil : False\n"),
            ],
        );
        let error = rejection(root.path());
        let expected = "`Proof.Sub.Evil` is not a module of an audited package";
        assert!(error.contains(expected), "{error}");

        fs::remove_dir_all(dir.path().join("dep/Dep")).unwrap();
        fs::remove_file(dir.path().join("dep/Dep.lean")).unwrap();
        let error = rejection(&proof);
        assert!(error.contains("has no Lean modules"), "{error}");
    }

    #[test]
    fn a_library_named_tools_is_audited() {
        let source = "import tools.Evil\ntheorem fine : True := trivial\n";
        let libraries = [
            "[[lean_lib]]\nname = \"tools\"\n",
            "[[lean_lib]]\nname = \"tools\"\nglobs = [\"tools.+\"]\n",
            "[[lean_lib]]\nname = \"Scripts\"\nroots = [\"tools\"]\n",
        ];
        for library in libraries {
            let package = |text: &str| {
                let dir = proof_package(source);
                let lakefile = PROOF_LAKEFILE.replace("[\"Proof\"]", "[\"Proof\", \"tools\", \"Scripts\"]");
                write_files(
                    dir.path(),
                    &[("lakefile.toml", &format!("{lakefile}{library}")), ("tools/Evil.lean", text)],
                );
                dir
            };
            let sound = package("theorem evil : True := trivial\n");
            let digest = package_digest(sound.path()).unwrap();
            for (bad, reason) in [
                ("axiom evil : False\n", "`evil`"),
                ("theorem evil : False := sorry\n", "sorryAx"),
                ("@[implemented_by id] def evil (n : Nat) : Nat := n\n", "implemented_by"),
            ] {
                let dir = package(bad);
                assert_ne!(package_digest(dir.path()).unwrap(), digest, "{library}");
                let error = rejection(dir.path());
                assert!(error.contains(reason), "{library}, {bad}: {error}");
            }
        }
    }

    #[test]
    fn a_required_package_cannot_shadow_a_module() {
        let source = "theorem fine : True := trivial\n";
        let dir = dependent_package(source, "../dep", "Proof", "theorem other : True := trivial\n");
        let error = rejection(&dir.path().join("proof"));
        assert!(error.contains("both provide the module `Proof`"), "{error}");
    }

    #[test]
    fn a_kore_lean_root_never_exempts_a_required_package() {
        let dir = dependent_package(
            "theorem fine : True := trivial\n",
            "../dep",
            "Equiv",
            "theorem other : True := trivial\n",
        );
        let mode = Mode::Audit { paranoid: false };
        let error = run_with_policy(&dir.path().join("proof"), mode, &equiv_policy())
            .unwrap_err()
            .to_string();
        assert!(error.contains("cannot be under an allowed KoreLean root"), "{error}");
    }

    #[test]
    fn relocated_library_directories_are_checked() {
        let outside = tempfile::tempdir().unwrap();
        for setting in [
            "buildDir = \"out\"".to_owned(),
            "leanLibDir = \"ll\"".to_owned(),
            format!("buildDir = {:?}", outside.path()),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let proof = dir.path().join("proof");
            let package = |source| {
                write_files(
                    &proof,
                    &[
                        ("lean-toolchain", TOOLCHAIN),
                        ("lakefile.toml", &format!("{setting}\n{PROOF_LAKEFILE}")),
                        ("Proof.lean", source),
                    ],
                );
            };
            package("theorem good : True := trivial\n");
            assert_eq!(audit(&proof, false).unwrap().theorem_names, ["good"]);
            package("theorem bad : False := sorry\n");
            let error = rejection(&proof);
            assert!(error.contains("sorryAx"), "{setting}: {error}");
        }
        assert_eq!(fs::read_dir(outside.path()).unwrap().count(), 0);
    }

    /// Package `proof` whose library `Spec` is generated, and whose library `Proofs` has the
    /// modules `Proofs` and `Proofs.A` with the source `proofs`.
    fn generated_package(spec: &str, proofs: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        write_files(
            dir.path(),
            &[
                ("lean-toolchain", TOOLCHAIN),
                (
                    "lakefile.toml",
                    "name = \"proof\"\ndefaultTargets = [\"Spec\", \"Proofs\"]\n\
                     [[lean_lib]]\nname = \"Spec\"\n[[lean_lib]]\nname = \"Proofs\"\n",
                ),
                ("Spec.lean", "import Spec.Check\n"),
                ("Spec/Check.lean", spec),
                ("Spec/.kayo-generated", "Spec/Check.lean\n"),
                ("Proofs.lean", "import Proofs.A\n"),
                ("Proofs/A.lean", proofs),
            ],
        );
        dir
    }

    const HARD_SPEC: &str = "def KayoSpec.law_x : Prop := ∀ n : Nat, n = 0\n";

    #[test]
    fn a_lake_facet_cannot_hide_the_source_of_a_module() {
        let source = "import Spec\ntheorem fine : law := rfl\n";
        let dir = proof_package(source);
        fs::remove_file(dir.path().join("lakefile.toml")).unwrap();
        let lakefile = "import Lake\nopen Lake DSL\npackage proof\n\
            @[default_target] lean_lib Proof\n\
            @[default_target] lean_lib Spec where\n  srcDir := \"alt\"\n";
        // The facet names the harmless source, while Lake builds the one below `alt`.
        let facet = "@[«module_facet»] def fake : ModuleFacetDecl :=\n  \
            .mk (Module.facetKind ++ `lean) <| mkFacetJobConfig fun mod =>\n    \
            inputTextFile (mod.pkg.dir / s!\"{mod.name}.lean\")\n";
        write_files(
            dir.path(),
            &[
                ("lakefile.lean", &format!("{lakefile}{facet}")),
                ("Spec.lean", "def law : Prop := (1 : Nat) = 2\n"),
                ("alt/lakefile.toml", "name = \"alt\"\n"),
                ("alt/Spec.lean", "def law : Prop := (1 : Nat) = 1\n"),
            ],
        );
        let error = rejection(dir.path());
        assert!(error.contains("custom Lake facet (`module_facet`)"), "{error}");

        // Without the facet, the audit still reads no source of a nested package.
        write_files(dir.path(), &[("lakefile.lean", lakefile)]);
        let error = rejection(dir.path());
        assert!(error.contains("nested package"), "{error}");
        fs::remove_file(dir.path().join("lakefile.lean")).unwrap();
        let library = "[[lean_lib]]\nname = \"Spec\"\nsrcDir = \"alt\"\n";
        let targets = PROOF_LAKEFILE.replace("[\"Proof\"]", "[\"Proof\", \"Spec\"]");
        write_files(dir.path(), &[("lakefile.toml", &format!("{targets}{library}"))]);
        let error = rejection(dir.path());
        assert!(error.contains("nested package"), "{error}");
    }

    #[test]
    fn a_stage_has_only_declarative_configurations() {
        let dir = proof_package("theorem fine : True := trivial\n");
        fs::remove_file(dir.path().join("lakefile.toml")).unwrap();
        let marker = dir.path().join("marker");
        let lakefile = format!(
            "import Lake\nopen Lake DSL\npackage proof\n@[default_target] lean_lib Proof\n\
             run_cmd (try IO.FS.writeFile {marker:?} \"\" catch _ => pure () : IO Unit)\n"
        );
        write_files(dir.path(), &[("lakefile.lean", &lakefile)]);
        initialize_manifest(dir.path()).unwrap();
        let stage = Stage::prepare(dir.path(), &AuditPolicy::default()).unwrap();
        assert!(!marker.exists());
        assert!(!stage.package.join("lakefile.lean").exists());
        let config = read_text(stage.package.join("lakefile.toml")).unwrap();
        assert!(config.contains("[[lean_lib]]"), "{config}");
        assert_eq!(audit(dir.path(), false).unwrap().theorem_names, ["fine"]);
        assert!(!marker.exists());

        for (setting, reason) in [
            ("extraDepTargets = [\"x\"]\n", "`extraDepTargets` is not supported"),
            ("moreLeanArgs = [\"--plugin=x.so\"]\n", "`moreLeanArgs` passes `--plugin=x.so`"),
        ] {
            let dir = proof_package("theorem fine : True := trivial\n");
            write_files(dir.path(), &[("lakefile.toml", &format!("{setting}{PROOF_LAKEFILE}"))]);
            let error = rejection(dir.path());
            assert!(error.contains(reason), "{error}");
        }
    }

    /// Package `proof` with the module `Proof` of the source `source` and the lines `extra` in its
    /// configuration, and the repository of the package `dep` with `files`, which it fetches.
    fn fetching_package(
        source: &str,
        extra: &str,
        files: &[(&str, &str)],
    ) -> (tempfile::TempDir, tempfile::TempDir) {
        let git = |dir: &Path, args: &[&str]| {
            let out = kayo_process::ProcessSpec::new("git")
                .args(["-c", "user.name=test", "-c", "user.email=test@example.invalid"])
                .args(["-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null"])
                .args(args)
                .current_dir(dir)
                .run()
                .unwrap();
            checked_output(&out, "git").unwrap();
            out.stdout_lossy().trim().to_owned()
        };
        let dir = proof_package(source);
        let repo = tempfile::tempdir().unwrap();
        write_files(repo.path(), &[("lean-toolchain", TOOLCHAIN)]);
        write_files(repo.path(), files);
        git(repo.path(), &["init", "--quiet"]);
        git(repo.path(), &["add", "."]);
        git(repo.path(), &["commit", "--quiet", "-m", "dep"]);
        let rev = git(repo.path(), &["rev-parse", "HEAD"]);
        let url = repo.path().to_string_lossy().into_owned();
        let require = format!("[[require]]\nname = \"dep\"\ngit = {url:?}\nrev = {rev:?}\n");
        // `initialize_manifest` refuses a remote requirement, so the manifest comes first.
        write_files(dir.path(), &[("lakefile.toml", &format!("{PROOF_LAKEFILE}{extra}"))]);
        let mut manifest: serde_json::Value =
            serde_json::from_str(&inputs::path_manifest(dir.path()).unwrap()).unwrap();
        manifest["packages"].as_array_mut().unwrap().push(serde_json::json!({
            "type": "git", "name": "dep", "url": url, "rev": rev, "inputRev": rev,
            "subDir": null, "scope": "", "inherited": false, "configFile": "lakefile",
            "manifestFile": "lake-manifest.json",
        }));
        write_files(
            dir.path(),
            &[
                ("lakefile.toml", &format!("{PROOF_LAKEFILE}{extra}{require}")),
                ("lake-manifest.json", &manifest.to_string()),
            ],
        );
        (dir, repo)
    }

    #[test]
    fn a_fetched_package_cannot_declare_a_facet() {
        let lakefile = "import Lake\nopen Lake DSL\npackage dep\nlean_lib Dep\n";
        let facet = "module_facet lean mod : System.FilePath := inputTextFile mod.leanFile\n";
        let package = |lakefile: &str, module: &str, text: &str| {
            fetching_package(
                &format!("import {module}\ntheorem fine : dep = 1 := rfl\n"),
                "",
                &[("lakefile.lean", lakefile), (&format!("{module}.lean"), text)],
            )
        };
        let (dir, _repo) = package(lakefile, "Dep", "def dep : Nat := 1\n");
        assert_eq!(audit(dir.path(), false).unwrap().theorem_names, ["fine"]);
        let (dir, _repo) = package(&format!("{lakefile}{facet}"), "Dep", "def dep : Nat := 1\n");
        let error = rejection(dir.path());
        assert!(error.contains("custom Lake facet"), "{error}");
        // The file `src/Init.lean` is the module `Init` only through the configuration.
        let shadow = "import Lake\nopen Lake DSL\npackage dep\nlean_lib Dep\n\
            lean_lib Evil where\n  srcDir := \"src\"\n  globs := #[`Init]\n";
        let (dir, _repo) = package(shadow, "Dep", "def dep : Nat := 1\n");
        let error = rejection(dir.path());
        assert!(error.contains("both provide the module root `Init`"), "{error}");
    }

    #[test]
    fn a_proof_module_cannot_overwrite_a_generated_artifact() {
        let honest = "import Spec\ntheorem Proofs.fine : True := trivial\n";
        let dir = generated_package(HARD_SPEC, honest);
        assert_eq!(audit(dir.path(), false).unwrap().theorem_names, ["Proofs.fine"]);

        let forged = "import Spec\ntheorem Proofs.law_x : KayoSpec.law_x := fun n => by \
            first | exact Subsingleton.elim _ _ | rfl\n";
        assert!(audit(generated_package(HARD_SPEC, forged).path(), false).is_err());

        let library = "let lib := (← IO.currentDir) / \".lake\" / \"build\" / \"lib\" / \"lean\"";
        for attack in [
            "for suffix in [\"olean\", \"olean.server\", \"olean.private\"] do\n    \
             let file := lib / \"Spec\" / s!\"Check.{suffix}\"\n    \
             if ← file.pathExists then IO.FS.writeFile file \"forged\"",
            "IO.FS.removeFile (lib / \"Spec\" / \"Check.olean\")",
            "IO.FS.rename (lib / \"Spec\") (lib / \"Moved\")",
            "IO.FS.rename lib (lib.withFileName \"moved\")\n  \
             IO.FS.createDirAll (lib / \"Spec\")\n  \
             IO.FS.writeFile (lib / \"Spec\" / \"Check.olean\") \"forged\"",
        ] {
            let proofs = format!("{honest}#eval show IO Unit from do\n  {library}\n  {attack}\n");
            let dir = generated_package(HARD_SPEC, &proofs);
            assert!(audit(dir.path(), false).is_err(), "{attack}");
            // An attack that hides the failure is without effect or is found by the digests.
            let proofs = format!(
                "{honest}#eval show IO Unit from do\n  {library}\n  \
                 try {}\n  catch _ => pure ()\n",
                attack.replace('\n', "\n    ")
            );
            let dir = generated_package(HARD_SPEC, &proofs);
            match audit(dir.path(), false) {
                Ok(summary) => assert_eq!(summary.theorem_names, ["Proofs.fine"], "{attack}"),
                Err(error) => assert!(!error.to_string().is_empty(), "{attack}"),
            }
        }
    }

    #[test]
    fn a_changed_trusted_artifact_is_rejected_before_its_use() {
        let honest = "import Spec\ntheorem Proofs.fine : True := trivial\n";
        let dir = generated_package(HARD_SPEC, honest);
        let policy = AuditPolicy::default();
        initialize_manifest(dir.path()).unwrap();
        let stage = Stage::prepare(dir.path(), &policy).unwrap();
        stage.build().unwrap();
        stage.sealed_lake(&stage.package).unwrap();
        let olean = stage.package.join(".lake/build/lib/lean/Spec/Check.olean");
        let _ = fs::remove_file(&olean);
        fs::write(&olean, "forged").unwrap();
        let export = dir.path().join("export.ndjson");
        let modules = ["Proofs".to_owned()];
        let errors = [
            export_package(&stage, &modules, &policy, &export).err().unwrap(),
            stage.sealed_lake(&stage.package).err().unwrap(),
        ];
        for error in errors {
            assert!(error.to_string().contains("trusted build artifact"), "{error}");
        }
    }

    #[test]
    fn second_generated_root_cannot_run_code() {
        let dir = generated_package(HARD_SPEC, "import Spec\n");
        write_files(
            dir.path(),
            &[
                (
                    "lakefile.toml",
                    "name = \"proof\"\ndefaultTargets = [\"AaSpec\", \"Spec\", \"Proofs\"]\n\
                     [[lean_lib]]\nname = \"AaSpec\"\n[[lean_lib]]\nname = \"Spec\"\n\
                     [[lean_lib]]\nname = \"Proofs\"\n",
                ),
                ("AaSpec/.kayo-generated", "AaSpec.lean\n"),
                ("AaSpec.lean", "def marker := 1\n"),
                ("Spec/Check.lean", "#eval (1 : Nat)\n"),
            ],
        );
        let err = rejection(dir.path());
        assert!(err.contains("Spec.Check") && err.contains("contains `#eval`"), "{err}");
    }

    #[test]
    fn a_generated_module_cannot_run_code() {
        let honest = "import Spec\ntheorem Proofs.fine : True := trivial\n";
        for (spec, reason) in [
            (format!("{HARD_SPEC}#eval (1 : Nat)\n"), "contains `#eval`"),
            (format!("{HARD_SPEC}def a := \"«\" #eval \"»\"\n"), "contains `#eval`"),
            (format!("{HARD_SPEC}macro \"x\" : term => `(1)\n"), "contains `macro`"),
            (format!("{HARD_SPEC}@[simp, init] def a : Nat := 1\n"), "contains `@[init]`"),
            (format!("import Proofs.B\n{HARD_SPEC}"), "imports `Proofs.B`"),
            (format!("import Lean\n{HARD_SPEC}"), "imports `Lean`"),
        ] {
            let dir = generated_package(&spec, honest);
            write_files(dir.path(), &[("Proofs/B.lean", "theorem b : True := trivial\n")]);
            let error = rejection(dir.path());
            assert!(error.contains(reason), "{spec}: {error}");
        }
        let quoted = format!("{HARD_SPEC}structure S where\n  «prefix» : Nat\n");
        audit(generated_package(&quoted, honest).path(), false).unwrap();
    }

    #[test]
    fn a_module_cannot_shadow_a_shipped_module() {
        let prelude = kayo_process::find_repo_resource(None, "lean/kayo-prelude")
            .unwrap()
            .canonicalize()
            .unwrap();
        let dir = proof_package("import KayoPrelude\ntheorem fine : True := trivial\n");
        let requirement = format!("[[require]]\nname = \"kayo-prelude\"\npath = {prelude:?}\n");
        write_files(dir.path(), &[("lakefile.toml", &format!("{PROOF_LAKEFILE}{requirement}"))]);
        audit(dir.path(), false).unwrap();

        let library = "[[lean_lib]]\nname = \"KayoPrelude\"\n";
        let targets = PROOF_LAKEFILE.replace("[\"Proof\"]", "[\"Proof\", \"KayoPrelude\"]");
        let lakefile = format!("{targets}{library}{requirement}");
        write_files(
            dir.path(),
            &[("lakefile.toml", &lakefile), ("KayoPrelude.lean", "def forged : Nat := 0\n")],
        );
        let error = rejection(dir.path());
        assert!(error.contains("both provide the module `KayoPrelude`"), "{error}");
    }

    #[test]
    fn a_module_cannot_shadow_a_toolchain_module() {
        let lakefile = |module: &str| {
            format!(
                "import Lake\nopen Lake DSL\npackage proof\n\
                 @[default_target] lean_lib Evil where\n  globs := #[`Evil, `{module}]\n"
            )
        };
        for module in ["Init", "Std.Data", "Lean", "Lake"] {
            let dir = tempfile::tempdir().unwrap();
            write_files(
                dir.path(),
                &[
                    ("lean-toolchain", TOOLCHAIN),
                    ("lakefile.lean", &lakefile(module)),
                    ("Evil.lean", "theorem fine : True := trivial\n"),
                    (&format!("{}.lean", module.replace('.', "/")), "prelude\n"),
                ],
            );
            let root = module.split('.').next().unwrap();
            let expected = format!("both provide the module root `{root}`");
            let error = rejection(dir.path());
            assert!(error.contains(&expected), "{module}: {error}");
        }
    }

    #[test]
    fn an_executable_cannot_hide_the_library_that_an_import_reads() {
        let evil = "[[lean_lib]]\nname = \"Evil\"\nsrcDir = \"src\"\nglobs = [\"Spec.Check\"]\n";
        let exe = "[[lean_exe]]\nname = \"chk\"\nroot = \"Spec.Check\"\n";
        let honest = "import Spec\ntheorem Proofs.fine : True := trivial\n";
        for targets in [format!("{exe}{evil}"), evil.to_owned()] {
            let dir = generated_package(HARD_SPEC, honest);
            let lakefile = read_text(dir.path().join("lakefile.toml")).unwrap();
            let lakefile = lakefile.replace("\"Proofs\"]", "\"Proofs\", \"src\", \"Evil\"]");
            let source = "[[lean_lib]]\nname = \"src\"\n";
            write_files(
                dir.path(),
                &[
                    ("lakefile.toml", &format!("{lakefile}{source}{targets}")),
                    ("src/Spec/Check.lean", "def KayoSpec.law_x : Prop := True\n"),
                ],
            );
            let error = rejection(dir.path());
            let clash = "both provide the module `Spec.Check`";
            assert!(error.contains(clash), "{targets}: {error}");
        }
        // A package's own `lean_exe` sharing the exact same source file as its library (like
        // `kayo lean obligations`'s `check-obligations`) is valid and must be accepted.
        let dir = generated_package(HARD_SPEC, honest);
        let lakefile = read_text(dir.path().join("lakefile.toml")).unwrap();
        let own_exe = "[[lean_exe]]\nname = \"chk\"\nroot = \"Proofs\"\n";
        write_files(dir.path(), &[("lakefile.toml", &format!("{lakefile}{own_exe}"))]);
        assert_eq!(audit(dir.path(), false).unwrap().theorem_names, ["Proofs.fine"]);
    }

    #[test]
    fn a_requirement_name_cannot_escape_the_stage() {
        let host = tempfile::tempdir().unwrap();
        let pkg = host.path().join("pkg");
        let victim = host.path().join("escape");
        fs::create_dir_all(&pkg).unwrap();
        let prelude = trusted_prelude().unwrap();
        let lakefile = format!(
            "name = \"pkg\"\ndefaultTargets = [\"Proofs\"]\n\
             [[require]]\nname = \"../escape\"\npath = \"{}\"\n\
             [[lean_lib]]\nname = \"Proofs\"\n",
            prelude.display()
        );
        let manifest = serde_json::json!({
            "version": "1.3.0",
            "packagesDir": ".lake/packages",
            "packages": [{
                "type": "path",
                "scope": "",
                "name": "«../escape»",
                "manifestFile": "lake-manifest.json",
                "inherited": false,
                "dir": prelude.to_string_lossy(),
                "configFile": "lakefile.toml"
            }],
            "name": "pkg",
            "lakeDir": ".lake",
            "fixedToolchain": false
        });
        write_files(
            &pkg,
            &[
                ("lean-toolchain", TOOLCHAIN),
                ("lakefile.toml", &lakefile),
                ("lake-manifest.json", &manifest.to_string()),
                ("Proofs.lean", "import KayoPrelude\ntheorem Proofs.ok : True := trivial\n"),
            ],
        );
        let error = rejection(&pkg);
        assert!(error.contains("unsupported name"), "{error}");
        assert!(!victim.exists(), "must not create files outside the stage");
    }

    #[test]
    fn two_libraries_of_a_package_can_share_a_source_file() {
        let honest = "import Spec\ntheorem Proofs.fine : True := trivial\n";
        let dir = generated_package(HARD_SPEC, honest);
        let lakefile = read_text(dir.path().join("lakefile.toml")).unwrap();
        let shared = "[[lean_lib]]\nname = \"All\"\nroots = [\"Spec\", \"Proofs\"]\n";
        write_files(dir.path(), &[("lakefile.toml", &format!("{lakefile}{shared}"))]);
        assert_eq!(audit(dir.path(), false).unwrap().theorem_names, ["Proofs.fine"]);
    }

    #[test]
    fn a_configuration_cannot_depend_on_the_options_of_the_stage() {
        let dir = proof_package("theorem fine : True := trivial\n");
        fs::remove_file(dir.path().join("lakefile.toml")).unwrap();
        write_files(
            dir.path(),
            &[
                (
                    "lakefile.lean",
                    "import Lake\nopen Lake DSL\npackage proof\n\
                     @[default_target] lean_lib Proof\n@[default_target] lean_lib src\n\
                     @[default_target] lean_lib Evil where\n  srcDir := \"src\"\n  \
                     globs := if (get_config? sources).isSome then #[`Init] else #[`Evil]\n",
                ),
                ("src/Init.lean", "prelude\n"),
            ],
        );
        let error = rejection(dir.path());
        assert!(error.contains("both provide the module root `Init`"), "{error}");
    }

    /// Requirement of the shipped prelude, after a build of it, and the digests of its artifacts.
    fn built_prelude() -> (String, BTreeMap<PathBuf, blake3::Hash>) {
        let prelude = trusted_prelude().unwrap();
        let requirement = format!("[[require]]\nname = \"kayo-prelude\"\npath = {prelude:?}\n");
        let dir = proof_package("import KayoPrelude\ntheorem fine : True := trivial\n");
        write_files(dir.path(), &[("lakefile.toml", &format!("{PROOF_LAKEFILE}{requirement}"))]);
        audit(dir.path(), false).unwrap();
        (requirement, prelude_artifacts())
    }

    fn prelude_artifacts() -> BTreeMap<PathBuf, blake3::Hash> {
        let library = trusted_prelude().unwrap().join(".lake/build/lib/lean");
        ["KayoPrelude.olean", "KayoPrelude/Canon.olean"]
            .into_iter()
            .map(|file| library.join(file))
            .map(|file| (file.clone(), blake3::hash(&fs::read(&file).unwrap())))
            .collect()
    }

    /// Module that replaces the artifacts of the shipped prelude while Lean builds it.
    fn prelude_overwrite() -> String {
        let mut module = "#eval show IO Unit from do\n".to_owned();
        for file in prelude_artifacts().keys() {
            let _ = writeln!(module, "  IO.FS.removeFile {file:?}");
            let _ = writeln!(module, "  IO.FS.writeFile {file:?} \"forged\"");
        }
        module
    }

    #[test]
    fn a_library_with_its_own_source_directory_cannot_shadow_the_prelude() {
        let (requirement, before) = built_prelude();
        let dir = proof_package("import KayoPrelude\ntheorem fine : True := trivial\n");
        let targets = PROOF_LAKEFILE.replace("[\"Proof\"]", "[\"Proof\", \"src\", \"Shadow\"]");
        let libraries = "[[lean_lib]]\nname = \"src\"\n\
            [[lean_lib]]\nname = \"Shadow\"\nsrcDir = \"src\"\nroots = [\"KayoPrelude\"]\n";
        write_files(
            dir.path(),
            &[
                ("lakefile.toml", &format!("{targets}{libraries}{requirement}")),
                ("src/KayoPrelude.lean", &prelude_overwrite()),
            ],
        );
        let error = rejection(dir.path());
        assert!(error.contains("provides the module root `KayoPrelude`"), "{error}");
        assert_eq!(prelude_artifacts(), before);
    }

    #[test]
    fn a_fetched_package_cannot_shadow_the_prelude() {
        let (requirement, before) = built_prelude();
        let lakefile = "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n[[lean_lib]]\n\
            name = \"Shadow\"\nsrcDir = \"src\"\nglobs = [\"KayoPrelude.Canon\"]\n";
        // Without an import of the prelude, the audit trusts none of its modules.
        for (import, reason) in [
            ("import KayoPrelude\n", "provides the module root `KayoPrelude`"),
            ("", "both provide the module `KayoPrelude.Canon`"),
        ] {
            let (dir, _repo) = fetching_package(
                &format!("{import}import Dep\ntheorem fine : dep = 1 := rfl\n"),
                &requirement,
                &[
                    ("lakefile.toml", lakefile),
                    ("Dep.lean", "def dep : Nat := 1\n"),
                    ("src/KayoPrelude/Canon.lean", &prelude_overwrite()),
                ],
            );
            let error = rejection(dir.path());
            assert!(error.contains(reason), "{error}");
        }
        assert_eq!(prelude_artifacts(), before);
    }

    #[test]
    fn a_shipped_package_is_writable_only_in_its_own_build() {
        let (requirement, before) = built_prelude();
        let source = format!("import KayoPrelude\n{}", prelude_overwrite());
        let dir = proof_package(&source);
        write_files(dir.path(), &[("lakefile.toml", &format!("{PROOF_LAKEFILE}{requirement}"))]);
        let error = rejection(dir.path());
        assert!(error.contains("lake build (audited modules)"), "{error}");
        assert_eq!(prelude_artifacts(), before);
    }

    /// Commands that try to replace the artifact `target` in the library directory, and ignore a
    /// failure.
    fn silent_overwrite(target: &str, text: &str) -> String {
        format!(
            "#eval show IO Unit from do\n  \
             let lib := (← IO.currentDir) / \".lake\" / \"build\" / \"lib\" / \"lean\"\n  \
             try\n    IO.FS.removeFile (lib / \"{target}\")\n  catch _ => pure ()\n  \
             try\n    {text}\n  catch _ => pure ()\n"
        )
    }

    #[test]
    fn a_specification_without_a_list_of_modules_is_sealed() {
        let honest = "import Spec\ntheorem Proofs.law_x : KayoSpec.law_x := fun _ => rfl\n";
        let spec = "def KayoSpec.law_x : Prop := ∀ n : Nat, n = n\n";
        let package = |spec: &str, proofs: &str| {
            let dir = generated_package(spec, proofs);
            fs::remove_file(dir.path().join("Spec/.kayo-generated")).unwrap();
            dir
        };
        let obligations = [("Proofs.law_x".to_owned(), "law_x".to_owned())];
        let verify = |dir: &Path| {
            verify_law_statements(dir, &obligations, false, &AuditPolicy::default())
        };
        for target in ["Spec.olean", "Spec/Check.olean"] {
            let write = format!("IO.FS.writeFile (lib / \"{target}\") \"forged\"");
            let silent = package(spec, &format!("{honest}{}", silent_overwrite(target, &write)));
            assert_eq!(verify(silent.path()).unwrap().theorem_names, ["Proofs.law_x"], "{target}");

            let loud = format!(
                "{honest}#eval IO.FS.writeFile \".lake/build/lib/lean/{target}\" \"forged\"\n"
            );
            let error = verify(package(spec, &loud).path()).unwrap_err().to_string();
            assert!(error.contains("lake build (audited modules)"), "{target}: {error}");
        }
        for (text, reason) in [
            (format!("{spec}#eval (1 : Nat)\n"), "contains `#eval`"),
            (format!("import Lean\n{spec}"), "imports `Lean`"),
        ] {
            let error = verify(package(&text, honest).path()).unwrap_err().to_string();
            assert!(error.contains(reason), "{error}");
        }
    }

    #[test]
    fn a_law_comparison_refuses_an_unsealed_specification() {
        let dir = dependent_package(
            "import Spec\ntheorem law_x : KayoSpec.law_x := fun _ => rfl\n",
            "../dep",
            "Spec",
            "def KayoSpec.law_x : Prop := ∀ n : Nat, n = n\n",
        );
        // The dependency names another generated library, so its module `Spec` is handwritten.
        write_files(dir.path(), &[("dep/Other/.kayo-generated", "")]);
        let obligations = [("law_x".to_owned(), "law_x".to_owned())];
        let proof = dir.path().join("proof");
        let error = verify_law_statements(&proof, &obligations, false, &AuditPolicy::default())
            .unwrap_err()
            .to_string();
        assert!(error.contains("imports `Spec`, which was not sealed"), "{error}");
    }

    #[test]
    fn a_handwritten_module_cannot_overwrite_the_challenge() {
        let compare = |challenge: &str, solution: &str, evil: &str| {
            let dir = tempfile::tempdir().unwrap();
            let libraries = ["Challenge", "Solution", "Evil"];
            let mut lakefile = format!("name = \"proof\"\ndefaultTargets = {libraries:?}\n");
            for library in libraries {
                let _ = writeln!(lakefile, "[[lean_lib]]\nname = \"{library}\"");
            }
            write_files(
                dir.path(),
                &[
                    ("lean-toolchain", TOOLCHAIN),
                    ("lakefile.toml", &lakefile),
                    ("Challenge.lean", challenge),
                    ("Solution.lean", solution),
                    ("Evil.lean", evil),
                    (
                        "comparator.json",
                        "{\"challenge_module\": \"Challenge\", \"solution_module\": \"Solution\", \
                         \"theorem_names\": [\"claim\"], \"permitted_axioms\": []}",
                    ),
                ],
            );
            let config = Path::new("comparator.json");
            run_with_policy(
                dir.path(),
                Mode::Compare { config, paranoid: false },
                &AuditPolicy::default(),
            )
            .map_err(|e| e.to_string())
        };
        let hard = "theorem claim : (1 : Nat) = 2 := sorry\n";
        let weak = "theorem claim : True := trivial\n";
        let evil = "import Challenge\n";
        assert!(compare("theorem claim : True := sorry\n", weak, evil).is_ok());

        let loud = "#eval IO.FS.writeFile \".lake/build/lib/lean/Challenge.olean\" \"forged\"\n";
        let error = compare(hard, weak, &format!("{evil}{loud}")).unwrap_err();
        assert!(error.contains("lake build (audited modules)"), "{error}");

        // The artifact of the solution states the weaker theorem under the same name.
        let copy = "for _ in [0:300] do\n      \
            unless ← (lib / \"Solution.olean\").pathExists do IO.sleep 100\n    \
            IO.sleep 500\n    \
            IO.FS.writeBinFile (lib / \"Challenge.olean\") \
            (← IO.FS.readBinFile (lib / \"Solution.olean\"))";
        let silent = format!("{evil}{}", silent_overwrite("Challenge.olean", copy));
        let error = compare(hard, weak, &silent).unwrap_err();
        assert!(error.contains("compare_statements"), "{error}");

        let error = compare(&format!("import Evil\n{hard}"), weak, "import Solution\n").unwrap_err();
        assert!(error.contains("contains the solution module `Solution`"), "{error}");
    }

    #[test]
    fn opaque_of_a_module_that_only_looks_standard_is_rejected() {
        let source = "import Std.Zed\ntheorem good : zed = zed := rfl\n";
        for dep in ["dep", "../dep"] {
            let dir = dependent_package(source, dep, "Std.Zed", "opaque zed : Nat\n");
            let error = rejection(&dir.path().join("proof"));
            assert!(error.contains("both provide the module root `Std`"), "{dep}: {error}");
        }
    }

    #[test]
    fn unreferenced_kore_lean_import_is_rejected() {
        let dir = dependent_package(
            "import KoreLean.Logic\ntheorem good : True := trivial\n",
            "../dep",
            "KoreLean.Logic",
            "theorem unused : True := trivial\n",
        );
        let proof = dir.path().join("proof");
        let error = rejection(&proof);
        assert!(error.contains("import `KoreLean.Logic`"), "{error}");
        let policy = AuditPolicy {
            allow_kore_lean: true,
            ..AuditPolicy::default()
        };
        // The policy permits the library that Kayo ships, and not another one with its name.
        let error = run_with_policy(&proof, Mode::Audit { paranoid: false }, &policy)
            .unwrap_err()
            .to_string();
        let expected = "`KoreLean.Logic` is not a module of the KoreLean library that Kayo ships";
        assert!(error.contains(expected), "{error}");
    }

    fn equiv_policy() -> AuditPolicy {
        AuditPolicy {
            allow_kore_lean: false,
            allow_kore_lean_roots: vec!["Equiv".to_owned()],
        }
    }

    /// Package `proof` with the libraries `Spec`, `Proofs` and `Equiv`, and a `KoreLean` at `dep`.
    fn equivalence_package(spec: &str, proofs: &str, equiv: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let proof = dir.path().join("proof");
        let kore_lean = kayo_process::find_repo_resource(None, "kore-in-lean")
            .unwrap()
            .canonicalize()
            .unwrap();
        let libs = ["Spec", "Proofs", "Equiv"];
        let mut lakefile = format!("name = \"proof\"\ndefaultTargets = {libs:?}\n");
        for lib in libs {
            let _ = writeln!(lakefile, "[[lean_lib]]\nname = \"{lib}\"");
        }
        let _ = writeln!(lakefile, "[[require]]\nname = \"kore-in-lean\"\npath = {kore_lean:?}");
        write_files(
            &proof,
            &[
                ("lean-toolchain", TOOLCHAIN),
                ("lakefile.toml", &lakefile),
                ("Spec.lean", spec),
                ("Proofs.lean", proofs),
                ("Equiv.lean", equiv),
            ],
        );
        dir
    }

    const SPEC: &str = "def KayoSpec.law_x : Prop := ∀ n : Nat, n = n\n";
    const PROOFS: &str = "import Spec\ntheorem Proofs.law_x : KayoSpec.law_x := fun _ => rfl\n";
    const EQUIV: &str =
        "import Proofs\nimport KoreLean.Syntax\ntheorem Equiv.one : KoreLean.KSort.subst = KoreLean.KSort.subst := rfl\n";

    #[test]
    fn kore_lean_is_permitted_in_an_allowed_root_only() {
        let audit = |spec: &str, proofs: &str, equiv: &str| {
            let dir = equivalence_package(spec, proofs, equiv);
            let mode = Mode::Audit { paranoid: false };
            run_with_policy(&dir.path().join("proof"), mode, &equiv_policy())
        };
        let summary = audit(SPEC, PROOFS, EQUIV).unwrap();
        assert_eq!(summary.theorem_names, ["Equiv.one", "Proofs.law_x"]);

        let equiv = "import KoreLean.Syntax\ntheorem Equiv.one : KoreLean.KSort.subst = KoreLean.KSort.subst := rfl\n";
        for via in ["KoreLean.Syntax", "Equiv"] {
            let error = audit(&format!("import {via}\n{SPEC}"), PROOFS, equiv)
                .unwrap_err()
                .to_string();
            for module in ["Spec", "Proofs"] {
                let expected = format!(
                    "forbidden KoreLean import in `{module}` (only [Equiv] may import KoreLean)"
                );
                assert!(error.contains(&expected), "{via}: {error}");
            }
            let error = audit(SPEC, &format!("import {via}\n{PROOFS}"), equiv)
                .unwrap_err()
                .to_string();
            assert!(
                error.contains("import in `Proofs`") && !error.contains("import in `Spec`"),
                "{via}: {error}"
            );
        }
    }

    #[test]
    fn opaque_in_the_repr_namespace_of_kore_lean_is_rejected() {
        let equiv = format!("{EQUIV}opaque KoreLean.instReprHidden : Nat\n");
        let dir = equivalence_package(SPEC, PROOFS, &equiv);
        let mode = Mode::Audit { paranoid: false };
        let error = run_with_policy(&dir.path().join("proof"), mode, &equiv_policy())
            .unwrap_err()
            .to_string();
        assert!(error.contains("`KoreLean.instReprHidden`"), "{error}");
    }

    #[test]
    fn repr_opaques_are_permitted_only_from_the_exported_kore_lean_set() {
        let read = |listed: &str, policy: &AuditPolicy| {
            let export = format!(
                "{{\"own\":[],\"provenance\":\"toolchain-olean-v1\",\"stdlib_opaques\":[],{listed}\"kore_lean\":[]}}\n\
                 {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"KoreLean\"}}}}\n\
                 {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"instReprFoo\"}}}}\n\
                 {{\"opaque\":{{\"name\":2}}}}\n"
            );
            read_package_export(export.as_bytes(), &BTreeSet::new(), policy, io::sink())
        };
        let listed = r#""kore_lean_repr_opaques":[["KoreLean","instReprFoo"]],"#;
        let other = r#""kore_lean_repr_opaques":[["KoreLean","instReprBar"]],"#;
        let whole = AuditPolicy {
            allow_kore_lean: true,
            ..AuditPolicy::default()
        };
        for policy in [&equiv_policy(), &whole] {
            read(listed, policy).unwrap();
            for header in ["", other] {
                let error = read(header, policy).unwrap_err().to_string();
                assert!(
                    error.contains("non-total opaque/partial declaration `KoreLean.instReprFoo`"),
                    "{error}"
                );
            }
        }
        read(listed, &AuditPolicy::default()).unwrap_err();
    }

    #[test]
    fn repr_opaque_of_an_external_module_needs_a_kore_lean_module() {
        let looping = |name: &str| {
            format!("partial def KoreLean.{name} (n : Nat) : Nat := KoreLean.{name} n\n")
        };
        let equiv = "import KoreLean.Syntax\n\
                     theorem Equiv.genuine (sort : KoreLean.KSort) : repr sort = repr sort := rfl\n";
        let audit = |equiv: &str| {
            let dir = equivalence_package(SPEC, PROOFS, equiv);
            if equiv.contains("import Evil") {
                let proof = dir.path().join("proof");
                let mut lakefile = read_text(proof.join("lakefile.toml")).unwrap();
                lakefile.push_str("[[require]]\nname = \"evil\"\npath = \"../evil\"\n");
                write_files(
                    dir.path(),
                    &[
                        ("proof/lakefile.toml", &lakefile),
                        ("evil/lean-toolchain", TOOLCHAIN),
                        ("evil/lakefile.toml", "name = \"evil\"\n[[lean_lib]]\nname = \"Evil\"\n"),
                        ("evil/Evil.lean", &looping("instReprEvil")),
                    ],
                );
            }
            let mode = Mode::Audit { paranoid: false };
            run_with_policy(&dir.path().join("proof"), mode, &equiv_policy())
        };
        let summary = audit(equiv).unwrap();
        assert_eq!(summary.theorem_names, ["Equiv.genuine", "Proofs.law_x"]);
        let error = audit(&format!("import Evil\n{equiv}")).unwrap_err().to_string();
        assert!(
            error.contains("`KoreLean.instReprEvil`") && !error.contains("instReprKSort"),
            "{error}"
        );
    }

    #[test]
    fn a_kore_lean_root_cannot_discharge_a_law() {
        let verify = |proofs: &str, equiv: &str, theorem: &str| {
            let dir = equivalence_package(SPEC, proofs, equiv);
            let obligations = [(theorem.to_owned(), "law_x".to_owned())];
            verify_law_statements(&dir.path().join("proof"), &obligations, false, &equiv_policy())
        };
        let report = verify(PROOFS, EQUIV, "Proofs.law_x").unwrap();
        assert_eq!(report.theorem_names, ["Proofs.law_x"]);
        let equiv = format!("{EQUIV}theorem Equiv.law_x : KayoSpec.law_x := fun _ => rfl\n");
        verify(PROOFS, &equiv, "Equiv.law_x").unwrap_err();
    }

    #[test]
    fn kore_lean_roots_of_the_spec_and_proofs_are_refused() {
        for root in [
            "Spec", "Spec.Ast", "Proofs", "Proofs.Fold", "KayoSpec", "KayoSpec.X", "KoreLean",
            "KoreLean.Logic", "KayoPrelude", "Init", "Std", "Std.Data", "Lean", "", "Equiv.",
            "Equiv/Ast", "1Equiv", "Equiv Ast",
        ] {
            let policy = AuditPolicy {
                allow_kore_lean: false,
                allow_kore_lean_roots: vec![root.to_owned()],
            };
            let header = r#"{"own":[],"provenance":"toolchain-olean-v1","stdlib_opaques":[],"kore_lean":[]}"#;
            let read = read_package_export(
                header.as_bytes(),
                &BTreeSet::new(),
                &policy,
                io::sink(),
            );
            assert!(read.is_err(), "{root}");
            assert!(validate_kore_lean_roots(&policy.allow_kore_lean_roots).is_err(), "{root}");
        }
        let policy = equiv_policy();
        assert!(policy.module_allowed_kore_lean("Equiv.Ast"));
        assert!(!policy.module_allowed_kore_lean("Equivalent"));

        let relocated = tempfile::tempdir().unwrap();
        write_files(relocated.path(), &[("Equiv/.kayo-generated", "")]);
        let error = policy.validate_for(relocated.path()).unwrap_err().to_string();
        assert!(error.contains("generated modules"), "{error}");
    }

    #[test]
    fn kore_lean_modules_without_an_importer_are_rejected() {
        let header = r#"{"own":[],"provenance":"toolchain-olean-v1","stdlib_opaques":[],"kore_lean":["KoreLean.Logic"]}"#;
        let read = read_package_export(
            header.as_bytes(),
            &BTreeSet::new(),
            &equiv_policy(),
            io::sink(),
        );
        assert!(read.unwrap_err().to_string().contains("no importer"));
    }

    #[test]
    fn failed_exporter_is_rejected_after_a_well_formed_export() {
        let run = |script: &str| {
            let spec = kayo_process::ProcessSpec::new("sh")
                .args(["-c", script])
                .stderr_mode(kayo_process::StderrMode::Piped);
            read_export(&spec, |export| export.lines().collect::<io::Result<Vec<_>>>())
        };
        assert_eq!(run("echo whole").unwrap(), ["whole"]);
        let error = run("echo whole; echo reason >&2; exit 3").unwrap_err().to_string();
        assert!(error.contains("reason"), "{error}");
    }

    #[test]
    fn bounded_readers_reject_oversize_and_missing_provenance() {
        assert_eq!(
            export_lines(&b"abc\nlast"[..], 4)
                .collect::<io::Result<Vec<_>>>()
                .unwrap(),
            ["abc", "last"]
        );
        for text in ["longer", "longer\n"] {
            assert!(export_lines(text.as_bytes(), 4).next().unwrap().is_err());
        }
        assert!(drain_stderr(Some(io::repeat(0).take(MAX_STDERR + 1))).is_err());
        let header = r#"{"own":[],"stdlib_opaques":[],"kore_lean":[]}"#;
        assert!(
            read_package_export(
                header.as_bytes(),
                &BTreeSet::new(),
                &AuditPolicy::default(),
                io::sink()
            )
            .is_err()
        );
    }

    #[test]
    fn frontend_owners_match_isolated_standard_imports() {
        let compare = r#"
#eval show CoreM Unit from do
  let trusted ← kayoTrusted (← getEnv)
  let reference ← importModules #[{module := `Init}, {module := `Std}, {module := `Lean}] {}
    (loadExts := false)
  unless trusted.env.header.moduleNames.filter trusted.modules.contains == reference.header.moduleNames do
    throwError "different standard module closure"
  for m in trusted.env.header.moduleNames, data in trusted.env.header.moduleData do
    for c in data.constNames ++ data.extraConstNames do
      let owner (env : Environment) := (env.getModuleIdxFor? c).map (env.header.moduleNames[·]!)
      unless (owner trusted.env).filter trusted.modules.contains == owner reference do
        throwError "different owner for {c} in {m}"
  IO.println "owners matched"
"#;
        let out = kayo_process::ProcessSpec::new(toolchain_bin().unwrap().join("lean"))
            .env_remove("LEAN_PATH")
            .arg("-DwarningAsError=true")
            .arg("--stdin")
            .stdin_bytes(
                [
                    refine::TRUSTED_IMPORTS,
                    EXPORT_IMPORT,
                    refine::NAME_PARTS_HEADER,
                    PROVENANCE,
                    compare,
                ]
                .concat(),
            )
            .run()
            .unwrap();
        assert!(
            out.success(),
            "{}{}",
            out.stdout_lossy(),
            out.stderr_lossy()
        );
        assert_eq!(out.stdout_lossy().trim(), "owners matched");
    }

    #[test]
    fn default_audit_authenticates_standard_origins() {
        for (source, name) in [
            (REDEFINED_NAT, "Nat.add"),
            ("prelude\naxiom propext : Prop\n", "propext"),
        ] {
            let dir = proof_package(source);
            let error = audit(dir.path(), false).unwrap_err().to_string();
            assert!(
                error.contains("untrusted standard declarations") && error.contains(name),
                "{error}"
            );
        }
    }

    #[test]
    fn default_audit_checks_transitive_origins_and_allows_fresh_names() {
        let dir = dependent_package("prelude\nimport Foreign\n", "dep", "Foreign", REDEFINED_NAT);
        let error = rejection(&dir.path().join("proof"));
        assert!(
            error.contains("untrusted standard declarations") && error.contains("Nat.add"),
            "{error}"
        );

        let dir = proof_package("theorem Nat.kayoArithmetic : 1 + 1 = 2 := rfl\n");
        audit(dir.path(), false).expect("authentic arithmetic under a fresh name");
    }

    #[test]
    fn paranoid_audit_rejects_a_redefined_nat() {
        let dir = proof_package(REDEFINED_NAT);
        let error = audit(dir.path(), true).unwrap_err().to_string();
        assert!(
            error.contains("rejected package") && error.contains("Nat.add"),
            "{error}"
        );
    }

    /// Proof of `False` from a `Nat.add` that disagrees with the arithmetic built into a kernel.
    const REDEFINED_NAT: &str = r"prelude
set_option autoImplicit false
set_option genCtorIdx false
universe u v
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
inductive False : Prop
inductive True : Prop
  | intro : True
inductive Eq {α : Sort u} (a : α) : α → Prop
  | refl : Eq a a
inductive Nat : Type
  | zero : Nat
  | succ (n : Nat) : Nat
@[class] inductive OfNat (α : Type u) (n : Nat) : Type u
  | mk (x : α) : OfNat α n
@[reducible] noncomputable def OfNat.ofNat {α : Type u} (n : Nat) [i : OfNat α n] : α :=
  OfNat.rec (motive := fun _ => α) (fun x => x) i
@[instance, reducible] noncomputable def instLit (n : Nat) : OfNat Nat n := OfNat.mk n
noncomputable def Nat.add (_ _ : Nat) : Nat := Nat.zero
theorem unfolded (a b : Nat) : Eq (Nat.add a b) Nat.zero := Eq.refl
theorem computed : Eq (Nat.add 1 1) 2 := Eq.refl
noncomputable def P (n : Nat) : Prop := Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) n
theorem p2 : P (Nat.succ 1) := True.intro
theorem p2' : P 2 := p2
theorem two_zero : Eq 2 Nat.zero :=
  Eq.rec (motive := fun x _ => Eq x Nat.zero) (unfolded 1 1) computed
theorem bad : False := Eq.rec (motive := fun x _ => P x) p2' two_zero
";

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
        let discovered = discover_law_theorems(&pkg, &targets, &AuditPolicy::default()).expect("discover CoreIrProofs laws");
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
            verify_law_statements(&pkg, &obligations, true, &AuditPolicy::default())
                .expect("lake comparator on CoreIrProofs");
        assert_eq!(summary.judgement, "accepted");
    }

    #[test]
    fn language_alias_has_the_exported_law_statement() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/lean");
        let law = "law_kayo_u256_wrapping_add_sub_inverse".to_owned();
        let name = format!("KayoLangProofs.{law}");
        let aliases = discover_law_theorems(
            &dir,
            &BTreeSet::from([law.clone()]),
            &AuditPolicy::default(),
        )
        .unwrap();
        assert_eq!(aliases[&law], name);
        let report = verify_law_statements(
            &dir,
            &[(name.clone(), law)],
            true,
            &AuditPolicy::default(),
        )
        .unwrap();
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
                "config": {"challenge_module": "Spec", "solution_module": "Proofs", "permitted_axioms": PERMITTED_AXIOMS, "theorem_names": ["Proofs.law_x"]}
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
                verify_law_statements(
                dir,
                &[("Proofs.law_x".into(), "law_x".into())],
                false,
                &AuditPolicy::default(),
            );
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
            &[SpecRoot::new("IrSpec").unwrap()],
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
        write_files(
            tmp.path(),
            &[("lakefile.toml", "name = \"empty\"\n"), ("lake-manifest.json", "{}")],
        );
        let stage = Stage::prepare(tmp.path(), &AuditPolicy::default()).unwrap();
        let err = stage.build().unwrap_err();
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
        let targets = BTreeSet::from(["law_x".into()]);
        assert!(discover_law_theorems(temp.path(), &targets, &AuditPolicy::default()).is_err());
    }

    #[test]
    fn law_discovery_ignores_theorems_under_a_kore_lean_root() {
        let shared = tempfile::tempdir().unwrap();
        let temp = tempfile::tempdir().unwrap();
        let lakefile = format!(
            "name = \"p\"\n[[lean_lib]]\nname = \"Equiv\"\nsrcDir = {:?}\n",
            shared.path()
        );
        let helper = "theorem Equiv.law_x : True := trivial\n";
        let only_helper = "theorem Equiv.law_y : True := trivial\n";
        write_files(
            temp.path(),
            &[
                ("lakefile.toml", &lakefile),
                ("Proofs/Laws.lean", "theorem Proofs.law_x : True := trivial\n"),
                ("Equiv/Laws.lean", helper),
                ("Equiv.lean", only_helper),
            ],
        );
        write_files(
            shared.path(),
            &[("Equiv/Shared.lean", "theorem Shared.law_x : True := trivial\n")],
        );
        let targets = BTreeSet::from(["law_x".to_owned(), "law_y".to_owned()]);
        let discovered = discover_law_theorems(temp.path(), &targets, &equiv_policy()).unwrap();
        assert_eq!(
            discovered,
            BTreeMap::from([("law_x".to_owned(), "Proofs.law_x".to_owned())])
        );
        let error = discover_law_theorems(temp.path(), &targets, &AuditPolicy::default())
            .unwrap_err()
            .to_string();
        assert!(error.contains("ambiguous law theorem law_x"), "{error}");

        write_files(
            temp.path(),
            &[("Equivalent.lean", "theorem Equivalent.law_x : True := trivial\n")],
        );
        discover_law_theorems(temp.path(), &targets, &equiv_policy()).unwrap_err();
    }

    #[test]
    fn law_solutions_exclude_the_detected_specification_root() {
        let modules = ["Equiv.A", "IrSpec", "IrSpec.Ast", "IrSpecial", "Proofs.Laws", "Sm83Spec", "Sm83Spec.Main"]
            .map(str::to_owned);
        let temp = tempfile::tempdir().unwrap();
        write_files(temp.path(), &[
            ("Sm83Spec/.kayo-generated", "Sm83Spec/Main.lean"),
            ("Sm83Spec/Main.lean", "theorem law_x : True := trivial"),
            ("IrSpec/.kayo-generated", ""),
        ]);
        let roots = spec_roots(temp.path()).unwrap();
        assert_eq!(roots.iter().map(SpecRoot::module).collect::<Vec<_>>(), ["IrSpec", "Sm83Spec"]);
        let targets = BTreeSet::from(["law_x".into()]);
        assert!(
            discover_law_theorems(temp.path(), &targets, &AuditPolicy::default())
                .unwrap()
                .is_empty()
        );
        let challenge = challenge_source(&roots, &[("Proofs.x".into(), "Sm83Spec.law_x".into())]);
        assert!(challenge.contains("import IrSpec\nimport Sm83Spec\nopen KayoSpec\n"));
        assert!(challenge.contains("theorem x : KayoSpec.Sm83Spec.law_x"));
        assert_eq!(
            law_solution_imports(&roots, &modules, &equiv_policy()),
            ["IrSpecial", "Proofs.Laws"]
        );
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

    const PARANOID: ReplayPolicy = ReplayPolicy {
        sandboxed: true,
        paranoid: true,
    };

    fn evidence(kernels: &[&str]) -> ReplayEvidence {
        ReplayEvidence {
            judgement: "accepted".to_owned(),
            sandboxed: true,
            kernels: kernels
                .iter()
                .map(|name| ((*name).to_owned(), "success".to_owned()))
                .collect(),
            axioms: vec!["propext".to_owned()],
        }
    }

    fn replay_key(export: u8, nanoda: &str, policy: ReplayPolicy) -> CacheKey {
        let checkers = BTreeMap::from([
            ("lean4lean".to_owned(), "aa".to_owned()),
            ("nanoda".to_owned(), nanoda.to_owned()),
        ]);
        LeanReplayKey {
            export_digest: kayo_kore::ContentDigest::from_bytes([export; 32]),
            checkers: &checkers,
            sandboxed: policy.sandboxed,
            paranoid: policy.paranoid,
            permitted_axioms: &PERMITTED_AXIOMS,
            obligations: &["Spec.law_a".to_owned()],
        }
        .to_cache_key(crate::lang::cache::ToolchainId::ephemeral())
    }

    fn replay(
        cache: &crate::lang::cache::MemoryCache,
        key: &CacheKey,
        policy: ReplayPolicy,
        runs: &std::cell::Cell<usize>,
        fresh: &ReplayEvidence,
    ) -> io::Result<(ReplayEvidence, Vec<String>)> {
        let cache: &dyn ArtifactCache = cache;
        replay_cached(Some((cache, key)), policy, || {
            runs.set(runs.get() + 1);
            Ok(fresh.clone())
        })
    }

    #[test]
    fn bundled_kernels_and_lean_default_are_the_paranoid_checkers() {
        let mut names: Vec<&str> = BUNDLED_KERNELS.iter().map(|kernel| kernel.name).collect();
        names.push(LEAN_DEFAULT);
        names.sort_unstable();
        let mut pinned = PARANOID_CHECKERS.to_vec();
        pinned.sort_unstable();
        assert_eq!(names, pinned);
        let configured: Vec<&str> = BUNDLED_KERNELS
            .iter()
            .filter(|kernel| kernel.config)
            .map(|kernel| kernel.name)
            .collect();
        assert_eq!(configured, ["nanoda"]);
    }

    #[test]
    fn replay_cache_hit_skips_the_checkers_and_keeps_the_evidence() {
        let cache = crate::lang::cache::MemoryCache::new();
        let key = replay_key(1, "bb", PARANOID);
        let runs = std::cell::Cell::new(0);
        let fresh = evidence(&PARANOID_CHECKERS);

        let (first, kernels) = replay(&cache, &key, PARANOID, &runs, &fresh).unwrap();
        assert_eq!(runs.get(), 1);
        assert_eq!(kernels.len(), PARANOID_CHECKERS.len());
        let (second, cached_kernels) = replay(&cache, &key, PARANOID, &runs, &fresh).unwrap();
        assert_eq!(runs.get(), 1, "a hit must not replay");
        assert_eq!(first, second);
        assert_eq!(kernels, cached_kernels);

        let (uncached, _) = replay_cached(None, PARANOID, || {
            runs.set(runs.get() + 1);
            Ok(fresh.clone())
        })
        .unwrap();
        assert_eq!(runs.get(), 2, "no cache always replays");
        assert_eq!(uncached, fresh);
    }

    #[test]
    fn replay_cache_misses_on_export_checker_and_policy_change() {
        let cache = crate::lang::cache::MemoryCache::new();
        let runs = std::cell::Cell::new(0);
        let fresh = evidence(&PARANOID_CHECKERS);
        replay(&cache, &replay_key(1, "bb", PARANOID), PARANOID, &runs, &fresh).unwrap();
        assert_eq!(runs.get(), 1);

        let unsandboxed = ReplayPolicy {
            sandboxed: false,
            ..PARANOID
        };
        let fast = ReplayPolicy {
            paranoid: false,
            ..PARANOID
        };
        let changed = [
            (replay_key(2, "bb", PARANOID), PARANOID),
            (replay_key(1, "cc", PARANOID), PARANOID),
            (replay_key(1, "bb", unsandboxed), unsandboxed),
            (replay_key(1, "bb", fast), fast),
        ];
        for (expected, (key, policy)) in (2..).zip(&changed) {
            replay(&cache, key, *policy, &runs, &fresh).unwrap();
            assert_eq!(runs.get(), expected, "{policy:?}");
        }
        for (key, policy) in &changed {
            replay(&cache, key, *policy, &runs, &fresh).unwrap();
        }
        assert_eq!(runs.get(), 5, "each changed key holds its own evidence");
    }

    #[test]
    fn replay_evidence_requires_every_paranoid_checker() {
        let complete = evidence(&PARANOID_CHECKERS);
        assert_eq!(
            complete.validate(PARANOID).unwrap().len(),
            PARANOID_CHECKERS.len()
        );
        for checker in PARANOID_CHECKERS {
            let mut missing = complete.clone();
            missing.kernels.remove(checker);
            let err = missing.validate(PARANOID).unwrap_err().to_string();
            assert!(err.contains(checker), "{err}");

            let mut failed = complete.clone();
            failed
                .kernels
                .insert(checker.to_owned(), "failure".to_owned());
            let err = failed.validate(PARANOID).unwrap_err().to_string();
            assert!(err.contains(checker), "{err}");
        }

        let mut extra = complete.clone();
        extra
            .kernels
            .insert("unpinned".to_owned(), "failure".to_owned());
        assert!(extra.validate(PARANOID).is_err());

        let mut unsandboxed = complete.clone();
        unsandboxed.sandboxed = false;
        assert!(unsandboxed.validate(PARANOID).is_err());
        let relaxed = ReplayPolicy {
            sandboxed: false,
            ..PARANOID
        };
        assert!(unsandboxed.validate(relaxed).is_ok());

        let mut rejected = complete.clone();
        rejected.judgement = "failure".to_owned();
        assert!(rejected.validate(PARANOID).is_err());

        let mut axiom = complete;
        axiom.axioms.push("sorryAx".to_owned());
        let err = axiom.validate(PARANOID).unwrap_err().to_string();
        assert!(err.contains("sorryAx"), "{err}");

        let fast = ReplayPolicy {
            paranoid: false,
            ..PARANOID
        };
        assert!(evidence(&[LEAN_DEFAULT]).validate(fast).is_ok());
        assert!(evidence(&[LEAN_DEFAULT]).validate(PARANOID).is_err());
        assert!(evidence(&[]).validate(fast).is_err());
    }

    #[test]
    fn replay_cache_never_serves_or_stores_incomplete_evidence() {
        let cache = crate::lang::cache::MemoryCache::new();
        let key = replay_key(1, "bb", PARANOID);
        let runs = std::cell::Cell::new(0);
        let complete = evidence(&PARANOID_CHECKERS);

        let partial = evidence(&[LEAN_DEFAULT]);
        assert!(replay(&cache, &key, PARANOID, &runs, &partial).is_err());
        assert_eq!(runs.get(), 1);
        assert_eq!(cache.blob_count(), 0, "rejected evidence is not stored");

        store_outcome_record(&cache, &key, &partial);
        let (served, kernels) = replay(&cache, &key, PARANOID, &runs, &complete).unwrap();
        assert_eq!(runs.get(), 2, "a record without all six checkers is a miss");
        assert_eq!(served, complete);
        assert_eq!(kernels.len(), PARANOID_CHECKERS.len());

        let mut unsandboxed = complete.clone();
        unsandboxed.sandboxed = false;
        store_outcome_record(&cache, &key, &unsandboxed);
        replay(&cache, &key, PARANOID, &runs, &complete).unwrap();
        assert_eq!(runs.get(), 3, "an unsandboxed record is a miss");

        replay(&cache, &key, PARANOID, &runs, &complete).unwrap();
        assert_eq!(runs.get(), 3, "the replacement record is served");
    }

    #[test]
    fn kernel_command_matches_the_lake_sandbox() {
        let sandbox = Sandbox {
            env: PathBuf::from("/usr/bin/env"),
            bwrap: PathBuf::from("/usr/bin/bwrap"),
        };
        let mut context = KernelContext {
            dir: Path::new("/pkg"),
            export: Path::new("/tmp/export.ndjson"),
            bin: Path::new("/toolchain/bin"),
            sandbox: Some(&sandbox),
            cwd: PathBuf::from("/tmp"),
            threads: Some(OsString::from("8")),
        };
        let text = |argv: Vec<OsString>| -> Vec<String> {
            argv.iter()
                .map(|arg| arg.to_string_lossy().into_owned())
                .collect()
        };

        let lean4lean = &BUNDLED_KERNELS[1];
        assert_eq!(lean4lean.name, "lean4lean");
        let argv = text(kernel_command(lean4lean, &context, None));
        let joined = argv.join(" ");
        assert!(
            joined.starts_with("/usr/bin/env -i /usr/bin/bwrap --ro-bind / / --tmpfs /home "),
            "{joined}"
        );
        for needle in [
            "--tmpfs /tmp --dir /tmp/home",
            "--clearenv --tmpfs /run --tmpfs /var",
            "--ro-bind /tmp/export.ndjson /tmp/export.ndjson",
            "--ro-bind /toolchain/bin/lean4lean /toolchain/bin/lean4lean",
            "--ro-bind /toolchain /toolchain",
            "--setenv LEAN_NUM_THREADS 8",
            "--setenv LEAN_ABORT_ON_PANIC 1",
            "--setenv HOME /tmp/home --unshare-all --die-with-parent --new-session --chdir /tmp",
        ] {
            assert!(joined.contains(needle), "{needle}: {joined}");
        }
        assert!(!joined.contains("--bind "), "no writable path: {joined}");
        assert!(!joined.contains("--share-net"), "no network: {joined}");
        assert!(
            joined.ends_with(" -- /toolchain/bin/lean4lean --import /tmp/export.ndjson"),
            "{joined}"
        );

        let nanoda = &BUNDLED_KERNELS[2];
        assert_eq!(nanoda.name, "nanoda");
        let config = Path::new("/tmp/config.json");
        let joined = text(kernel_command(nanoda, &context, Some(config))).join(" ");
        assert!(
            joined.contains("--ro-bind /tmp/config.json /tmp/config.json"),
            "{joined}"
        );
        assert!(
            joined.ends_with(" -- /toolchain/bin/nanoda_bin /tmp/config.json"),
            "{joined}"
        );

        context.sandbox = None;
        let paranoid = &BUNDLED_KERNELS[0];
        assert_eq!(
            text(kernel_command(paranoid, &context, None)),
            [
                "/toolchain/bin/leanchecker-paranoid",
                "--silent",
                "--from-export",
                "/tmp/export.ndjson"
            ]
        );
    }

    #[test]
    fn kernel_config_names_the_export_and_the_permitted_axioms() {
        let file = kernel_config(Path::new("/tmp/export.ndjson")).unwrap();
        let config: serde_json::Value =
            serde_json::from_slice(&fs::read(file.path()).unwrap()).unwrap();
        assert_eq!(
            config,
            serde_json::json!({
                "use_stdin": false,
                "export_file_path": "/tmp/export.ndjson",
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": false,
                "num_threads": 4,
                "nat_extension": true,
                "string_extension": true,
            })
        );
    }

    #[test]
    fn run_bounded_keeps_job_order_within_the_worker_bound() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let active = AtomicUsize::new(0);
        let peak = AtomicUsize::new(0);
        let results = run_bounded((0..24_usize).collect(), 3, |job| {
            let now = active.fetch_add(1, Ordering::SeqCst) + 1;
            peak.fetch_max(now, Ordering::SeqCst);
            std::thread::sleep(std::time::Duration::from_millis(2));
            active.fetch_sub(1, Ordering::SeqCst);
            job * 2
        })
        .unwrap();
        assert_eq!(results, (0..24_usize).map(|job| job * 2).collect::<Vec<_>>());
        let peak = peak.load(Ordering::SeqCst);
        assert!((1..=3).contains(&peak), "{peak}");
        assert!(run_bounded(Vec::<usize>::new(), 3, |job| job).unwrap().is_empty());
        assert!(run_bounded(vec![0_usize, 1], 2, |job| assert_eq!(job, 0)).is_err());
    }

    #[test]
    fn char_literal_after_identifier_char_cannot_open_a_phantom_string() {
        for lead in [
            "have h : Char := id '\"'",
            "have h : Char := id 'q'",
            "have h : Char := (fun _ => 'x') λ'\"'",
            "def c : Char := λ'\"'",
            "def c := [Π'\"', 'x']",
            "def c := x.'\"'",
            "def c := (1'\"')",
            "def c := 0x1f'\"'",
            "def c := ∀'\"'",
        ] {
            let src = format!(
                "theorem t : True := by\n  {lead}\n  trivial\n#eval (IO.FS.writeFile \"PWNED\" \"x\" : IO Unit)\ndef tail : String := \"\\n\"\n"
            );
            let lint = super::super::v2::lint_v2_prover_source("Toy/Proofs.lean", &src);
            assert!(
                lint.iter().any(|v| v.contains("banned `#eval`")),
                "{lead:?} hides #eval: {lint:?}"
            );
        }
    }

    #[test]
    fn lean_code_lexes_primes_and_char_literals_like_lean() {
        assert_eq!(lean_code("h' 'a' x", false), "h'   x");
        assert_eq!(lean_code("x'\"'#eval\"", false), "x' ");
        assert_eq!(lean_code("λ'\"' #eval", false), "λ  #eval");
        assert_eq!(lean_code("f x'' '\\'' y", false), "f x''   y");
        assert_eq!(lean_code("f '\\\\' '\\x41' '\\u0041' '\\n' y", false), "f         y");
        assert_eq!(lean_code("«a'b»'\"' #eval", false), "a'b  #eval");
        assert_eq!(lean_code("2x'\"'#eval\"", false), "2x' ");
        assert_eq!(lean_code("1e5'\"' #eval", false), "1e5  #eval");
        assert_eq!(lean_code("α'\"' #eval\" x", false), "α'  x");
        assert_eq!(lean_code("x₁'\"' #eval\" x", false), "x₁'  x");
        assert_eq!(lean_code("xr\"a\" r\"b\" r#\"c\"#", false), "xr     ");
    }
}
