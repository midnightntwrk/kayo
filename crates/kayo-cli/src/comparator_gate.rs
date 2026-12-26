//! Lean v2 comparator gates for `kayo refine` and `kayo sign-off`.
//!
//! A gate is one of:
//!
//! - an emitted `kayo2lean v2` package (`comparator.json` next to `kayo-v2.toml`), judged by the
//!   trusted staging harness [`verify_refine_challenge`];
//! - a chain gate: a `lake comparator` configuration JSON (`challenge_module`,
//!   `solution_module`, `theorem_names`, `permitted_axioms`) run live inside the Lake `bwrap`
//!   sandbox, whose frozen 6-tuple is recomputed by the canonical [`compute_six_tuple`];
//! - a saved `lake comparator --json` receipt (a JSON object with a `report` field). A receipt
//!   is unauthenticated evidence and never yields an accepted run: its status is
//!   [`RECEIPT_STATUS`].
//!
//! A chain gate's refinement chain (`[[stage]]`, `[[sidecar]]`, `[[premise]]`) is read from
//! `kayo-chain.toml` next to the configuration.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use kayo_dsl::lang::backend::lean::audit::{
    ChainGateExports, KAYO_LEAN_NO_SANDBOX_ENV, PARANOID_CHECKERS, PERMITTED_AXIOMS, PremiseStatus,
    RefineVerdict, compute_six_tuple, export_chain_gate_digests, lake_tree_digests,
    sandbox_required, verify_refine_challenge,
};
use kayo_dsl::lang::backend::lean::v2::V2Manifest;
use kayo_dsl::lang::backend::lean::{ExportIndex, compute_export_digests};
use kayo_dsl::lang::cache::FrozenSixTuple;
use kayo_lang_verify::lang::funnel_v2::PackageSnapshot;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::CliError;
use crate::v2_pkg::b3;

/// Status of a replayed offline receipt: never accepted.
pub const RECEIPT_STATUS: &str = "unverified-receipt";

/// Comparator phases that must be present and `success` in every accepted run.
pub const MANDATORY_PHASES: [&str; 7] = [
    "resolve_dependencies",
    "build_challenge",
    "export_challenge",
    "export_solution",
    "build_solution",
    "compare_statements",
    "check_axioms",
];

/// One stage of a refinement chain.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChainStage {
    /// Stage index (0 is the root specification).
    pub id: u32,
    /// Lake package directory.
    #[serde(default)]
    pub package: String,
    /// Lean root namespace.
    pub root: String,
    /// Role of the stage.
    #[serde(default)]
    pub role: String,
}

/// A sidecar package discharging one premise.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChainSidecar {
    /// Lake package directory.
    #[serde(default)]
    pub package: String,
    /// Lean root namespace; its `thm_e2e_discharged` theorem must be accepted.
    pub root: String,
    /// Discharged premise.
    pub discharges: String,
}

/// A premise of the chain.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChainPremise {
    /// Premise name (a Lean `Prop` constant).
    pub name: String,
    /// Declared status (informational; the ledger recomputes it).
    #[serde(default)]
    pub status: String,
    /// Theorem whose statement is exactly the premise, required for a sidecar discharge.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof: Option<String>,
    /// How the premise enters the statements.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub form: Option<String>,
    /// Theorem witnessing that the premise is satisfiable (informational).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<String>,
}

/// Machine-readable refinement chain of a gate.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChainSpec {
    /// Stages in id order.
    #[serde(default)]
    pub stage: Vec<ChainStage>,
    /// Sidecars.
    #[serde(default)]
    pub sidecar: Vec<ChainSidecar>,
    /// Premises.
    #[serde(default)]
    pub premise: Vec<ChainPremise>,
}

impl ChainSpec {
    /// Theorem whose acceptance discharges `sidecar`.
    #[must_use]
    pub fn discharge_theorem(sidecar: &ChainSidecar) -> String {
        format!("{}.thm_e2e_discharged", sidecar.root)
    }

    /// Sorts stages by id and rejects duplicate stage ids, premises, or sidecar targets.
    fn normalize(mut self, origin: &str) -> Result<Self, CliError> {
        self.stage.sort_by_key(|s| s.id);
        if self.stage.windows(2).any(|w| w[0].id == w[1].id) {
            return Err(other(format!("{origin}: duplicate [[stage]] id")));
        }
        let mut names = BTreeSet::new();
        if self.premise.iter().any(|p| !names.insert(p.name.as_str())) {
            return Err(other(format!("{origin}: duplicate [[premise]] name")));
        }
        let mut targets = BTreeSet::new();
        if self.sidecar.iter().any(|s| !targets.insert(s.discharges.as_str())) {
            return Err(other(format!("{origin}: two [[sidecar]]s discharge one premise")));
        }
        Ok(self)
    }
}

/// Hex rendering of a [`FrozenSixTuple`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SixView {
    /// Statement digest.
    pub stmt_digest: String,
    /// `subject_bound(Impl)`.
    pub subject_bound_impl: String,
    /// `subject_bound(Spec)`.
    pub subject_bound_spec: String,
    /// Toolchain identity.
    pub toolchain_id: String,
    /// Comparator configuration digest.
    pub comparator_cfg_digest: String,
    /// Dependency manifest digest.
    pub dep_manifest_digest: String,
    /// Digest of the whole tuple.
    pub digest: String,
}

impl From<&FrozenSixTuple> for SixView {
    fn from(six: &FrozenSixTuple) -> Self {
        Self {
            stmt_digest: b3(&six.stmt_digest),
            subject_bound_impl: b3(&six.subject_bound_impl),
            subject_bound_spec: b3(&six.subject_bound_spec),
            toolchain_id: b3(&six.toolchain_id),
            comparator_cfg_digest: b3(&six.comparator_cfg_digest),
            dep_manifest_digest: b3(&six.dep_manifest_digest),
            digest: b3(&six.digest()),
        }
    }
}

/// Verdict of one comparator gate.
#[derive(Clone, Debug, Serialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent judgement facts recorded verbatim in the ledger"
)]
pub struct ComparatorRun {
    /// Configuration (or receipt) file name.
    pub config: String,
    /// `live` (chain gate run now), `harness` (v2 package judged by the trusted staging
    /// harness), or `receipt` (saved `--json` report, never accepted).
    pub mode: &'static str,
    /// `accepted`, `rejected`, or [`RECEIPT_STATUS`].
    pub status: &'static str,
    /// Challenge module.
    pub challenge_module: String,
    /// Solution module.
    pub solution_module: String,
    /// Checked theorems in configuration order.
    pub theorem_names: Vec<String>,
    /// Permitted axioms.
    pub permitted_axioms: Vec<String>,
    /// Top-level Lake judgement.
    pub judgement: String,
    /// Whether the gate is accepted: a live run whose judgement, mandatory phases, kernels
    /// (all 6 when paranoid), axioms, sandbox, and 6-tuple all check.
    pub accepted: bool,
    /// Whether Lake ran inside its `bwrap` sandbox (`false` for receipts, which cannot prove it).
    pub sandboxed: bool,
    /// Whether the sandbox policy was in force (`KAYO_LEAN_NO_SANDBOX` unset).
    pub sandbox_required: bool,
    /// Whether all 6 kernels were required (strictly the `--paranoid` flag).
    pub paranoid: bool,
    /// Kernel name to judgement.
    pub kernels: BTreeMap<String, String>,
    /// Kernels that returned `success`, sorted.
    pub kernels_passed: Vec<String>,
    /// `<passed>/<total>` kernel score.
    pub kernel_score: String,
    /// Comparator phase name to judgement.
    pub phases: BTreeMap<String, String>,
    /// Reasons the gate is not accepted.
    pub problems: Vec<String>,
    /// Non-fatal findings (for example a sidecar discharge that does not check).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    /// Lean toolchain pin of the gate.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_toolchain: Option<String>,
    /// Recomputed frozen 6-tuple (live and harness runs only).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub six_tuple: Option<SixView>,
    /// Per-theorem statement digests of the solution (chain gates only).
    pub theorem_stmt_digests: BTreeMap<String, String>,
    /// Per-theorem statement digests of the frozen challenge (chain gates only).
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub frozen_stmt_digests: BTreeMap<String, String>,
    /// Chain premises whose sidecar discharge passed the statement checks.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub verified_discharges: BTreeSet<String>,
    /// Refinement chain of the gate.
    pub chain: ChainSpec,
    /// Raw 6-tuple.
    #[serde(skip)]
    pub six: Option<FrozenSixTuple>,
    /// Frozen `kayo-v2.toml` of a v2 package gate.
    #[serde(skip)]
    pub manifest: Option<V2Manifest>,
    /// Sidecar premise statuses reported by the trusted harness (v2 package gates).
    #[serde(skip)]
    pub harness_premises: BTreeMap<String, PremiseStatus>,
    /// Verified harness verdict retained for single-pass `Q7` checks.
    #[serde(skip)]
    pub harness_verdict: Option<RefineVerdict>,
    /// Package snapshot captured before/verified unchanged after `verify_refine_challenge`.
    #[serde(skip)]
    pub harness_snapshot: Option<PackageSnapshot>,
    /// Gate directory.
    #[serde(skip)]
    pub dir: PathBuf,
}

impl ComparatorRun {
    /// Whether `theorem` was accepted in this run.
    #[must_use]
    pub fn accepted_theorem(&self, theorem: &str) -> bool {
        self.accepted && self.theorem_names.iter().any(|t| t == theorem)
    }

    /// Whether this run is trusted for a CRDT sign-off: accepted, sandboxed under the sandbox
    /// policy, and judged by all 6 paranoid kernels.
    #[must_use]
    pub fn signable(&self) -> bool {
        let passed: BTreeSet<&str> = self.kernels_passed.iter().map(String::as_str).collect();
        self.accepted
            && self.mode != "receipt"
            && self.sandboxed
            && self.sandbox_required
            && self.paranoid
            && PARANOID_CHECKERS.iter().all(|k| passed.contains(k))
            && self.six.is_some()
    }

    fn reject(&mut self, problem: String) {
        self.problems.push(problem);
        self.accepted = false;
        if self.status == "accepted" {
            self.status = "rejected";
        }
    }
}

fn other(detail: impl Into<String>) -> CliError {
    CliError::InvalidArgument(detail.into())
}

/// Why a Lean judgement made with `sandboxed` cannot be trusted, if it cannot. The same rule
/// applies to `--verify-lean`, `--comparator`, and `sign-off`: the sandbox policy must be in
/// force and Lake must report that it ran inside `bwrap`.
#[must_use]
pub fn sandbox_problem(sandboxed: bool) -> Option<String> {
    if !sandbox_required() {
        Some(format!(
            "{KAYO_LEAN_NO_SANDBOX_ENV} disables the Lean sandbox; the judgement is untrusted"
        ))
    } else if !sandboxed {
        Some("Lake did not run inside its bwrap sandbox".to_owned())
    } else {
        None
    }
}

/// Replaces absolute paths of `dir`, the current directory, and `$HOME` in tool output.
#[must_use]
pub fn scrub_paths(text: &str, dir: &Path) -> String {
    let mut out = text.to_owned();
    let mut prefixes: Vec<(String, &str)> = Vec::new();
    if let Ok(abs) = fs::canonicalize(dir) {
        prefixes.push((abs.display().to_string(), "<gate>"));
    }
    if dir.is_absolute() {
        prefixes.push((dir.display().to_string(), "<gate>"));
    }
    if let Ok(cwd) = std::env::current_dir() {
        prefixes.push((cwd.display().to_string(), "."));
    }
    if let Some(home) = kayo_process::env_config::home_dir() {
        prefixes.push((PathBuf::from(home).display().to_string(), "~"));
    }
    prefixes.sort_by_key(|(p, _)| std::cmp::Reverse(p.len()));
    for (prefix, with) in prefixes {
        if prefix.len() > 1 {
            out = out.replace(&prefix, with);
        }
    }
    out
}

fn str_field<'a>(v: &'a Value, key: &str) -> Option<&'a str> {
    v.get(key).and_then(Value::as_str)
}

fn string_list(v: Option<&Value>) -> Vec<String> {
    v.and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|x| x.as_str().map(str::to_owned))
        .collect()
}

fn read_chain(dir: &Path) -> Result<ChainSpec, CliError> {
    let text = match fs::read_to_string(dir.join("kayo-chain.toml")) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(ChainSpec::default()),
        Err(e) => return Err(e.into()),
    };
    let chain: ChainSpec =
        toml::from_str(&text).map_err(|e| other(format!("kayo-chain.toml: {e}")))?;
    chain.normalize("kayo-chain.toml")
}

fn lake(dir: &Path) -> kayo_process::ProcessSpec {
    kayo_process::ProcessSpec::new("lake")
        .current_dir(dir)
        .timeout(Duration::from_secs(900))
}

/// Runs (or replays) the gate at `path`. `paranoid` is strictly the `--paranoid` flag.
///
/// # Errors
/// Returns [`CliError`] when the file cannot be read, is not a comparator configuration or
/// receipt, or `lake` cannot be started. A comparator rejection is reported in
/// [`ComparatorRun::problems`], never as an error.
pub fn run_gate(path: &Path, paranoid: bool) -> Result<Box<ComparatorRun>, CliError> {
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("comparator.json")
        .to_owned();
    let input: Value = serde_json::from_slice(&fs::read(path)?)?;
    let lean_toolchain = fs::read_to_string(dir.join("lean-toolchain"))
        .ok()
        .map(|s| s.trim().to_owned());
    if input.get("report").is_some() {
        let chain = read_chain(dir)?;
        let mut run = parse_receipt(&input, &file_name, "receipt", chain, lean_toolchain, dir)?;
        run.paranoid = paranoid;
        run.sandboxed = false;
        run.problems.push(
            "offline receipt is unauthenticated evidence; re-run the gate live".to_owned(),
        );
        finish(&mut run);
        return Ok(run);
    }
    if dir.join("kayo-v2.toml").is_file() {
        return run_v2_gate(dir, &file_name, paranoid, lean_toolchain);
    }
    let chain = read_chain(dir)?;
    run_chain_gate(dir, &file_name, &input, paranoid, chain, lean_toolchain)
}

fn empty_run(
    file_name: &str,
    mode: &'static str,
    chain: ChainSpec,
    lean_toolchain: Option<String>,
    dir: &Path,
) -> Box<ComparatorRun> {
    Box::new(ComparatorRun {
        config: file_name.to_owned(),
        mode,
        status: "rejected",
        challenge_module: String::new(),
        solution_module: String::new(),
        theorem_names: Vec::new(),
        permitted_axioms: Vec::new(),
        judgement: "missing".to_owned(),
        accepted: false,
        sandboxed: false,
        sandbox_required: sandbox_required(),
        paranoid: false,
        kernels: BTreeMap::new(),
        kernels_passed: Vec::new(),
        kernel_score: String::new(),
        phases: BTreeMap::new(),
        problems: Vec::new(),
        notes: Vec::new(),
        lean_toolchain,
        six_tuple: None,
        theorem_stmt_digests: BTreeMap::new(),
        frozen_stmt_digests: BTreeMap::new(),
        verified_discharges: BTreeSet::new(),
        chain,
        six: None,
        manifest: None,
        harness_premises: BTreeMap::new(),
        harness_verdict: None,
        harness_snapshot: None,
        dir: dir.to_path_buf(),
    })
}

/// Reads and validates the frozen `kayo-v2.toml` of a v2 package gate.
///
/// # Errors
/// Returns [`CliError`] for an unreadable or malformed manifest.
pub fn read_v2_manifest(dir: &Path) -> Result<V2Manifest, CliError> {
    let text = fs::read_to_string(dir.join("kayo-v2.toml"))?;
    toml::from_str(&text).map_err(|e| other(format!("kayo-v2.toml: {e}")))
}

/// Judges a `kayo2lean v2` package gate with the trusted staging harness.
fn run_v2_gate(
    dir: &Path,
    file_name: &str,
    paranoid: bool,
    lean_toolchain: Option<String>,
) -> Result<Box<ComparatorRun>, CliError> {
    if file_name != "comparator.json" {
        return Err(other(format!(
            "a kayo2lean v2 package gate is its `comparator.json`, not `{file_name}`"
        )));
    }
    let manifest = read_v2_manifest(dir)?;
    let mut run = empty_run(file_name, "harness", ChainSpec::default(), lean_toolchain, dir);
    run.paranoid = paranoid;
    run.challenge_module.clone_from(&manifest.challenge_module);
    run.solution_module.clone_from(&manifest.solution_module);
    run.theorem_names.clone_from(&manifest.theorems);
    run.permitted_axioms = PERMITTED_AXIOMS.iter().map(|s| (*s).to_owned()).collect();
    let before = PackageSnapshot::capture(dir).ok();
    match verify_refine_challenge(dir, paranoid, None) {
        Ok(v) => {
            let unchanged = before.as_ref().and_then(|snap| {
                let after = PackageSnapshot::capture(dir).ok()?;
                if let Some(changed) = snap.changed_files(&after).first() {
                    Some(Err(changed.path.clone()))
                } else {
                    Some(Ok(after))
                }
            });
            match unchanged {
                Some(Err(path)) => run.problems.push(format!(
                    "trusted harness: `{path}` changed while the trusted harness judged the package"
                )),
                Some(Ok(after)) => {
                    run.judgement.clone_from(&v.summary.judgement);
                    run.sandboxed = v.summary.sandboxed;
                    for k in &v.summary.kernels {
                        run.kernels.insert(k.clone(), "success".to_owned());
                    }
                    for phase in MANDATORY_PHASES {
                        run.phases.insert(phase.to_owned(), "success".to_owned());
                    }
                    run.six_tuple = Some(SixView::from(&v.six));
                    run.six = Some(v.six);
                    run.harness_premises.clone_from(&v.premises);
                    run.harness_verdict = Some(v);
                    run.harness_snapshot = Some(after);
                }
                None => {
                    run.judgement.clone_from(&v.summary.judgement);
                    run.sandboxed = v.summary.sandboxed;
                    for k in &v.summary.kernels {
                        run.kernels.insert(k.clone(), "success".to_owned());
                    }
                    for phase in MANDATORY_PHASES {
                        run.phases.insert(phase.to_owned(), "success".to_owned());
                    }
                    run.six_tuple = Some(SixView::from(&v.six));
                    run.six = Some(v.six);
                    run.harness_premises.clone_from(&v.premises);
                    run.harness_verdict = Some(v);
                }
            }
        }
        Err(e) => run
            .problems
            .push(format!("trusted harness: {}", scrub_paths(&e.to_string(), dir))),
    }
    run.manifest = Some(manifest);
    finish(&mut run);
    Ok(run)
}

fn run_chain_gate(
    dir: &Path,
    file_name: &str,
    input: &Value,
    paranoid: bool,
    chain: ChainSpec,
    lean_toolchain: Option<String>,
) -> Result<Box<ComparatorRun>, CliError> {
    let challenge = str_field(input, "challenge_module")
        .ok_or_else(|| other(format!("{file_name}: missing challenge_module")))?
        .to_owned();
    let solution = str_field(input, "solution_module")
        .ok_or_else(|| other(format!("{file_name}: missing solution_module")))?
        .to_owned();
    let theorems = string_list(input.get("theorem_names"));
    if theorems.is_empty() {
        return Err(other(format!("{file_name}: empty theorem_names")));
    }
    for required in ["lean-toolchain", "lake-manifest.json"] {
        if !dir.join(required).is_file() {
            return Err(CliError::PolicyViolation(format!(
                "{file_name}: gate lacks `{required}`; the frozen 6-tuple cannot be computed"
            )));
        }
    }
    let lake_snapshot = || {
        lake_tree_digests(dir).map_err(|e| {
            CliError::PolicyViolation(format!(
                "{file_name}: cannot digest the gate's .lake: {}",
                scrub_paths(&e.to_string(), dir)
            ))
        })
    };
    let lake_config = ChainGateExports::lake_config_digest(dir).map_err(|e| {
        CliError::PolicyViolation(format!(
            "{file_name}: {}",
            scrub_paths(&e.to_string(), dir)
        ))
    })?;
    let lake_before = lake_snapshot()?;
    let mut spec = lake(dir).args(["comparator", "--config", file_name]);
    if paranoid {
        spec = spec.arg("--paranoid");
    }
    if !sandbox_required() {
        spec = spec.arg("--inadvisably-no-sandbox");
    }
    let out = spec
        .arg("--json")
        .run()
        .map_err(|e| other(format!("lake comparator: {e}")))?;
    let judged = LakeJudged {
        before: lake_before,
        after: lake_snapshot()?,
        lake_config,
    };
    let receipt: Value = serde_json::from_slice(&out.stdout).map_err(|e| {
        other(format!(
            "lake comparator produced no JSON receipt ({}): {e}\n{}",
            out.status,
            scrub_paths(&out.stderr_lossy(), dir)
        ))
    })?;
    let mut run = parse_receipt(&receipt, file_name, "live", chain, lean_toolchain, dir)?;
    run.paranoid = paranoid;
    if !out.success() {
        run.problems
            .push(format!("lake comparator exited with {}", out.status));
    }
    if run.theorem_names != theorems
        || run.challenge_module != challenge
        || run.solution_module != solution
    {
        run.problems
            .push("lake comparator echoed a different configuration".to_owned());
    }
    finish(&mut run);
    if !run.accepted {
        return Ok(run);
    }
    match chain_six_tuple(dir, &run, &judged) {
        Ok(six) => {
            run.six_tuple = Some(SixView::from(&six.six));
            run.six = Some(six.six);
            run.theorem_stmt_digests = six.solution;
            run.frozen_stmt_digests = six.frozen;
            run.verified_discharges = six.discharges;
            run.notes = six.problems;
        }
        Err(err) => run.reject(format!("6-tuple: {}", scrub_paths(&err.to_string(), dir))),
    }
    Ok(run)
}

fn parse_receipt(
    receipt: &Value,
    file_name: &str,
    mode: &'static str,
    chain: ChainSpec,
    lean_toolchain: Option<String>,
    dir: &Path,
) -> Result<Box<ComparatorRun>, CliError> {
    let report = receipt
        .get("report")
        .ok_or_else(|| other(format!("{file_name}: receipt has no report")))?;
    let config = report.get("config").unwrap_or(&Value::Null);
    let mut run = empty_run(file_name, mode, chain, lean_toolchain, dir);
    if let Some(map) = report.get("kernel_reports").and_then(Value::as_object) {
        for (name, k) in map {
            run.kernels.insert(
                name.clone(),
                str_field(k, "judgement").unwrap_or("missing").to_owned(),
            );
        }
    }
    if let Some(map) = report.as_object() {
        for (name, v) in map {
            if let Some(j) = str_field(v, "judgement") {
                run.phases.insert(name.clone(), j.to_owned());
            }
        }
    }
    str_field(config, "challenge_module")
        .unwrap_or_default()
        .clone_into(&mut run.challenge_module);
    str_field(config, "solution_module")
        .unwrap_or_default()
        .clone_into(&mut run.solution_module);
    run.theorem_names = string_list(config.get("theorem_names"));
    run.permitted_axioms = string_list(config.get("permitted_axioms"));
    str_field(receipt, "judgement")
        .unwrap_or("missing")
        .clone_into(&mut run.judgement);
    run.sandboxed = receipt
        .get("sandboxed")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    Ok(run)
}

fn finish(run: &mut ComparatorRun) {
    run.kernels_passed = run
        .kernels
        .iter()
        .filter(|(_, j)| *j == "success")
        .map(|(k, _)| k.clone())
        .collect();
    run.kernel_score = format!("{}/{}", run.kernels_passed.len(), run.kernels.len());
    if run.judgement != "accepted" {
        run.problems
            .push(format!("comparator judgement `{}`", run.judgement));
    }
    for (name, j) in &run.kernels {
        if j != "success" {
            run.problems.push(format!("kernel `{name}` judged `{j}`"));
        }
    }
    for phase in MANDATORY_PHASES {
        match run.phases.get(phase).map(String::as_str) {
            Some("success") => {}
            Some(j) => run.problems.push(format!("phase `{phase}` judged `{j}`")),
            None => run
                .problems
                .push(format!("mandatory phase `{phase}` is missing")),
        }
    }
    for (name, j) in &run.phases {
        if name != "kernel_reports" && !MANDATORY_PHASES.contains(&name.as_str()) && j != "success"
        {
            run.problems.push(format!("phase `{name}` judged `{j}`"));
        }
    }
    if run.paranoid {
        let passed: BTreeSet<&str> = run.kernels_passed.iter().map(String::as_str).collect();
        for k in PARANOID_CHECKERS {
            if !passed.contains(k) {
                run.problems.push(format!("paranoid kernel `{k}` missing"));
            }
        }
    } else if run.kernels_passed.is_empty() {
        run.problems.push("no kernel accepted the solution".to_owned());
    }
    if run.permitted_axioms != PERMITTED_AXIOMS {
        run.problems.push(format!(
            "permitted axioms {:?} differ from {PERMITTED_AXIOMS:?}",
            run.permitted_axioms
        ));
    }
    if run.theorem_names.is_empty() {
        run.problems.push("receipt names no theorems".to_owned());
    }
    if run.mode != "receipt"
        && let Some(p) = sandbox_problem(run.sandboxed)
    {
        run.problems.push(p);
    }
    run.accepted = run.mode != "receipt" && run.problems.is_empty();
    run.status = if run.mode == "receipt" {
        RECEIPT_STATUS
    } else if run.accepted {
        "accepted"
    } else {
        "rejected"
    };
}

/// Manifest of a chain gate: `subject_bound(Spec)` covers the theorems of the stage-0 root
/// namespace and `subject_bound(Impl)` every other theorem (both fall back to all theorems when
/// the chain does not split them).
fn chain_manifest(run: &ComparatorRun) -> V2Manifest {
    let theorems = &run.theorem_names;
    let (spec, imp): (Vec<String>, Vec<String>) = match run.chain.stage.first() {
        Some(root) => theorems
            .iter()
            .cloned()
            .partition(|t| t.starts_with(&format!("{}.", root.root))),
        None => (Vec::new(), Vec::new()),
    };
    let split = !spec.is_empty() && !imp.is_empty();
    V2Manifest {
        package: run
            .solution_module
            .split('.')
            .next()
            .unwrap_or_default()
            .to_owned(),
        challenge_module: run.challenge_module.clone(),
        solution_module: run.solution_module.clone(),
        theorems: theorems.clone(),
        spec_roots: if split { spec } else { Vec::new() },
        impl_roots: if split { imp } else { Vec::new() },
        ..V2Manifest::default()
    }
}

/// Digests of the gate's `.lake` ([`lake_tree_digests`]) before and right after
/// `lake comparator` ran, and the [`ChainGateExports::lake_config_digest`] checked before it
/// ran.
struct LakeJudged {
    before: BTreeMap<String, String>,
    after: BTreeMap<String, String>,
    lake_config: kayo_cas_core::ContentDigest,
}

impl LakeJudged {
    /// Why the `.lake` the statement export read (`exported`) is not the one `lake comparator`
    /// judged: a file changed between the comparator and the export, or the comparator
    /// rewrote or removed an artifact that existed before it ran.
    fn drift(&self, exported: &BTreeMap<String, String>) -> Option<String> {
        let changed = |a: &BTreeMap<String, String>, b: &BTreeMap<String, String>| {
            a.iter()
                .find(|(k, v)| b.get(*k) != Some(*v))
                .or_else(|| b.iter().find(|(k, _)| !a.contains_key(*k)))
                .map(|(k, _)| k.clone())
        };
        if let Some(path) = changed(&self.after, exported) {
            return Some(format!(
                "the gate's .lake changed between lake comparator and the statement export (`{path}`)"
            ));
        }
        self.before
            .iter()
            .find(|(k, v)| self.after.get(*k) != Some(*v))
            .map(|(k, _)| {
                format!("lake comparator rewrote or removed the pre-existing .lake artifact `{k}`")
            })
    }
}

struct ChainSix {
    six: FrozenSixTuple,
    solution: BTreeMap<String, String>,
    frozen: BTreeMap<String, String>,
    discharges: BTreeSet<String>,
    problems: Vec<String>,
}

/// Canonical 6-tuple of a chain gate ([`compute_six_tuple`]) plus the per-theorem statement
/// digests of the solution and of the frozen challenge, and the sidecar discharges whose
/// statements check: the discharge theorem and the premise's `proof` theorem are accepted with
/// their frozen statements, and the exported type of `proof` is structurally the premise
/// ([`premise_statement_problem`]). Both statement exports run through the read-only `bwrap`
/// profile of [`export_chain_gate_digests`], and must read exactly the `.lake` that
/// `lake comparator` judged ([`LakeJudged::drift`]).
fn chain_six_tuple(
    dir: &Path,
    run: &ComparatorRun,
    judged: &LakeJudged,
) -> Result<ChainSix, CliError> {
    let lang = |e: kayo_dsl::lang::LangError| other(e.to_string());
    let manifest = chain_manifest(run);
    let theorems = &run.theorem_names;
    let premises: Vec<String> = run
        .chain
        .sidecar
        .iter()
        .map(|s| s.discharges.clone())
        .collect();
    let mut roots = theorems.clone();
    roots.extend(premises.iter().cloned());
    let exports = export_chain_gate_digests(
        dir,
        &run.solution_module,
        &roots,
        &run.challenge_module,
        theorems,
    )
    .map_err(|e| other(format!("sandboxed leanexport: {e}")))?;
    if let Some(p) = sandbox_problem(exports.sandboxed) {
        return Err(other(format!("chain-gate statement export: {p}")));
    }
    if let Some(why) = judged.drift(&exports.artifacts) {
        return Err(CliError::PolicyViolation(why));
    }
    if exports.dep_manifest_digest != judged.lake_config {
        return Err(CliError::PolicyViolation(
            "the gate's lakefile or lake-manifest.json changed between lake comparator and the statement export".to_owned(),
        ));
    }
    let solution = exports.solution;
    let mut six = compute_six_tuple(dir, &manifest, &solution, run.paranoid).map_err(lang)?;
    six.dep_manifest_digest = exports.dep_manifest_digest;
    let index = ExportIndex::parse(&solution).map_err(lang)?;
    let sol = index.digests(theorems, &[]).map_err(lang)?;
    let mut discharges = BTreeSet::new();
    let mut problems = Vec::new();
    let chal = compute_export_digests(&exports.challenge, theorems, &[]).map_err(lang)?;
    if chal.stmt_digest != six.stmt_digest || chal.stmt_digest != sol.stmt_digest {
        return Err(other(
            "challenge and solution statement digests differ (statement drift)",
        ));
    }
    let types = ExportTypes::parse(&solution);
    for sidecar in &run.chain.sidecar {
        let theorem = ChainSpec::discharge_theorem(sidecar);
        let premise = &sidecar.discharges;
        let proof = run
            .chain
            .premise
            .iter()
            .find(|p| &p.name == premise)
            .and_then(|p| p.proof.clone());
        let Some(proof) = proof else {
            problems.push(format!(
                "sidecar discharge of `{premise}` names no `proof` theorem; premise stays assumed"
            ));
            continue;
        };
        let frozen_ok = [&theorem, &proof].iter().all(|t| {
            sol.per_target.contains_key(*t) && sol.per_target.get(*t) == chal.per_target.get(*t)
        });
        if !frozen_ok {
            problems.push(format!(
                "sidecar discharge of `{premise}`: `{theorem}` or `{proof}` is not a frozen accepted theorem"
            ));
            continue;
        }
        let problem = match &types {
            Ok(types) => premise_statement_problem(types, &proof, premise),
            Err(e) => Some(e.clone()),
        };
        match problem {
            None => {
                discharges.insert(premise.clone());
            }
            Some(why) => problems.push(format!(
                "sidecar discharge of `{premise}`: the statement of `{proof}` is not the premise ({why})"
            )),
        }
    }
    let render = |m: &BTreeMap<String, kayo_cas_core::ContentDigest>| {
        m.iter().map(|(k, v)| (k.clone(), b3(v))).collect()
    };
    Ok(ChainSix {
        six,
        solution: render(&sol.per_target),
        frozen: render(&chal.per_target),
        discharges,
        problems,
    })
}

/// Component of a structural Lean name.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum NamePart {
    Str(String),
    Num(u64),
}

type LeanName = Vec<NamePart>;

/// Structural name of the dotted rendering `text` (`«…»` is one string component and an
/// all-digit component is numeric), as `leanexport` names are rendered.
fn parse_lean_name(text: &str) -> LeanName {
    let mut parts = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        let (part, tail) = if let Some(after) = rest.strip_prefix('«') {
            match after.find('»') {
                Some(end) => (
                    NamePart::Str(after[..end].to_owned()),
                    &after[end + '»'.len_utf8()..],
                ),
                None => (NamePart::Str(rest.to_owned()), ""),
            }
        } else {
            let end = rest.find('.').unwrap_or(rest.len());
            let seg = &rest[..end];
            let part = if !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_digit()) {
                seg.parse::<u64>()
                    .map_or_else(|_| NamePart::Str(seg.to_owned()), NamePart::Num)
            } else {
                NamePart::Str(seg.to_owned())
            };
            (part, &rest[end..])
        };
        parts.push(part);
        rest = tail.strip_prefix('.').unwrap_or(tail);
    }
    parts
}

/// Names, levels, expressions, and constant types of one `leanexport` NDJSON stream, enough to
/// compare statements structurally (binder names, binder info, and `mdata` are ignored).
struct ExportTypes {
    names: BTreeMap<u64, LeanName>,
    levels: BTreeMap<u64, Value>,
    exprs: BTreeMap<u64, Value>,
    /// Constant name to `(type expression, universe parameter count)`.
    consts: BTreeMap<LeanName, (u64, usize)>,
}

const DECL_KEYS: [&str; 6] = ["def", "thm", "opaque", "axiom", "quot", "inductive"];

fn u64_field(v: &Value, key: &str) -> Result<u64, String> {
    v.get(key)
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("leanexport record lacks numeric `{key}`"))
}

impl ExportTypes {
    fn parse(ndjson: &str) -> Result<Self, String> {
        let mut out = Self {
            names: BTreeMap::from([(0, Vec::new())]),
            levels: BTreeMap::new(),
            exprs: BTreeMap::new(),
            consts: BTreeMap::new(),
        };
        for line in ndjson.lines().filter(|l| !l.trim().is_empty()) {
            let v: Value = serde_json::from_str(line).map_err(|e| format!("leanexport: {e}"))?;
            if let Some(id) = v.get("in").and_then(Value::as_u64) {
                let (pre, part) = if let Some(s) = v.get("str") {
                    let seg = s
                        .get("str")
                        .and_then(Value::as_str)
                        .ok_or("malformed name record")?;
                    (u64_field(s, "pre")?, NamePart::Str(seg.to_owned()))
                } else if let Some(n) = v.get("num") {
                    (u64_field(n, "pre")?, NamePart::Num(u64_field(n, "i")?))
                } else {
                    return Err("malformed name record".to_owned());
                };
                let mut name = out.names.get(&pre).cloned().ok_or("unknown name prefix")?;
                name.push(part);
                out.names.insert(id, name);
            } else if let Some(id) = v.get("il").and_then(Value::as_u64) {
                out.levels.insert(id, v);
            } else if let Some(id) = v.get("ie").and_then(Value::as_u64) {
                out.exprs.insert(id, v);
            } else if let Some(key) = DECL_KEYS.iter().find(|k| v.get(**k).is_some()) {
                let body = &v[*key];
                let items: Vec<&Value> = if *key == "inductive" {
                    ["types", "ctors", "recs"]
                        .iter()
                        .flat_map(|f| body.get(*f).and_then(Value::as_array).into_iter().flatten())
                        .collect()
                } else {
                    vec![body]
                };
                let params = body
                    .get("levelParams")
                    .and_then(Value::as_array)
                    .map_or(0, Vec::len);
                for item in items {
                    let name = out
                        .names
                        .get(&u64_field(item, "name")?)
                        .cloned()
                        .ok_or("declaration with unknown name")?;
                    let ty = u64_field(item, "type")?;
                    if out.consts.insert(name, (ty, params)).is_some() {
                        return Err("leanexport declares a constant more than once".to_owned());
                    }
                }
            }
        }
        Ok(out)
    }

    /// Expression `id` with `mdata` wrappers removed.
    fn expr(&self, mut id: u64) -> Result<&Value, String> {
        loop {
            let v = self
                .exprs
                .get(&id)
                .ok_or_else(|| format!("unknown expression {id}"))?;
            match v.get("mdata") {
                Some(m) => id = u64_field(m, "expr")?,
                None => return Ok(v),
            }
        }
    }

    fn level_eq(&self, lhs: u64, rhs: u64) -> Result<bool, String> {
        if lhs == rhs {
            return Ok(true);
        }
        let (Some(left), Some(right)) = (self.levels.get(&lhs), self.levels.get(&rhs)) else {
            return Ok(false);
        };
        let shape = |v: &Value| -> Option<Vec<u64>> {
            if let Some(p) = v.get("succ").and_then(Value::as_u64) {
                return Some(vec![0, p]);
            }
            for (tag, key) in [(1, "max"), (2, "imax")] {
                if let Some(arr) = v.get(key).and_then(Value::as_array) {
                    let mut out = vec![tag];
                    out.extend(arr.iter().filter_map(Value::as_u64));
                    return Some(out);
                }
            }
            None
        };
        let param = |v: &Value| v.get("param").and_then(Value::as_u64);
        if let (Some(lp), Some(rp)) = (param(left), param(right)) {
            return Ok(self.names.contains_key(&lp) && self.names.get(&lp) == self.names.get(&rp));
        }
        match (shape(left), shape(right)) {
            (Some(ls), Some(rs)) if ls.len() == rs.len() && ls.first() == rs.first() => {
                for (li, ri) in ls.iter().zip(&rs).skip(1) {
                    if !self.level_eq(*li, *ri)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn name_of(&self, id: &Value) -> Option<&LeanName> {
        id.as_u64().and_then(|i| self.names.get(&i))
    }

    fn consts_eq(&self, left: &Value, right: &Value) -> Result<bool, String> {
        let (Some(ln), Some(rn)) = (
            left.get("name").and_then(|n| self.name_of(n)),
            right.get("name").and_then(|n| self.name_of(n)),
        ) else {
            return Ok(false);
        };
        let us = |c: &Value| {
            c.get("us")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default()
        };
        let (lus, rus) = (us(left), us(right));
        if ln != rn || lus.len() != rus.len() {
            return Ok(false);
        }
        for (lu, ru) in lus.iter().zip(&rus) {
            match (lu.as_u64(), ru.as_u64()) {
                (Some(lu), Some(ru)) if self.level_eq(lu, ru)? => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Structural equality of expressions `lhs` and `rhs`.
    fn expr_eq(&self, lhs: u64, rhs: u64) -> Result<bool, String> {
        let (left, right) = (self.expr(lhs)?, self.expr(rhs)?);
        let sub =
            |v: &Value, k: &str, f: &str| v.get(k).and_then(|o| o.get(f)).and_then(Value::as_u64);
        for k in ["bvar", "sort", "natVal", "strVal"] {
            if let Some(lv) = left.get(k) {
                return Ok(match (k, right.get(k)) {
                    ("sort", Some(rv)) => match (lv.as_u64(), rv.as_u64()) {
                        (Some(ll), Some(rl)) => self.level_eq(ll, rl)?,
                        _ => false,
                    },
                    (_, Some(rv)) => lv == rv,
                    _ => false,
                });
            }
        }
        if let Some(lc) = left.get("const") {
            return match right.get("const") {
                Some(rc) => self.consts_eq(lc, rc),
                None => Ok(false),
            };
        }
        for (k, fields) in [
            ("app", &["fn", "arg"][..]),
            ("lam", &["type", "body"][..]),
            ("forallE", &["type", "body"][..]),
            ("letE", &["type", "value", "body"][..]),
            ("proj", &["struct"][..]),
        ] {
            if left.get(k).is_none() {
                continue;
            }
            if right.get(k).is_none() {
                return Ok(false);
            }
            if k == "proj" {
                let tn = |v: &Value| {
                    v.get("proj")
                        .and_then(|p| p.get("typeName"))
                        .and_then(|n| self.name_of(n))
                        .cloned()
                };
                if tn(left).is_none()
                    || tn(left) != tn(right)
                    || sub(left, k, "idx") != sub(right, k, "idx")
                {
                    return Ok(false);
                }
            }
            for f in fields {
                match (sub(left, k, f), sub(right, k, f)) {
                    (Some(le), Some(re)) if self.expr_eq(le, re)? => {}
                    _ => return Ok(false),
                }
            }
            return Ok(true);
        }
        Err(format!("unsupported leanexport expression {left}"))
    }

    /// `(binder types, body)` of the leading `forallE` telescope of expression `id`.
    fn telescope(&self, mut id: u64, max: usize) -> Result<(Vec<u64>, u64), String> {
        let mut binders = Vec::new();
        while binders.len() < max {
            let v = self.expr(id)?;
            let Some(pi) = v.get("forallE") else { break };
            binders.push(u64_field(pi, "type")?);
            id = u64_field(pi, "body")?;
        }
        Ok((binders, id))
    }
}

/// Why the exported type of theorem `proof` is not structurally the premise `premise`, if it is
/// not. The premise must be a non-universe-polymorphic `Prop`-valued constant
/// `P : ∀ (x₁ : A₁) … (xₙ : Aₙ), Prop`, and the type of `proof` must be exactly
/// `∀ (x₁ : A₁) … (xₙ : Aₙ), P x₁ … xₙ` with the same binder types and no further hypothesis, so
/// `P → P`, `∀ _ : P, P`, or any other statement that merely mentions `P` is rejected.
fn premise_statement_problem(types: &ExportTypes, proof: &str, premise: &str) -> Option<String> {
    let check = || -> Result<Option<String>, String> {
        let premise_name = parse_lean_name(premise);
        let Some(&(p_ty, p_params)) = types.consts.get(&premise_name) else {
            return Ok(Some(format!("the export lacks premise `{premise}`")));
        };
        let Some(&(t_ty, _)) = types.consts.get(&parse_lean_name(proof)) else {
            return Ok(Some(format!("the export lacks theorem `{proof}`")));
        };
        if p_params != 0 {
            return Ok(Some(format!("premise `{premise}` is universe-polymorphic")));
        }
        let (binders, sort) = types.telescope(p_ty, usize::MAX)?;
        let is_prop = types.expr(sort)?.get("sort").and_then(Value::as_u64) == Some(0);
        if !is_prop {
            return Ok(Some(format!("premise `{premise}` is not a `Prop`")));
        }
        let (proof_binders, mut head) = types.telescope(t_ty, binders.len())?;
        if proof_binders.len() != binders.len() {
            return Ok(Some(format!(
                "`{proof}` has {} of the {} binders of `{premise}`",
                proof_binders.len(),
                binders.len()
            )));
        }
        for (i, (a, b)) in binders.iter().zip(&proof_binders).enumerate() {
            if !types.expr_eq(*a, *b)? {
                return Ok(Some(format!(
                    "binder {i} of `{proof}` differs from `{premise}`"
                )));
            }
        }
        for i in 0..binders.len() {
            let v = types.expr(head)?;
            let Some(app) = v.get("app") else {
                return Ok(Some(format!(
                    "`{proof}` does not conclude `{premise}` applied to its binders"
                )));
            };
            let arg = types.expr(u64_field(app, "arg")?)?;
            if arg.get("bvar").and_then(Value::as_u64) != Some(i as u64) {
                return Ok(Some(format!(
                    "argument {i} of `{premise}` in `{proof}` is not its binder"
                )));
            }
            head = u64_field(app, "fn")?;
        }
        let v = types.expr(head)?;
        let is_premise = v.get("const").is_some_and(|c| {
            c.get("name").and_then(|n| types.name_of(n)) == Some(&premise_name)
                && c.get("us")
                    .and_then(Value::as_array)
                    .is_none_or(Vec::is_empty)
        });
        Ok((!is_premise).then(|| {
            format!("the conclusion of `{proof}` is not exactly the constant `{premise}`")
        }))
    };
    check().unwrap_or_else(Some)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chain_gate_export_must_read_the_lake_the_comparator_judged() {
        let tree = |files: &[(&str, &str)]| -> BTreeMap<String, String> {
            files
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
                .collect()
        };
        let olean = ".lake/build/lib/lean/G/Solution.olean";
        let built = ".lake/build/lib/lean/G/Challenge.olean";
        let judged = LakeJudged {
            before: tree(&[(olean, "a")]),
            after: tree(&[(olean, "a"), (built, "b")]),
            lake_config: FrozenSixTuple::dep_manifest_digest(b"cfg"),
        };
        assert_eq!(judged.drift(&judged.after.clone()), None);
        for exported in [
            tree(&[(olean, "x"), (built, "b")]),
            tree(&[(olean, "a")]),
            tree(&[(olean, "a"), (built, "b"), (".lake/build/evil.olean", "c")]),
        ] {
            let why = judged.drift(&exported).expect("drift after the comparator");
            assert!(why.contains("between lake comparator and the statement export"), "{why}");
        }
        let rewritten = LakeJudged {
            before: tree(&[(olean, "a")]),
            after: tree(&[(olean, "z")]),
            lake_config: FrozenSixTuple::dep_manifest_digest(b"cfg"),
        };
        let why = rewritten
            .drift(&rewritten.after.clone())
            .expect("a pre-existing artifact was rewritten");
        assert!(why.contains(olean), "{why}");
    }

    #[test]
    fn chain_gate_with_a_relocating_or_environment_reading_lakefile_is_refused_before_lake_runs() {
        for (name, lakefile, needle) in [
            ("lakefile.toml", "name = \"g\"\nbuildDir = \".lake/elsewhere\"\n", "buildDir"),
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\npackage g where\n  buildDir := if (match (IO.getEnv \"ELAN_TOOLCHAIN\" : IO _) () with | _ => true) then \".lake/a\" else \".lake/b\"\n",
                "buildDir",
            ),
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\ndef dir : String := match (IO.getEnv \"ELAN_TOOLCHAIN\" : IO _) () with | _ => \"\"\npackage g where\n",
                "banned `IO`",
            ),
        ] {
            let tmp = tempfile::tempdir().expect("tmp");
            let dir = tmp.path();
            fs::write(
                dir.join("comparator.json"),
                r#"{"challenge_module":"G.Challenge","solution_module":"G.Solution","theorem_names":["G.t"],"permitted_axioms":[]}"#,
            )
            .expect("cfg");
            fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.0.0\n").expect("tc");
            fs::write(
                dir.join("lake-manifest.json"),
                r#"{"version":"1.3.0","packagesDir":".lake/packages","packages":[]}"#,
            )
            .expect("manifest");
            fs::write(dir.join(name), lakefile).expect("lakefile");
            let err = run_gate(&dir.join("comparator.json"), true)
                .expect_err("policy violation before lake comparator");
            let CliError::PolicyViolation(why) = err else {
                panic!("expected a policy violation, got {err}");
            };
            assert!(why.contains(needle), "{needle}: {why}");
            assert!(!why.contains(&dir.display().to_string()), "{why}");
            assert!(!dir.join(".lake").exists(), "lake ran on a refused gate");
        }
    }

    #[test]
    fn explicit_chain_sorts_stages() {
        let tmp = tempfile::tempdir().expect("tmp");
        fs::write(
            tmp.path().join("kayo-chain.toml"),
            "[[stage]]\nid = 1\nroot = \"B\"\n\n[[stage]]\nid = 0\nroot = \"A\"\n",
        )
        .expect("write");
        let chain = read_chain(tmp.path()).expect("chain");
        assert_eq!(
            chain.stage.iter().map(|s| s.root.as_str()).collect::<Vec<_>>(),
            ["A", "B"]
        );
    }

    #[test]
    fn chain_typos_are_rejected_and_readme_is_ignored() {
        let tmp = tempfile::tempdir().expect("tmp");
        fs::write(
            tmp.path().join("kayo-chain.toml"),
            "[[premises]]\nname = \"P\"\n",
        )
        .expect("write");
        assert!(read_chain(tmp.path()).is_err(), "unknown table must fail");
        fs::remove_file(tmp.path().join("kayo-chain.toml")).expect("rm");
        fs::write(
            tmp.path().join("README.md"),
            "```toml\n[[stage]]\nid = 0\nroot = \"A\"\n```\n```toml\n[[premise]]\nname = \"P\"\n```\n",
        )
        .expect("write");
        assert!(read_chain(tmp.path()).expect("no chain").stage.is_empty());
    }

    #[test]
    fn forged_receipt_is_never_accepted() {
        let tmp = tempfile::tempdir().expect("tmp");
        let kernels: serde_json::Map<String, Value> = PARANOID_CHECKERS
            .iter()
            .map(|k| ((*k).to_owned(), serde_json::json!({"judgement": "success"})))
            .collect();
        let mut report = serde_json::json!({
            "kernel_reports": kernels,
            "config": {
                "challenge_module": "G.Challenge",
                "solution_module": "G.Solution",
                "theorem_names": ["G.t"],
                "permitted_axioms": PERMITTED_AXIOMS,
            }
        });
        for phase in MANDATORY_PHASES {
            report[phase] = serde_json::json!({"judgement": "success"});
        }
        let receipt = serde_json::json!({"judgement": "accepted", "sandboxed": true, "report": report});
        let path = tmp.path().join("receipt.json");
        fs::write(&path, receipt.to_string()).expect("write");
        let run = run_gate(&path, true).expect("receipt parses");
        assert!(!run.accepted);
        assert_eq!(run.status, RECEIPT_STATUS);
        assert!(!run.sandboxed);
        assert!(!run.signable());
    }

    #[test]
    fn missing_mandatory_phases_and_kernel_count_are_problems() {
        let mut run = empty_run("c.json", "live", ChainSpec::default(), None, Path::new("."));
        run.judgement = "accepted".to_owned();
        run.paranoid = true;
        run.sandboxed = true;
        run.theorem_names = vec!["T".to_owned()];
        run.permitted_axioms = PERMITTED_AXIOMS.iter().map(|s| (*s).to_owned()).collect();
        run.kernels.insert("Lean default".to_owned(), "success".to_owned());
        finish(&mut run);
        assert!(!run.accepted);
        assert!(run.problems.iter().any(|p| p.contains("compare_statements")));
        assert!(run.problems.iter().any(|p| p.contains("check_axioms")));
        assert!(run.problems.iter().any(|p| p.contains("paranoid kernel `nanoda`")));
    }

    /// Export with `P : Nat → Prop`, `Q : Prop`, and theorems `t_<i>` of the given types
    /// (expression ids: 0 `Prop`, 1 `Nat`, 2 `P`, 3 `Q`, 4 `Nat → Prop`, 5 `#0`, 6 `P #0`,
    /// 7 `∀ n : Nat, P n`, 8 `Q → Q`, 9 `#1`, 10 `P #1`, 11 `P #0 → P #1`,
    /// 12 `∀ n, P n → P n`, 13 `mdata Q`).
    fn premise_export(theorems: &[u64]) -> String {
        let mut lines = vec![
            r#"{"in":1,"str":{"pre":0,"str":"P"}}"#.to_owned(),
            r#"{"in":2,"str":{"pre":0,"str":"Q"}}"#.to_owned(),
            r#"{"in":3,"str":{"pre":0,"str":"Nat"}}"#.to_owned(),
            r#"{"in":4,"str":{"pre":0,"str":"n"}}"#.to_owned(),
            r#"{"ie":0,"sort":0}"#.to_owned(),
            r#"{"const":{"name":3,"us":[]},"ie":1}"#.to_owned(),
            r#"{"const":{"name":1,"us":[]},"ie":2}"#.to_owned(),
            r#"{"const":{"name":2,"us":[]},"ie":3}"#.to_owned(),
            r#"{"forallE":{"binderInfo":"default","body":0,"name":4,"type":1},"ie":4}"#.to_owned(),
            r#"{"bvar":0,"ie":5}"#.to_owned(),
            r#"{"app":{"arg":5,"fn":2},"ie":6}"#.to_owned(),
            r#"{"forallE":{"binderInfo":"default","body":6,"name":4,"type":1},"ie":7}"#.to_owned(),
            r#"{"forallE":{"binderInfo":"default","body":3,"name":4,"type":3},"ie":8}"#.to_owned(),
            r#"{"bvar":1,"ie":9}"#.to_owned(),
            r#"{"app":{"arg":9,"fn":2},"ie":10}"#.to_owned(),
            r#"{"forallE":{"binderInfo":"default","body":10,"name":4,"type":6},"ie":11}"#
                .to_owned(),
            r#"{"forallE":{"binderInfo":"default","body":11,"name":4,"type":1},"ie":12}"#
                .to_owned(),
            r#"{"mdata":{"data":{},"expr":3},"ie":13}"#.to_owned(),
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":4}}"#.to_owned(),
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#.to_owned(),
        ];
        for (i, ty) in theorems.iter().enumerate() {
            let id = 10 + i;
            lines.push(format!(r#"{{"in":{id},"str":{{"pre":0,"str":"t_{i}"}}}}"#));
            lines.push(format!(
                r#"{{"thm":{{"all":[{id}],"levelParams":[],"name":{id},"type":{ty},"value":0}}}}"#
            ));
        }
        lines.join("\n")
    }

    #[test]
    fn sidecar_proof_of_p_implies_p_is_not_the_premise() {
        let text = premise_export(&[3, 8, 13, 7, 12, 2]);
        let types = ExportTypes::parse(&text).expect("parses");
        assert_eq!(
            premise_statement_problem(&types, "t_0", "Q"),
            None,
            "`Q` is exactly `Q`"
        );
        let implies = premise_statement_problem(&types, "t_1", "Q").expect("`Q → Q` is rejected");
        assert!(
            implies.contains("not exactly the constant `Q`"),
            "{implies}"
        );
        assert_eq!(
            premise_statement_problem(&types, "t_2", "Q"),
            None,
            "mdata around `Q` is transparent"
        );
        assert_eq!(
            premise_statement_problem(&types, "t_3", "P"),
            None,
            "`∀ n : Nat, P n` is exactly the premise `P : Nat → Prop`"
        );
        let hyp =
            premise_statement_problem(&types, "t_4", "P").expect("`∀ n, P n → P n` is rejected");
        assert!(hyp.contains("does not conclude"), "{hyp}");
        assert!(
            premise_statement_problem(&types, "t_5", "P").is_some(),
            "`P` itself is not `∀ n, P n`"
        );
        assert!(premise_statement_problem(&types, "t_0", "P").is_some());
        assert!(premise_statement_problem(&types, "missing", "Q").is_some());
    }

    #[test]
    fn lean_names_parse_structurally() {
        assert_eq!(
            parse_lean_name("ZkAirPkg.«Fri.Folding».3"),
            vec![
                NamePart::Str("ZkAirPkg".to_owned()),
                NamePart::Str("Fri.Folding".to_owned()),
                NamePart::Num(3),
            ]
        );
    }

    #[test]
    fn scrub_removes_absolute_gate_paths() {
        let dir = Path::new("/nonexistent/secret/gate");
        let text = "error at /nonexistent/secret/gate/Foo.lean:3";
        assert_eq!(scrub_paths(text, dir), "error at <gate>/Foo.lean:3");
    }
}
