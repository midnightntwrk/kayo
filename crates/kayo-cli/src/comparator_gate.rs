//! Lean v2 comparator gates for `kayo refine` and `kayo sign-off`.
//!
//! A gate is either a `lake comparator` configuration JSON (`challenge_module`,
//! `solution_module`, `theorem_names`, `permitted_axioms`), which is run live inside the Lake
//! `bwrap` sandbox, or a saved `lake comparator --json` receipt (a JSON object with a `report`
//! field), which is replayed offline. A live run also recomputes the frozen 6-tuple from one
//! `leanexport` of the solution and one of the challenge.
//!
//! The gate's refinement chain (`[[stage]]`, `[[sidecar]]`, `[[premise]]`) is read from
//! `kayo-chain.toml` next to the configuration, or else from the TOML fences of its `README.md`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::time::Duration;

use kayo_cas_core::ContentDigest;
use kayo_dsl::lang::backend::lean::audit::{KAYO_LEAN_NO_SANDBOX_ENV, PARANOID_CHECKERS, PERMITTED_AXIOMS};
use kayo_dsl::lang::backend::lean::{ExportIndex, compute_export_digests};
use kayo_dsl::lang::cache::FrozenSixTuple;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::CliError;
use crate::v2_pkg::b3;

/// One stage of a refinement chain.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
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
pub struct ChainPremise {
    /// Premise name.
    pub name: String,
    /// Declared status (informational; the ledger recomputes it).
    #[serde(default)]
    pub status: String,
    /// Theorem proving the premise, when a sidecar discharges it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof: Option<String>,
    /// How the premise enters the statements.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub form: Option<String>,
}

/// Machine-readable refinement chain of a gate.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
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
pub struct ComparatorRun {
    /// Configuration (or receipt) file name.
    pub config: String,
    /// `live` (run now) or `receipt` (replayed from a saved `--json` report).
    pub mode: &'static str,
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
    /// Whether the gate is accepted (judgement, every kernel, the 6 paranoid kernels, axioms).
    pub accepted: bool,
    /// Whether Lake ran inside its `bwrap` sandbox.
    pub sandboxed: bool,
    /// Whether `--paranoid` external kernels ran.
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
    /// Lean toolchain pin of the gate.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_toolchain: Option<String>,
    /// Recomputed frozen 6-tuple (live runs only).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub six_tuple: Option<SixView>,
    /// Per-theorem statement digests (live runs only).
    pub theorem_stmt_digests: BTreeMap<String, String>,
    /// Refinement chain of the gate.
    pub chain: ChainSpec,
    /// Raw 6-tuple.
    #[serde(skip)]
    pub six: Option<FrozenSixTuple>,
}

impl ComparatorRun {
    /// Whether `theorem` was accepted in this run.
    #[must_use]
    pub fn accepted_theorem(&self, theorem: &str) -> bool {
        self.accepted && self.theorem_names.iter().any(|t| t == theorem)
    }
}

fn other(detail: impl Into<String>) -> CliError {
    CliError::InvalidArgument(detail.into())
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

/// Reads the chain description next to a gate configuration.
fn read_chain(dir: &Path) -> Result<ChainSpec, CliError> {
    let explicit = dir.join("kayo-chain.toml");
    if explicit.is_file() {
        let text = fs::read_to_string(&explicit)?;
        return toml::from_str(&text)
            .map_err(|e| other(format!("{}: {e}", explicit.display())));
    }
    let Ok(readme) = fs::read_to_string(dir.join("README.md")) else {
        return Ok(ChainSpec::default());
    };
    let mut fences = String::new();
    let mut inside = false;
    for line in readme.lines() {
        let trimmed = line.trim();
        if inside {
            if trimmed.starts_with("```") {
                inside = false;
                fences.push('\n');
            } else {
                fences.push_str(line);
                fences.push('\n');
            }
        } else if trimmed == "```toml" {
            inside = true;
        }
    }
    let mut chain: ChainSpec = toml::from_str(&fences)
        .map_err(|e| other(format!("README.md chain TOML: {e}")))?;
    chain.stage.sort_by_key(|s| s.id);
    Ok(chain)
}

fn lake(dir: &Path) -> kayo_process::ProcessSpec {
    kayo_process::ProcessSpec::new("lake")
        .current_dir(dir)
        .timeout(Duration::from_secs(900))
}

fn no_sandbox() -> bool {
    std::env::var(KAYO_LEAN_NO_SANDBOX_ENV).is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

/// Runs (or replays) the gate at `path`.
///
/// # Errors
/// Returns [`CliError`] when the file cannot be read, is not a comparator configuration or
/// receipt, or `lake` cannot be started. A comparator rejection is reported in
/// [`ComparatorRun::problems`], never as an error.
pub fn run_gate(path: &Path, paranoid: bool) -> Result<ComparatorRun, CliError> {
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("comparator.json")
        .to_owned();
    let input: Value = serde_json::from_slice(&fs::read(path)?)?;
    let chain = read_chain(dir)?;
    let lean_toolchain = fs::read_to_string(dir.join("lean-toolchain"))
        .ok()
        .map(|s| s.trim().to_owned());
    if input.get("report").is_some() {
        let mut run = parse_receipt(&input, &file_name, "receipt", chain, lean_toolchain)?;
        let paranoid = run.kernels.len() > 1;
        run.paranoid = paranoid;
        finish(&mut run, paranoid);
        return Ok(run);
    }
    let challenge = str_field(&input, "challenge_module")
        .ok_or_else(|| other(format!("{file_name}: missing challenge_module")))?
        .to_owned();
    let solution = str_field(&input, "solution_module")
        .ok_or_else(|| other(format!("{file_name}: missing solution_module")))?
        .to_owned();
    let theorems = string_list(input.get("theorem_names"));
    if theorems.is_empty() {
        return Err(other(format!("{file_name}: empty theorem_names")));
    }
    let mut spec = lake(dir).args(["comparator", "--config", &file_name]);
    if paranoid {
        spec = spec.arg("--paranoid");
    }
    if no_sandbox() {
        spec = spec.arg("--inadvisably-no-sandbox");
    }
    let out = spec
        .arg("--json")
        .run()
        .map_err(|e| other(format!("lake comparator: {e}")))?;
    let receipt: Value = serde_json::from_slice(&out.stdout).map_err(|e| {
        other(format!(
            "lake comparator produced no JSON receipt ({}): {e}\n{}",
            out.status,
            out.stderr_lossy()
        ))
    })?;
    let mut run = parse_receipt(&receipt, &file_name, "live", chain, lean_toolchain)?;
    run.paranoid = paranoid;
    if run.theorem_names != theorems
        || run.challenge_module != challenge
        || run.solution_module != solution
    {
        run.problems
            .push("lake comparator echoed a different configuration".to_owned());
    }
    finish(&mut run, paranoid);
    match six_tuple(dir, &run, paranoid) {
        Ok((six, per_target)) => {
            run.six_tuple = Some(SixView::from(&six));
            run.six = Some(six);
            run.theorem_stmt_digests = per_target;
        }
        Err(err) => {
            run.problems.push(format!("6-tuple: {err}"));
            run.accepted = false;
        }
    }
    Ok(run)
}

fn parse_receipt(
    receipt: &Value,
    file_name: &str,
    mode: &'static str,
    chain: ChainSpec,
    lean_toolchain: Option<String>,
) -> Result<ComparatorRun, CliError> {
    let report = receipt
        .get("report")
        .ok_or_else(|| other(format!("{file_name}: receipt has no report")))?;
    let config = report.get("config").unwrap_or(&Value::Null);
    let mut kernels = BTreeMap::new();
    if let Some(map) = report.get("kernel_reports").and_then(Value::as_object) {
        for (name, k) in map {
            kernels.insert(
                name.clone(),
                str_field(k, "judgement").unwrap_or("missing").to_owned(),
            );
        }
    }
    let mut phases = BTreeMap::new();
    if let Some(map) = report.as_object() {
        for (name, v) in map {
            if let Some(j) = str_field(v, "judgement") {
                phases.insert(name.clone(), j.to_owned());
            }
        }
    }
    Ok(ComparatorRun {
        config: file_name.to_owned(),
        mode,
        challenge_module: str_field(config, "challenge_module").unwrap_or_default().to_owned(),
        solution_module: str_field(config, "solution_module").unwrap_or_default().to_owned(),
        theorem_names: string_list(config.get("theorem_names")),
        permitted_axioms: string_list(config.get("permitted_axioms")),
        judgement: str_field(receipt, "judgement").unwrap_or("missing").to_owned(),
        accepted: false,
        sandboxed: receipt.get("sandboxed").and_then(Value::as_bool).unwrap_or(false),
        paranoid: false,
        kernels_passed: Vec::new(),
        kernel_score: String::new(),
        kernels,
        phases,
        problems: Vec::new(),
        lean_toolchain,
        six_tuple: None,
        theorem_stmt_digests: BTreeMap::new(),
        chain,
        six: None,
    })
}

fn finish(run: &mut ComparatorRun, paranoid: bool) {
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
    for (name, j) in &run.phases {
        if name != "kernel_reports" && j != "success" {
            run.problems.push(format!("phase `{name}` judged `{j}`"));
        }
    }
    if paranoid {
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
    run.accepted = run.problems.is_empty();
}

fn leanexport(dir: &Path, module: &str, names: &[String]) -> Result<String, CliError> {
    let out = lake(dir)
        .args(["env", "leanexport", module, "--"])
        .args(names)
        .run()
        .map_err(|e| other(format!("leanexport {module}: {e}")))?;
    if !out.success() {
        return Err(other(format!(
            "leanexport {module} failed ({}): {}",
            out.status,
            out.stderr_lossy()
        )));
    }
    String::from_utf8(out.stdout).map_err(|e| other(format!("leanexport {module}: {e}")))
}

fn toolchain_id(dir: &Path, pin: &str) -> Result<ContentDigest, CliError> {
    let out = kayo_process::ProcessSpec::new("lean")
        .current_dir(dir)
        .arg("--print-prefix")
        .timeout(Duration::from_secs(60))
        .run()
        .map_err(|e| other(format!("lean --print-prefix: {e}")))?;
    if !out.success() {
        return Err(other(format!(
            "lean --print-prefix failed: {}",
            out.stderr_lossy()
        )));
    }
    let bin = Path::new(out.stdout_lossy().trim()).join("bin");
    let mut tools = BTreeMap::new();
    for exe in ["lean", "lake", "leanchecker"] {
        let path = bin.join(exe);
        if path.is_file() {
            tools.insert(exe.to_owned(), blake3::hash(&fs::read(&path)?).to_hex().to_string());
        }
    }
    Ok(FrozenSixTuple::toolchain_digest(pin, &tools))
}

/// Gate-mode 6-tuple over one solution export: the statement digest covers every theorem,
/// `subject_bound(Spec)` the theorems of the chain's stage-0 root namespace, and
/// `subject_bound(Impl)` every other theorem (both fall back to all theorems when the chain does
/// not split them). The frozen challenge export must have the same statement digest.
fn six_tuple(
    dir: &Path,
    run: &ComparatorRun,
    paranoid: bool,
) -> Result<(FrozenSixTuple, BTreeMap<String, String>), CliError> {
    let theorems = &run.theorem_names;
    let lang = |e: kayo_dsl::lang::LangError| other(e.to_string());
    let (spec, imp): (Vec<String>, Vec<String>) = match run.chain.stage.first() {
        Some(root) => theorems
            .iter()
            .cloned()
            .partition(|t| t.starts_with(&format!("{}.", root.root))),
        None => (Vec::new(), Vec::new()),
    };
    let side = |v: Vec<String>| if v.is_empty() { theorems.clone() } else { v };
    let (spec, imp) = (side(spec), side(imp));
    let solution = leanexport(dir, &run.solution_module, theorems)?;
    let index = ExportIndex::parse(&solution).map_err(lang)?;
    let sol = index.digests(theorems, &[]).map_err(lang)?;
    let spec_bound = index.digests(&spec, &[]).map_err(lang)?.subject_bound_digest;
    let impl_bound = index.digests(&imp, &[]).map_err(lang)?.subject_bound_digest;
    drop(index);
    drop(solution);
    let challenge = leanexport(dir, &run.challenge_module, theorems)?;
    let chal = compute_export_digests(&challenge, theorems, &[]).map_err(lang)?;
    drop(challenge);
    if chal.stmt_digest != sol.stmt_digest {
        return Err(other(
            "challenge and solution statement digests differ (statement drift)",
        ));
    }
    let pin = run.lean_toolchain.clone().unwrap_or_default();
    let manifest = fs::read(dir.join("lake-manifest.json")).unwrap_or_default();
    let six = FrozenSixTuple {
        stmt_digest: sol.stmt_digest,
        subject_bound_impl: impl_bound,
        subject_bound_spec: spec_bound,
        toolchain_id: toolchain_id(dir, &pin)?,
        comparator_cfg_digest: FrozenSixTuple::comparator_digest(
            &run.challenge_module,
            &run.solution_module,
            theorems,
            &PERMITTED_AXIOMS,
            paranoid,
            run.sandboxed,
        ),
        dep_manifest_digest: FrozenSixTuple::dep_manifest_digest(&manifest),
    };
    let per_target = sol
        .per_target
        .iter()
        .map(|(k, v)| (k.clone(), b3(v)))
        .collect();
    Ok((six, per_target))
}
