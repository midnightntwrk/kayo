//! Live `Q0`–`Q7` adequacy gates and Z3 law `Q1` for `kayo refine` and `kayo sign-off`.
//!
//! Delegates core `Q0`–`Q6` evaluation to the single shared adequacy entrypoint
//! [`evaluate_refinements_unified`] in `kayo-lang-flow::lang::audit::connected` so `kayo hillclimb`,
//! `kayo refine`, and `kayo sign-off` share one mutant budget, one `Q6` disclosure policy, real
//! UTC / `--as-of` waiver dates, and Z3 dead-branch proofs.
//!
//! `Q7` reuses the already-verified paranoid [`RefineVerdict`] and [`PackageSnapshot`] from the
//! single `verify_refine_challenge` execution in `comparator_gate` (no duplicate 6-kernel run).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_dsl::lang::audit::adequacy_v2::non_vacuity_evidence;
use kayo_dsl::lang::audit::connected::{UnifiedAdequacyRequest, evaluate_refinements_unified};
use kayo_dsl::lang::audit::load_flow_audit_metadata;
use kayo_dsl::lang::backend::lean::audit::PremiseStatus;
use kayo_dsl::lang::cache::FrozenSixTuple;
use kayo_dsl::lang::core_eval::eval_program_all_tests_with_rich_coverage;
use kayo_dsl::lang::core_ir::{CoreProgram, DeclKey};
use kayo_dsl::lang::flow::resolve_hillclimb_manifest;
use kayo_dsl::lang::prove::{
    LawProofStatus, entry_non_vacuous, law_needs_non_vacuity, prove_core_laws_with_z3,
    prove_slice_with_z3, z3_available, z3_slice,
};
use kayo_dsl::lang::slice::SliceProfile;
use kayo_lang_verify::lang::adequacy::{
    DEFAULT_REFINEMENT_MUTANTS_PER_ORIGIN, MISSING_ADEQUACY_EVIDENCE, current_utc_iso_date,
    resolve_as_of_date,
};
pub(crate) use kayo_lang_verify::lang::adequacy::machine_of;
use kayo_lang_verify::lang::funnel_v2::{
    BlameTarget, FailureKind, GateFailure, GateId, GateResult, HarnessSubmission, PackageSnapshot,
    ProofLaneSubmission, RepairLane, SidecarDischarge, StageOutcome, SubmissionLane,
    harness_submission, harness_submission_from_verdict, q7_six_tuple_discipline,
};
use serde::Serialize;

use crate::CliError;
use crate::comparator_gate::ComparatorRun;
use crate::refine_cmd::PackageTie;
use crate::v2_pkg::LoadedPackage;

/// Label of a counterexample that a run from a `test` reaches.
pub const REACHABLE: &str = "reachable";
/// Label of a counterexample whose start no explored run reaches.
pub const INDUCTIVE_CEX: &str = "inductive-cex";

/// Constant-time inputs of a run: `--secret`, `--disclosure`, and the `secret_tapes` of the
/// `hillclimb.toml` beside the package.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CtInputs {
    /// Secrets of every root refinement's implementation machine.
    pub secrets: BTreeSet<String>,
    /// Disclosure function; defaults to the only `transparent fn` of the package.
    pub disclosure: Option<String>,
    /// Configured secrets per machine.
    pub secret_tapes: BTreeMap<String, Vec<String>>,
}

impl CtInputs {
    /// Inputs of the package at `path`.
    ///
    /// # Errors
    /// Returns [`CliError`] when the `hillclimb.toml` beside the package does not parse.
    pub fn load(
        path: &Path,
        secrets: &[String],
        disclosure: Option<&String>,
    ) -> Result<Self, CliError> {
        let dir = if path.is_dir() {
            path
        } else {
            path.parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."))
        };
        let manifest = resolve_hillclimb_manifest(dir);
        let secret_tapes = if manifest.is_file() {
            load_flow_audit_metadata(&manifest)?.audit.secret_tapes
        } else {
            BTreeMap::new()
        };
        Ok(Self {
            secrets: secrets.iter().cloned().collect(),
            disclosure: disclosure.cloned(),
            secret_tapes,
        })
    }
}

/// Outcome of one adequacy gate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GateView {
    /// `D0`, or `Q0` … `Q7`.
    pub gate: String,
    /// `passed`, `skipped`, `failed`, or `missing`.
    pub status: &'static str,
    /// Repair lane of a failure.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lane: Option<String>,
    /// Blamed artifact of a failure.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub blame: Option<String>,
    /// `reachable` or `inductive-cex` for a counterexample found by execution.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reachability: Option<&'static str>,
    /// Evidence summary or diagnostic.
    pub detail: String,
    /// Witness of a failure.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness: Option<String>,
}

impl GateView {
    /// One report line without the refinement name.
    #[must_use]
    pub fn line(&self) -> String {
        let label = self
            .reachability
            .map_or_else(String::new, |r| format!(" [{r}]"));
        format!("{}: {}{label} {}", self.gate, self.status, self.detail)
    }
}

/// Adequacy outcome of one refinement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AdequacyView {
    /// Refinement name.
    pub refinement: String,
    /// Gates in order: `D0` when the stutter check ran, then `Q0`…`Q7`.
    pub gates: Vec<GateView>,
    /// Whether every gate passed (or was skipped because nothing is claimed).
    pub complete: bool,
    /// Whether some gate failed in the contract-edit lane.
    pub contract_violation: bool,
}

impl AdequacyView {
    /// Puts the outcome of `gate` before the others.
    pub fn prepend(&mut self, gate: GateId, result: &GateResult) {
        self.gates.insert(0, view(gate, result));
        self.complete &= result.is_ok();
        self.contract_violation |= is_contract_violation(result);
    }

    /// Requested checks without a verdict: `D0` of a declared `map` and `Q6` of a declared secret.
    pub fn undecided(&self) -> impl Iterator<Item = &GateView> {
        self.gates.iter().filter(|g| {
            [GateId::D0, GateId::Q6]
                .iter()
                .any(|id| g.gate == id.code())
                && matches!(g.status, "missing" | "failed")
        })
    }
}

/// `Q7` evidence of the package's own gate: the trusted-harness submission and the 6-tuple of
/// the run that judged the gate.
pub struct Q7Evidence {
    /// Harness-observed submission, or why the harness rejected it.
    pub submission: Result<HarnessSubmission, GateFailure>,
    /// 6-tuple of the judged comparator run.
    pub judged: Option<FrozenSixTuple>,
}

/// Where `Q7` evidence comes from.
pub enum Q7Source<'a> {
    /// No package gate is attached.
    NoGate,
    /// The gate is attached but `Q7` is only computed by `kayo sign-off --log`.
    Deferred,
    /// Harness evidence.
    Harness(&'a Q7Evidence),
}

fn is_missing(f: &GateFailure) -> bool {
    f.detail.starts_with(MISSING_ADEQUACY_EVIDENCE) || f.kind == FailureKind::Inconclusive
}

fn missing(gate: GateId, why: &str) -> GateResult {
    Err(GateFailure::new(
        gate,
        BlameTarget::SpecContract,
        format!("{MISSING_ADEQUACY_EVIDENCE}: {why}"),
    ))
}

fn reachability(detail: &str) -> Option<&'static str> {
    [REACHABLE, INDUCTIVE_CEX]
        .into_iter()
        .find(|label| detail.contains(&format!("{label}: ")))
}

fn strip_label(detail: &str) -> &str {
    reachability(detail)
        .and_then(|label| detail.strip_prefix(label)?.strip_prefix(": "))
        .unwrap_or(detail)
}

fn view(gate: GateId, result: &GateResult) -> GateView {
    match result {
        Ok(StageOutcome::Passed { evidence }) => GateView {
            gate: gate.code().to_owned(),
            status: "passed",
            lane: None,
            blame: None,
            reachability: None,
            detail: evidence.clone(),
            witness: None,
        },
        Ok(StageOutcome::Skipped { reason }) => GateView {
            gate: gate.code().to_owned(),
            status: "skipped",
            lane: None,
            blame: None,
            reachability: None,
            detail: reason.clone(),
            witness: None,
        },
        Err(f) => GateView {
            gate: gate.code().to_owned(),
            status: if is_missing(f) { "missing" } else { "failed" },
            lane: Some(format!("{:?}", f.route())),
            blame: Some(format!("{:?}", f.blame)),
            reachability: reachability(&f.detail),
            detail: if f.kind == FailureKind::Inconclusive {
                format!("inconclusive: {}", f.detail)
            } else {
                strip_label(&f.detail).to_owned()
            },
            witness: f.witness.clone(),
        },
    }
}

fn is_contract_violation(result: &GateResult) -> bool {
    matches!(result, Err(f) if !is_missing(f) && f.route() == RepairLane::ContractEdit)
}

/// Builds the `Q7` evidence of an accepted package gate at `gate_dir`, reusing the paranoid
/// trusted-harness verdict and TOCTOU snapshot from `run` when available (avoiding a duplicate
/// 6-kernel Lean execution).
#[must_use]
pub fn harness_q7(gate_dir: &Path, run: &ComparatorRun, tie: &PackageTie) -> Q7Evidence {
    let judged = run.six;
    let fail = |detail: String| GateFailure::new(GateId::Q7, BlameTarget::Toolchain, detail);
    let submission = (|| {
        let Some(judged) = judged.filter(|_| run.accepted && run.mode == "harness") else {
            return Err(fail(
                "the package gate was not accepted by the trusted harness".to_owned(),
            ));
        };
        let base = tempfile::Builder::new()
            .prefix("kayo-q7-baseline-")
            .tempdir()
            .map_err(|e| fail(format!("cannot stage the frozen emission: {e}")))?;
        for (rel, contents) in &tie.emission {
            let path = base.path().join(rel);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| fail(format!("cannot stage the frozen emission: {e}")))?;
            }
            std::fs::write(&path, contents)
                .map_err(|e| fail(format!("cannot stage the frozen emission: {e}")))?;
        }
        let baseline = PackageSnapshot::capture(base.path())
            .map_err(|e| fail(format!("cannot snapshot the frozen emission: {e}")))?;
        let sidecars = tie
            .sidecars
            .iter()
            .map(|(premise, theorem)| SidecarDischarge {
                theorem: theorem.clone(),
                premise: premise.clone(),
                claimed: run
                    .harness_premises
                    .get(premise)
                    .copied()
                    .unwrap_or(PremiseStatus::Assumed),
            })
            .collect();
        let claim = ProofLaneSubmission {
            package: tie.lean_name.clone(),
            lane: SubmissionLane::ContractEdit,
            expected: judged,
            recomputed: judged,
            changed_files: Vec::new(),
            challenge_source: String::new(),
            stmt_cone: BTreeSet::new(),
            proof_only: Vec::new(),
            sidecars,
            accepted_theorems: BTreeSet::new(),
        };
        if run.paranoid
            && let (Some(verdict), Some(snapshot)) =
                (run.harness_verdict.as_ref(), run.harness_snapshot.as_ref())
        {
            harness_submission_from_verdict(gate_dir, &baseline, &claim, snapshot, verdict)
        } else {
            harness_submission(gate_dir, &baseline, &claim)
        }
    })();
    Q7Evidence { submission, judged }
}

fn q7_result(lean_slice: Option<&CoreProgram>, source: &Q7Source<'_>) -> GateResult {
    let evidence = match source {
        Q7Source::NoGate => {
            return missing(
                GateId::Q7,
                "Q7 needs the package's own --comparator <gate>/comparator.json judged by the trusted harness",
            );
        }
        Q7Source::Deferred => {
            return missing(
                GateId::Q7,
                "Q7 is checked by the trusted harness in `kayo sign-off --log`",
            );
        }
        Q7Source::Harness(e) => e,
    };
    let sub = evidence.submission.as_ref().map_err(Clone::clone)?;
    let Some(judged) = &evidence.judged else {
        return Err(GateFailure::new(
            GateId::Q7,
            BlameTarget::Toolchain,
            "the judged gate run has no frozen 6-tuple",
        ));
    };
    let drift = judged.drift(&sub.recomputed);
    if !drift.is_empty() {
        return Err(GateFailure::new(
            GateId::Q7,
            BlameTarget::Toolchain,
            format!(
                "the Q7 harness run recomputed a 6-tuple that differs from the judged gate run in {drift:?}"
            ),
        ));
    }
    let Some(core) = lean_slice else {
        return Err(GateFailure::new(
            GateId::Q7,
            BlameTarget::Toolchain,
            "the package's Lean slice does not reseal",
        ));
    };
    sub.tie_to_core(core)?;
    q7_six_tuple_discipline(sub)
}

/// Runs `Q0`–`Q7` for every refinement in `refinements` of `pkg` through the single shared
/// [`evaluate_refinements_unified`] entrypoint.
#[must_use]
pub fn run_adequacy(
    pkg: &LoadedPackage,
    roots: &[DeclKey],
    refinements: &[String],
    ct: &CtInputs,
    q7: &Q7Source<'_>,
    as_of: Option<&str>,
) -> Vec<AdequacyView> {
    if refinements.is_empty() {
        return Vec::new();
    }
    let core = &pkg.core;
    let lean_slice = core.try_slice(roots, SliceProfile::Lean).ok();
    let rich = eval_program_all_tests_with_rich_coverage(core, &BTreeMap::new());
    let mut non_vacuity = non_vacuity_evidence(core, &rich, &[], false, &BTreeSet::new());
    let mut z3_failure = None;
    let z3_ok = z3_available();
    if z3_ok {
        match prove_core_laws_with_z3(core) {
            Ok(report) => non_vacuity.z3_laws = report.laws,
            Err(e) => {
                z3_failure = Some(GateFailure::new(
                    GateId::Q1,
                    BlameTarget::Toolchain,
                    format!(
                        "Z3 law verdicts are unavailable, so law non-vacuity is unverified: {e}"
                    ),
                ));
            }
        }
    }
    let today_owned = as_of.map_or_else(current_utc_iso_date, str::to_owned);
    let unified = evaluate_refinements_unified(&UnifiedAdequacyRequest {
        core,
        table: Some(&pkg.table),
        refinements,
        rich: &rich,
        non_vacuity,
        z3_q1_failure: z3_failure,
        run_mutations: true,
        mutants_per_origin: DEFAULT_REFINEMENT_MUTANTS_PER_ORIGIN,
        include_ub: true,
        include_q2: true,
        cli_secrets: &ct.secrets,
        disclosure: ct.disclosure.as_deref(),
        secret_tapes: &ct.secret_tapes,
        as_of: &today_owned,
        prove_dead_branches: z3_ok,
    });
    unified
        .into_iter()
        .map(|mut eval| {
            for (gate, slot) in &mut eval.results {
                if *gate == GateId::Q7 {
                    *slot = q7_result(lean_slice.as_ref(), q7);
                }
            }
            let gates: Vec<GateView> = eval.results.iter().map(|(g, r)| view(*g, r)).collect();
            AdequacyView {
                refinement: eval.refinement,
                complete: eval.results.iter().all(|(_, r)| r.is_ok()),
                contract_violation: eval.results.iter().any(|(_, r)| is_contract_violation(r)),
                gates,
            }
        })
        .collect()
}

/// Z3 law `Q1` of the certified slice, computed whether or not the slice has a refinement.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct LawQ1View {
    /// Non-premise laws Z3 discharges for the slice.
    pub laws: usize,
    /// Whether every law is non-refuted and carries non-vacuity evidence.
    pub complete: bool,
    /// Why a law fails, one entry per law (or one for a Z3 failure).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub failures: Vec<String>,
}

impl LawQ1View {
    /// Whether any failure is a definitive contract/law rejection (refuted or vacuous), as
    /// opposed to Z3 being unavailable or undecidable on a guarded law.
    #[must_use]
    pub fn has_definitive_failure(&self) -> bool {
        self.failures.iter().any(|f| {
            f.contains("is refuted by Z3")
                || f.contains("lacks non-vacuity")
                || f.contains("does not lower")
        })
    }
}

/// Runs Z3 over every non-premise law of the [`SliceProfile::Z3`] slice of `roots`.
#[must_use]
pub fn law_q1(pkg: &LoadedPackage, roots: &[DeclKey]) -> LawQ1View {
    let fail = |laws: usize, why: String| LawQ1View {
        laws,
        complete: false,
        failures: vec![why],
    };
    if roots.is_empty() {
        return LawQ1View {
            complete: true,
            ..LawQ1View::default()
        };
    }
    let sliced = match z3_slice(&pkg.core, roots) {
        Ok((sliced, _)) => sliced,
        Err(e) => return fail(0, format!("the Z3 law slice does not lower: {e}")),
    };
    let laws = sliced.laws.iter().filter(|l| !l.is_premise).count();
    if laws == 0 {
        return LawQ1View {
            complete: true,
            ..LawQ1View::default()
        };
    }
    if !z3_available() {
        return fail(
            laws,
            "Z3 is unavailable, so no law is checked for refutation or vacuity".to_owned(),
        );
    }
    let report = match prove_slice_with_z3(&pkg.core, roots) {
        Ok((report, _)) => report,
        Err(e) => return fail(laws, format!("Z3 law check failed: {e}")),
    };
    let mut failures = Vec::new();
    for law in sliced.laws.iter().filter(|l| !l.is_premise) {
        let Some(entry) = report.laws.iter().find(|e| e.name == law.name) else {
            failures.push(format!("law `{}` has no Z3 verdict", law.name));
            continue;
        };
        let detail = entry.detail.as_deref().unwrap_or_default();
        if !entry_non_vacuous(entry) || report.non_vacuous.get(&law.name) == Some(&false) {
            failures.push(format!("law `{}` lacks non-vacuity: {detail}", law.name));
        } else if entry.status == LawProofStatus::Refuted {
            failures.push(format!("law `{}` is refuted by Z3: {detail}", law.name));
        } else if entry.status != LawProofStatus::Proved && law_needs_non_vacuity(&sliced, law) {
            failures.push(format!(
                "law `{}` has a guard but no Z3 non-vacuity evidence ({:?}{})",
                law.name,
                entry.status,
                if detail.is_empty() {
                    String::new()
                } else {
                    format!(": {detail}")
                }
            ));
        }
    }
    LawQ1View {
        laws,
        complete: failures.is_empty(),
        failures,
    }
}

/// Command-line arguments for `kayo prove adequacy`.
#[derive(Debug, Args)]
pub struct AdequacyArgs {
    /// `.kayo` file, package directory, or `kayo.toml`.
    pub path: PathBuf,
    /// Restrict adequacy checks to one refinement.
    #[arg(long, conflicts_with = "law")]
    pub refinement: Option<String>,
    /// Restrict adequacy checks to one standalone `law` or `law_group`.
    #[arg(long, conflicts_with = "refinement")]
    pub law: Option<String>,
    /// Secret tape or field checked for constant-time noninterference.
    #[arg(long = "secret", value_name = "NAME")]
    pub secret: Vec<String>,
    /// Public disclosure projection function for constant-time checks.
    #[arg(long, value_name = "FN")]
    pub disclosure: Option<String>,
    /// Reference date (`YYYY-MM-DD`, UTC) for waiver expiry checks; defaults to today UTC.
    #[arg(long, value_name = "YYYY-MM-DD")]
    pub as_of: Option<String>,
}

#[derive(Debug, Serialize)]
struct AdequacyCommandReport {
    schema: &'static str,
    package: String,
    passed: bool,
    adequacy: Vec<AdequacyView>,
    law_checks: LawQ1View,
}

/// Executes `kayo prove adequacy` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid dates, package loading errors, or JSON serialization failures.
pub fn run(args: &AdequacyArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let as_of = resolve_as_of_date(args.as_of.as_deref())
        .map_err(|e| CliError::InvalidArgument(format!("--as-of: {e}")))?;
    let pkg = crate::v2_pkg::load_package(&args.path)?;
    let roots = pkg.roots_for(args.refinement.as_deref(), args.law.as_deref())?;
    let names: Vec<String> = roots
        .iter()
        .filter(|(ns, _)| *ns == kayo_dsl::lang::core_ir::DeclNamespace::Refinement)
        .map(|(_, name)| name.clone())
        .collect();
    let ct = CtInputs::load(&args.path, &args.secret, args.disclosure.as_ref())?;
    let adequacy = run_adequacy(&pkg, &roots, &names, &ct, &Q7Source::NoGate, Some(&as_of));
    let law_checks = law_q1(&pkg, &roots);
    let passed = adequacy.iter().all(|a| a.complete) && law_checks.complete;
    let report = AdequacyCommandReport {
        schema: "kayo-prove-adequacy/1",
        package: pkg.name.clone(),
        passed,
        adequacy,
        law_checks,
    };
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((passed, out));
    }
    let mut out = format!(
        "adequacy {}: {}\n",
        report.package,
        if passed { "PASS" } else { "FAIL" }
    );
    for a in &report.adequacy {
        let _ = writeln!(
            out,
            "  refinement {}: {}",
            a.refinement,
            if a.complete { "PASS" } else { "FAIL" }
        );
        for g in &a.gates {
            let _ = writeln!(out, "    {}", g.line());
        }
    }
    if report.law_checks.laws > 0 {
        let _ = writeln!(
            out,
            "  laws ({}): {}",
            report.law_checks.laws,
            if report.law_checks.complete {
                "PASS"
            } else {
                "FAIL"
            }
        );
        for f in &report.law_checks.failures {
            let _ = writeln!(out, "    FAIL: {f}");
        }
    }
    Ok((passed, out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_dsl::lang::val::CodeInterner;
    use kayo_lang_verify::lang::adequacy::collect_refinement_ub_observations;

    const COUNTER: &str = "pub abi CounterAbi {
    fn total() -> Int;
    rule bump();
}
pub machine Base : CounterAbi {
    tapes { x: Int, }
    rule bump() { x: n => n + 1 }
    rule total() -> Int { x: n, } where { n }
}
machine Neg : CounterAbi {
    tapes { y: Int, }
    rule bump() { y: n => n - 1 }
    rule total() -> Int { y: n, } where { 0 - n }
}
refinement NegRefinesBase : Neg => Base {
    observes = { total, bump };
}
test b1 { Base::init({ x: 0 }).bump().total() }
test b2 { Base::init({ x: 5 }).bump().total() }
test n1 { Neg::init({ y: 0 }).bump().total() }
test n0 { Neg::init({ y: 0 }).total() }
";

    #[test]
    fn q3_pairs_impl_and_spec_witnesses_by_call_script() {
        let core = kayo_dsl::lang::elaborate_spec(COUNTER).expect("elaborate");
        let mut interner = CodeInterner::new();
        let obs = collect_refinement_ub_observations(&core, "NegRefinesBase", &mut interner);
        let cases: Vec<&str> = obs.iter().map(|o| o.case.as_str()).collect();
        assert_eq!(
            cases,
            ["n1 ~ b1", "n1 ~ b2"],
            "n0 has no spec witness of its script"
        );
        assert!(collect_refinement_ub_observations(&core, "Missing", &mut interner).is_empty());
    }

    const VAULT: &str = "pub struct Vault { key: U64, nonce: U64 }
pub transparent fn disclosed(s: Vault) -> U64 { s.nonce }
pub abi CheckAbi { rule check(); }
pub machine Spec : CheckAbi {
    tapes { key: U64, guess: U64, ok: Bool }
    rule check() { key: k, guess: g, ok: _ => k == g }
}
pub machine Impl : CheckAbi {
    tapes { key: U64, guess: U64, ok: Bool }
    rule check() { key: k, guess: g, ok: _ => if (k == g) { true } else { false } }
}
refinement ImplRefinesSpec : Impl => Spec { observes = { check }; }
test s { Spec::init({ key: 1, guess: 7, ok: false }).check() }
test i { Impl::init({ key: 1, guess: 7, ok: false }).check() }
";

    fn q6(source: &str, manifest: Option<&str>, secrets: &[String]) -> GateView {
        let tmp = tempfile::tempdir().expect("tempdir");
        let path = tmp.path().join("pkg.kayo");
        std::fs::write(&path, source).expect("write");
        if let Some(text) = manifest {
            std::fs::write(tmp.path().join("hillclimb.toml"), text).expect("write");
        }
        let pkg = crate::v2_pkg::load_package(&path).expect("package");
        let name = "ImplRefinesSpec".to_owned();
        let roots = pkg.roots(Some(&name)).expect("roots");
        let ct = CtInputs::load(&path, secrets, None).expect("inputs");
        let views = run_adequacy(&pkg, &roots, &[name], &ct, &Q7Source::NoGate, None);
        let gate = views[0].gates.iter().find(|g| g.gate == "Q6");
        gate.expect("Q6").clone()
    }

    #[test]
    fn q6_runs_the_constant_time_claim_of_the_command_line_and_the_manifest() {
        if !z3_available() {
            return;
        }
        let config = "[hillclimb]\nsecret_tapes = { Impl = ['key'] }\n";
        for (manifest, secrets) in [(Some(config), vec![]), (None, vec!["key".to_owned()])] {
            let g = q6(VAULT, manifest, &secrets);
            assert_eq!(g.status, "failed", "{g:?}");
            assert_eq!(g.reachability, Some(REACHABLE), "{g:?}");
            assert!(g.detail.contains("BranchOnSecret"), "{g:?}");
        }
    }
}
