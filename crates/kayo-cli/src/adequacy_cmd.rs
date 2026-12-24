//! Live `Q0`–`Q7` adequacy gates for `kayo refine` and `kayo sign-off`.
//!
//! The evidence is computed by the CLI from the elaborated package and the trusted harness,
//! never supplied by the caller:
//!
//! - `Q0` projects the specification's witness traces through `observes`;
//! - `Q1` and `Q4` use the rich coverage of the package's own `test` corpus (plus Z3 law
//!   verdicts when Z3 is available);
//! - `Q2` is vacuously exempt when the refinement's [`SliceProfile::TrustLedger`] slice executes
//!   no hook (no `HOOK_EXEC` edge), and otherwise fails closed: the CLI records no
//!   `FullCassette` hook tapes, and the `kayo2lean v2` lowering rejects hook-reaching machines;
//! - `Q3` pairs every implementation witness trace with every specification witness trace that
//!   runs the same call script, and checks `ΔUB = 0` on their real `CoreEval` outcomes against
//!   `allow_undef`;
//! - `Q5` kills scoped mutants of the refinement against that corpus under the native
//!   [`RelationMutants`](kayo_lang_verify::lang::funnel_v2::RelationMutants) policy: the relation
//!   population of a refinement without a `map` is exempt, and the specification (100%) and
//!   implementation floors always apply;
//! - `Q6` checks the constant-time claim of the refinement's implementation machine
//!   ([`CtInputs`]): the shape analysis plus two runs that differ only in secrets;
//! - `Q7` runs only for `kayo sign-off --crdt-dir` on the package's own gate: a second paranoid
//!   trusted-harness run ([`harness_submission`]) diffs the gate against the fresh emission the
//!   gate is tied to, must recompute the 6-tuple of the judged run, and must be the emission of
//!   the package's Lean slice ([`HarnessSubmission::tie_to_core`]).
//!
//! `kayo refine` puts the `D0` stutter check of the refinement `map` before these gates.
//!
//! Gates without evidence report `missing` and fail closed for a CRDT sign-off. A failure routed
//! to [`RepairLane::ContractEdit`] (the `.kayo` contract, implementation, or refinement map is
//! wrong) rejects the run. A requested `D0` or `Q6` without a verdict makes it `inconclusive`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use kayo_cas_core::v2::EdgeSet;
use kayo_dsl::lang::audit::adequacy_v2::{
    AdequacyAuditInputs, non_vacuity_evidence, run_adequacy_v2,
};
use kayo_dsl::lang::audit::load_flow_audit_metadata;
use kayo_dsl::lang::backend::lean::audit::PremiseStatus;
use kayo_dsl::lang::cache::FrozenSixTuple;
use kayo_dsl::lang::core_eval::{
    eval_program_all_tests, eval_program_all_tests_with_rich_coverage,
};
use kayo_dsl::lang::core_ir::{CoreProgram, CoreTy, DeclKey, DeclNamespace, Expr, MachineRef, TypeExpr};
use kayo_dsl::lang::flow::resolve_hillclimb_manifest;
use kayo_dsl::lang::hillclimb::{MutationScope, run_scoped_mutation_kills};
use kayo_dsl::lang::prove::{
    LawProofStatus, entry_non_vacuous, law_needs_non_vacuity, prove_core_laws_with_z3,
    prove_slice_with_z3, z3_available, z3_slice,
};
use kayo_dsl::lang::slice::SliceProfile;
use kayo_dsl::lang::val::{CodeInterner, EvalOutcome};
use kayo_lang_verify::lang::funnel_v2::{
    BlameTarget, CtClaim, FailureKind, GateFailure, GateId, GateResult, HarnessSubmission,
    PackageSnapshot, ProofLaneSubmission, RepairLane, SidecarDischarge, StageOutcome,
    SubmissionLane, UbObservation, collect_q0_observations, harness_submission,
    q7_six_tuple_discipline,
};
use serde::Serialize;

use crate::CliError;
use crate::comparator_gate::ComparatorRun;
use crate::refine_cmd::PackageTie;
use crate::v2_pkg::LoadedPackage;

/// Detail prefix of a gate that received no evidence.
const MISSING: &str = "no adequacy evidence supplied (fail closed)";

/// Mutants drawn per origin for `Q5`.
const MUTANTS_PER_ORIGIN: usize = 16;

/// Waiver reference date: no waivers are accepted by the CLI harness.
const NO_WAIVERS_DATE: &str = "1970-01-01";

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

    /// Whether the command line makes a constant-time claim.
    #[must_use]
    pub fn is_requested(&self) -> bool {
        !self.secrets.is_empty() || self.disclosure.is_some()
    }

    /// Claim on the implementation machine of `refinement`, `Ok(None)` when no input names a
    /// secret or a disclosure for it.
    ///
    /// # Errors
    /// Returns the `Q6` failure of a claim without a machine or a disclosure function.
    fn claim(&self, core: &CoreProgram, refinement: &str) -> Result<Option<CtClaim>, GateFailure> {
        let machine = core
            .refinements
            .iter()
            .find(|r| r.name == refinement)
            .and_then(|r| machine_of(&r.impl_ty));
        let configured = machine.and_then(|m| self.secret_tapes.get(m));
        if !self.is_requested() && configured.is_none() {
            return Ok(None);
        }
        let absent = |why: &str| {
            GateFailure::new(
                GateId::Q6,
                BlameTarget::SpecContract,
                format!("{MISSING}: {why}"),
            )
        };
        let Some(machine) = machine else {
            return Err(absent(&format!(
                "the implementation of `{refinement}` is a generic instance, which Q6 cannot run"
            )));
        };
        let disclosure_fn = if let Some(name) = &self.disclosure {
            name.clone()
        } else {
            let mut transparent = core.fns.iter().filter(|f| f.is_transparent);
            match (transparent.next(), transparent.next()) {
                (Some(f), None) => f.name.clone(),
                _ => {
                    return Err(absent(&format!(
                        "secrets of `{machine}` are declared, but no single `transparent fn` gives the disclosure; pass --disclosure <fn>"
                    )));
                }
            }
        };
        Ok(Some(CtClaim {
            disclosure_fn,
            machine: Some(machine.to_owned()),
            secrets: self
                .secrets
                .iter()
                .chain(configured.into_iter().flatten())
                .cloned()
                .collect(),
        }))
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
    /// Both report `passed` or `skipped` when nothing requests them.
    pub fn undecided(&self) -> impl Iterator<Item = &GateView> {
        self.gates.iter().filter(|g| {
            [GateId::D0, GateId::Q6]
                .iter()
                .any(|id| g.gate == id.code())
                && matches!(g.status, "missing" | "failed")
        })
    }
}

/// `Q7` evidence of the package's own gate: the second trusted-harness run and the 6-tuple of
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
    /// The gate is attached but `Q7` is only computed by `kayo sign-off --crdt-dir`.
    Deferred,
    /// Harness evidence.
    Harness(&'a Q7Evidence),
}

fn is_missing(f: &GateFailure) -> bool {
    f.detail.starts_with(MISSING) || f.kind == FailureKind::Inconclusive
}

fn missing(gate: GateId, why: &str) -> GateResult {
    Err(GateFailure::new(
        gate,
        BlameTarget::SpecContract,
        format!("{MISSING}: {why}"),
    ))
}

/// Reachability label that `D0` and `Q6` write before a counterexample.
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

/// Builds the `Q7` evidence of an accepted package gate at `gate_dir` by a second paranoid
/// trusted-harness run: the claim carries only the lane, the judged 6-tuple, and the sidecar
/// statuses the judged run reported; the changed files are diffed against the fresh emission
/// in `tie`.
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
        harness_submission(gate_dir, &baseline, &claim)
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
                "Q7 is recomputed by a second paranoid trusted-harness run in `kayo sign-off --crdt-dir`",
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

/// Effects of `refinement`'s [`SliceProfile::TrustLedger`] slice reached by a `HOOK_EXEC` edge.
fn executed_hooks(pkg: &LoadedPackage, refinement: &str) -> Vec<String> {
    let root: DeclKey = (DeclNamespace::Refinement, refinement.to_owned());
    pkg.table
        .reach(&[root], SliceProfile::TrustLedger.follows())
        .into_iter()
        .filter(|(k, e)| k.0 == DeclNamespace::Effect && e.contains(EdgeSet::HOOK_EXEC))
        .map(|(k, _)| k.1)
        .collect()
}

fn q2_result(pkg: &LoadedPackage, refinement: &str) -> GateResult {
    let hooks = executed_hooks(pkg, refinement);
    if hooks.is_empty() {
        return Ok(StageOutcome::Skipped {
            reason: format!(
                "vacuously exempt: the TrustLedger slice of `{refinement}` executes no hook (no HOOK_EXEC edge), so there is no hook tape to compare"
            ),
        });
    }
    missing(
        GateId::Q2,
        &format!(
            "`{refinement}` executes hook(s) {hooks:?}; hook-tape parity needs FullCassette tapes of at least two legs, which the CLI does not record"
        ),
    )
}

pub(crate) fn machine_of(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named(n, args) if args.is_empty() => Some(n),
        _ => None,
    }
}

/// Call script of a witness trace `Machine::init(..).r1(a..).r2(b..)`: its rule calls with their
/// rendered arguments, or `None` when `body` is not a direct call chain.
fn call_script(body: &Expr, machine: &str) -> Option<Vec<String>> {
    let trace = CoreTy::Trace(MachineRef::plain(machine.to_owned()));
    if body.ty() != &trace {
        return None;
    }
    let mut script = Vec::new();
    let mut cur = body;
    while let Expr::MethodCall {
        base,
        method,
        args,
        result_ty,
    } = cur
    {
        if result_ty != &trace {
            return None;
        }
        script.push(format!("{method}{args:?}"));
        cur = base;
    }
    if cur.ty() != &trace {
        return None;
    }
    script.reverse();
    Some(script)
}

/// Paired `CoreEval` runs of every implementation witness trace with every specification
/// witness trace of the same call script.
fn ub_observations(
    core: &CoreProgram,
    refinement: &str,
    interner: &mut CodeInterner,
) -> Vec<UbObservation> {
    let Some(r) = core.refinements.iter().find(|r| r.name == refinement) else {
        return Vec::new();
    };
    let (Some(imp), Some(spec)) = (machine_of(&r.impl_ty), machine_of(&r.spec_ty)) else {
        return Vec::new();
    };
    let scripts = |machine: &str| -> Vec<(String, Vec<String>)> {
        core.tests
            .iter()
            .filter_map(|t| call_script(&t.body, machine).map(|s| (t.name.clone(), s)))
            .collect()
    };
    let (imp_tests, spec_tests) = (scripts(imp), scripts(spec));
    if imp_tests.is_empty() || spec_tests.is_empty() {
        return Vec::new();
    }
    let outcomes: BTreeMap<String, EvalOutcome> =
        eval_program_all_tests(core).into_iter().collect();
    let mut out = Vec::new();
    for (it, script) in &imp_tests {
        for (st, _) in spec_tests.iter().filter(|(_, s)| s == script) {
            let (Some(i), Some(s)) = (outcomes.get(it), outcomes.get(st)) else {
                continue;
            };
            out.push(UbObservation {
                case: format!("{it} ~ {st}"),
                spec: s.to_kayo_run(interner),
                impl_run: i.to_kayo_run(interner),
            });
        }
    }
    out
}

/// Runs `Q0`–`Q7` for every refinement in `refinements` of `pkg` on live evidence; `roots` are
/// the slice roots of the package's Lean emission.
#[must_use]
pub fn run_adequacy(
    pkg: &LoadedPackage,
    roots: &[DeclKey],
    refinements: &[String],
    ct: &CtInputs,
    q7: &Q7Source<'_>,
) -> Vec<AdequacyView> {
    if refinements.is_empty() {
        return Vec::new();
    }
    let core = &pkg.core;
    let lean_slice = core.try_slice(roots, SliceProfile::Lean).ok();
    let rich = eval_program_all_tests_with_rich_coverage(core, &BTreeMap::new());
    let mut non_vacuity = non_vacuity_evidence(core, &rich, &[], false, &BTreeSet::new());
    let mut z3_failure = None;
    if z3_available() {
        match prove_core_laws_with_z3(core) {
            Ok(report) => non_vacuity.z3_laws = report.laws,
            Err(e) => {
                z3_failure = Some(GateFailure::new(
                    GateId::Q1,
                    BlameTarget::Toolchain,
                    format!("Z3 law verdicts are unavailable, so law non-vacuity is unverified: {e}"),
                ));
            }
        }
    }
    refinements
        .iter()
        .map(|name| {
            let (observations, q0_failure): (_, Option<GateFailure>) =
                match collect_q0_observations(core, name) {
                    Ok(samples) => (Some(samples), None),
                    Err(f) => (None, Some(f)),
                };
            let mutation = MutationScope::for_refinement(core, name)
                .map(|scope| run_scoped_mutation_kills(core, &scope, MUTANTS_PER_ORIGIN));
            let mut interner = CodeInterner::new();
            let ub = ub_observations(core, name, &mut interner);
            let (ct, q6_failure) = match ct.claim(core, name) {
                Ok(claim) => (claim, None),
                Err(f) => (None, Some(f)),
            };
            let audit = run_adequacy_v2(&AdequacyAuditInputs {
                core,
                refinement: name.clone(),
                observations,
                non_vacuity: Some(non_vacuity.clone()),
                hook_tapes: None,
                interner,
                ub: Some(ub),
                rich: Some(&rich),
                fuzz_hits: BTreeSet::new(),
                z3_dead: BTreeMap::new(),
                waivers: Vec::new(),
                today: NO_WAIVERS_DATE.to_owned(),
                mutation,
                ct,
                submission: None,
            });
            let mut results = audit.report.results;
            for (gate, slot) in &mut results {
                match gate {
                    GateId::Q0 => {
                        if let Some(f) = &q0_failure {
                            *slot = Err(f.clone());
                        }
                    }
                    GateId::Q1 => {
                        if let Some(f) = &z3_failure {
                            *slot = Err(f.clone());
                        }
                    }
                    GateId::Q2 => *slot = q2_result(pkg, name),
                    GateId::Q6 => {
                        if let Some(f) = &q6_failure {
                            *slot = Err(f.clone());
                        }
                    }
                    GateId::Q7 => *slot = q7_result(lean_slice.as_ref(), q7),
                    _ => {}
                }
            }
            let gates: Vec<GateView> = results.iter().map(|(g, r)| view(*g, r)).collect();
            AdequacyView {
                refinement: name.clone(),
                complete: results.iter().all(|(_, r)| r.is_ok()),
                contract_violation: results.iter().any(|(_, r)| is_contract_violation(r)),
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

/// Runs Z3 over every non-premise law of the [`SliceProfile::Z3`] slice of `roots` (top level,
/// `law_group` members and `abi` laws): a refuted or vacuous law, a law whose non-vacuity Z3
/// could not establish, a Z3 error, or an unavailable Z3 makes the result incomplete.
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
        return fail(laws, "Z3 is unavailable, so no law is checked for refutation or vacuity".to_owned());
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

#[cfg(test)]
mod tests {
    use super::*;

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
        let obs = ub_observations(&core, "NegRefinesBase", &mut interner);
        let cases: Vec<&str> = obs.iter().map(|o| o.case.as_str()).collect();
        assert_eq!(
            cases,
            ["n1 ~ b1", "n1 ~ b2"],
            "n0 has no spec witness of its script"
        );
        assert!(ub_observations(&core, "Missing", &mut interner).is_empty());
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
        let views = run_adequacy(&pkg, &roots, &[name], &ct, &Q7Source::NoGate);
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
        let unclaimed = q6(VAULT, None, &[]);
        assert_eq!(unclaimed.detail, "constant time not claimed");
        let other = "[hillclimb]\nsecret_tapes = { Spec = ['key'] }\n";
        assert_eq!(
            q6(VAULT, Some(other), &[]).detail,
            "constant time not claimed"
        );
    }

    #[test]
    fn q6_without_a_disclosure_or_a_compared_run_is_missing() {
        if !z3_available() {
            return;
        }
        let secrets = ["key".to_owned()];
        let undisclosed = q6(&VAULT.replace("transparent ", ""), None, &secrets);
        assert_eq!(undisclosed.status, "missing", "{undisclosed:?}");
        assert!(
            undisclosed.detail.contains("--disclosure"),
            "{undisclosed:?}"
        );
        let disabled = VAULT.replace(
            "ok: _ => if (k == g) { true } else { false } }",
            "ok: _ => k == g } where { requires false; }",
        );
        let g = q6(&disabled, None, &secrets);
        assert_eq!(g.status, "missing", "{g:?}");
        assert!(
            g.detail.starts_with("inconclusive: 0 two-run probes"),
            "{g:?}"
        );
    }

    #[test]
    fn a_requested_gate_without_a_verdict_is_undecided() {
        let undecided = |gate: GateId, result: GateResult| {
            let mut a = AdequacyView {
                refinement: "R".to_owned(),
                gates: Vec::new(),
                complete: true,
                contract_violation: false,
            };
            a.prepend(gate, &result);
            assert!(!a.contract_violation);
            a.undecided().count()
        };
        let unknown = |gate| Err(GateFailure::inconclusive(gate, "0 probes compared"));
        let broken = Err(GateFailure::new(
            GateId::D0,
            BlameTarget::Toolchain,
            "the probe program does not seal",
        ));
        let skipped = Ok(StageOutcome::Skipped {
            reason: "no map".to_owned(),
        });
        assert_eq!(undecided(GateId::D0, unknown(GateId::D0)), 1);
        assert_eq!(undecided(GateId::Q6, unknown(GateId::Q6)), 1);
        assert_eq!(undecided(GateId::Q6, missing(GateId::Q6, "no disclosure")), 1);
        assert_eq!(undecided(GateId::D0, broken), 1);
        assert_eq!(undecided(GateId::D0, skipped), 0);
        assert_eq!(undecided(GateId::Q7, missing(GateId::Q7, "no gate")), 0);
    }
}
