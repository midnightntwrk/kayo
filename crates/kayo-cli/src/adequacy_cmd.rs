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
//! - `Q5` kills scoped mutants of the refinement against that corpus. A refinement without a
//!   `map` has no relation mutants, so its relation population is exempt and only the
//!   specification (100%) and implementation floors apply;
//! - `Q7` runs only for `kayo sign-off --crdt-dir` on the package's own gate: a second paranoid
//!   trusted-harness run ([`harness_submission`]) diffs the gate against the fresh emission the
//!   gate is tied to, must recompute the 6-tuple of the judged run, and must be the emission of
//!   the package's Lean slice ([`HarnessSubmission::tie_to_core`]).
//!
//! Gates without evidence report `missing` and fail closed for a CRDT sign-off. A failure routed
//! to [`RepairLane::ContractEdit`] (the `.kayo` contract, implementation, or refinement map is
//! wrong) rejects the run.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use kayo_cas_core::v2::EdgeSet;
use kayo_dsl::lang::audit::adequacy_v2::{
    AdequacyAuditInputs, non_vacuity_evidence, run_adequacy_v2,
};
use kayo_dsl::lang::backend::lean::audit::PremiseStatus;
use kayo_dsl::lang::cache::FrozenSixTuple;
use kayo_dsl::lang::core_eval::{
    eval_program_all_tests, eval_program_all_tests_with_rich_coverage,
};
use kayo_dsl::lang::core_ir::{CoreProgram, CoreTy, DeclKey, DeclNamespace, Expr, TypeExpr};
use kayo_dsl::lang::hillclimb::{MutationScope, run_scoped_mutation_kills};
use kayo_dsl::lang::prove::{prove_core_laws_with_z3, z3_available};
use kayo_dsl::lang::slice::SliceProfile;
use kayo_dsl::lang::val::{CodeInterner, EvalOutcome};
use kayo_lang_verify::lang::funnel_v2::{
    BlameTarget, GateFailure, GateId, GateResult, HarnessSubmission, IMPL_KILL_FLOOR_PERCENT,
    MutantOrigin, PackageSnapshot, ProofLaneSubmission, RepairLane, SidecarDischarge, StageOutcome,
    SubmissionLane, UbObservation, collect_q0_observations, harness_submission,
    q7_six_tuple_discipline,
};
use serde::Serialize;

use crate::comparator_gate::ComparatorRun;
use crate::refine_cmd::PackageTie;
use crate::v2_pkg::LoadedPackage;

/// Detail prefix of a gate that received no evidence.
const MISSING: &str = "no adequacy evidence supplied (fail closed)";

/// Mutants drawn per origin for `Q5`.
const MUTANTS_PER_ORIGIN: usize = 16;

/// Waiver reference date: no waivers are accepted by the CLI harness.
const NO_WAIVERS_DATE: &str = "1970-01-01";

/// Outcome of one adequacy gate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GateView {
    /// `Q0` … `Q7`.
    pub gate: String,
    /// `passed`, `skipped`, `failed`, or `missing`.
    pub status: &'static str,
    /// Repair lane of a failure.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lane: Option<String>,
    /// Blamed artifact of a failure.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub blame: Option<String>,
    /// Evidence summary or diagnostic.
    pub detail: String,
    /// Witness of a failure.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness: Option<String>,
}

/// Adequacy outcome of one refinement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AdequacyView {
    /// Refinement name.
    pub refinement: String,
    /// Gates in `Q0`…`Q7` order.
    pub gates: Vec<GateView>,
    /// Whether every gate passed (or was skipped because nothing is claimed).
    pub complete: bool,
    /// Whether some gate failed in the contract-edit lane.
    pub contract_violation: bool,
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
    f.detail.starts_with(MISSING)
}

fn missing(gate: GateId, why: &str) -> GateResult {
    Err(GateFailure::new(
        gate,
        BlameTarget::SpecContract,
        format!("{MISSING}: {why}"),
    ))
}

fn view(gate: GateId, result: &GateResult) -> GateView {
    match result {
        Ok(StageOutcome::Passed { evidence }) => GateView {
            gate: gate.code().to_owned(),
            status: "passed",
            lane: None,
            blame: None,
            detail: evidence.clone(),
            witness: None,
        },
        Ok(StageOutcome::Skipped { reason }) => GateView {
            gate: gate.code().to_owned(),
            status: "skipped",
            lane: None,
            blame: None,
            detail: reason.clone(),
            witness: None,
        },
        Err(f) => GateView {
            gate: gate.code().to_owned(),
            status: if is_missing(f) { "missing" } else { "failed" },
            lane: Some(format!("{:?}", f.route())),
            blame: Some(format!("{:?}", f.blame)),
            detail: f.detail.clone(),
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

fn machine_of(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named(n, args) if args.is_empty() => Some(n),
        _ => None,
    }
}

/// Call script of a witness trace `Machine::init(..).r1(a..).r2(b..)`: its rule calls with their
/// rendered arguments, or `None` when `body` is not a direct call chain.
fn call_script(body: &Expr, machine: &str) -> Option<Vec<String>> {
    let trace = CoreTy::Trace(machine.to_owned());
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

/// `Q5` of a refinement without a `map`: it has no relation mutants, so the relation
/// population is exempt and only the specification (all killed, already checked before the
/// relation population) and implementation floors apply.
fn q5_without_map(
    core: &CoreProgram,
    refinement: &str,
    result: GateResult,
    mutation: Option<&BTreeMap<MutantOrigin, kayo_dsl::lang::hillclimb::MutationKillReport>>,
) -> GateResult {
    let has_map = core
        .refinements
        .iter()
        .any(|r| r.name == refinement && r.map_expr.is_some());
    let empty_relation = matches!(
        &result,
        Err(f) if f.witness.as_deref() == Some("Relation") && f.detail.starts_with("no Relation mutants")
    );
    let (false, true, Some(reports)) = (has_map, empty_relation, mutation) else {
        return result;
    };
    let fail = |blame, detail: String| Err(GateFailure::new(GateId::Q5, blame, detail));
    let Some(imp) = reports.get(&MutantOrigin::Impl) else {
        return fail(
            BlameTarget::ImplCode,
            "no Impl mutants were evaluated; an empty mutation scope fails closed".to_owned(),
        );
    };
    let open = imp.survived.len() + imp.inconclusive.len();
    if imp.total == 0 || imp.killed + open != imp.total {
        return fail(
            BlameTarget::Toolchain,
            format!(
                "Impl kill counts are empty or inconsistent: {} killed + {open} open of {}",
                imp.killed, imp.total
            ),
        );
    }
    if imp.killed * 100 < IMPL_KILL_FLOOR_PERCENT * imp.total {
        return fail(
            BlameTarget::SpecContract,
            format!(
                "implementation mutant kill rate {}/{} is below {IMPL_KILL_FLOOR_PERCENT}%",
                imp.killed, imp.total
            ),
        );
    }
    let spec = reports.get(&MutantOrigin::Spec);
    Ok(StageOutcome::Passed {
        evidence: format!(
            "spec {}/{}, relation exempt (refinement `{refinement}` declares no `map`), impl {}/{} killed",
            spec.map_or(0, |s| s.killed),
            spec.map_or(0, |s| s.total),
            imp.killed,
            imp.total
        ),
    })
}

/// Runs `Q0`–`Q7` for every refinement in `refinements` of `pkg` on live evidence; `roots` are
/// the slice roots of the package's Lean emission.
#[must_use]
pub fn run_adequacy(
    pkg: &LoadedPackage,
    roots: &[DeclKey],
    refinements: &[String],
    q7: &Q7Source<'_>,
) -> Vec<AdequacyView> {
    if refinements.is_empty() {
        return Vec::new();
    }
    let core = &pkg.core;
    let lean_slice = core.try_slice(roots, SliceProfile::Lean).ok();
    let rich = eval_program_all_tests_with_rich_coverage(core, &BTreeMap::new());
    let mut non_vacuity = non_vacuity_evidence(core, &rich, &[], false, &BTreeSet::new());
    if z3_available()
        && let Ok(report) = prove_core_laws_with_z3(core)
    {
        non_vacuity.z3_laws = report.laws;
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
                mutation: mutation.clone(),
                ct: None,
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
                    GateId::Q2 => *slot = q2_result(pkg, name),
                    GateId::Q5 => {
                        *slot = q5_without_map(core, name, slot.clone(), mutation.as_ref());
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
}
