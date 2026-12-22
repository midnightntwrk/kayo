//! Live `Q0`–`Q7` adequacy gates for `kayo refine` and `kayo sign-off`.
//!
//! The evidence is computed by the CLI from the elaborated package, never supplied by the
//! caller: `Q0` projects the specification's witness traces through `observes`, `Q1` and `Q4`
//! use the rich coverage of the package's own `test` corpus (plus Z3 law verdicts when Z3 is
//! available), and `Q5` kills scoped mutants of the refinement against that corpus. Gates whose
//! evidence the CLI cannot produce (`Q2` hook tapes, `Q3` paired runs, `Q7` without a frozen
//! submission) report `missing` and fail closed for a CRDT sign-off.
//!
//! A failure routed to [`RepairLane::ContractEdit`] (the `.kayo` contract, implementation, or
//! refinement map is wrong) rejects the run.

use std::collections::{BTreeMap, BTreeSet};

use kayo_dsl::lang::audit::adequacy_v2::{
    AdequacyAuditInputs, non_vacuity_evidence, run_adequacy_v2,
};
use kayo_dsl::lang::core_eval::eval_program_all_tests_with_rich_coverage;
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::hillclimb::{MutationScope, run_scoped_mutation_kills};
use kayo_dsl::lang::prove::{prove_core_laws_with_z3, z3_available};
use kayo_dsl::lang::val::CodeInterner;
use kayo_lang_verify::lang::funnel_v2::{
    GateFailure, GateId, GateResult, RepairLane, StageOutcome, collect_q0_observations,
};
use serde::Serialize;

/// Detail of a gate that received no evidence.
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
            status: if f.detail == MISSING { "missing" } else { "failed" },
            lane: Some(format!("{:?}", f.route())),
            blame: Some(format!("{:?}", f.blame)),
            detail: f.detail.clone(),
            witness: f.witness.clone(),
        },
    }
}

fn is_contract_violation(result: &GateResult) -> bool {
    matches!(result, Err(f) if f.detail != MISSING && f.route() == RepairLane::ContractEdit)
}

/// Runs `Q0`–`Q7` for every refinement in `refinements` on live evidence from `core`.
#[must_use]
pub fn run_adequacy(core: &CoreProgram, refinements: &[String]) -> Vec<AdequacyView> {
    if refinements.is_empty() {
        return Vec::new();
    }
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
            let audit = run_adequacy_v2(&AdequacyAuditInputs {
                core,
                refinement: name.clone(),
                observations,
                non_vacuity: Some(non_vacuity.clone()),
                hook_tapes: None,
                interner: CodeInterner::new(),
                ub: None,
                rich: Some(&rich),
                fuzz_hits: BTreeSet::new(),
                z3_dead: BTreeMap::new(),
                waivers: Vec::new(),
                today: NO_WAIVERS_DATE.to_owned(),
                mutation,
                ct: None,
                submission: None,
            });
            let mut results = audit.report.results;
            if let Some(f) = q0_failure
                && let Some((_, slot)) = results.iter_mut().find(|(g, _)| *g == GateId::Q0)
            {
                *slot = Err(f);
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
