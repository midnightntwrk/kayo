#![forbid(unsafe_code)]
//! Kayo v2 contract adequacy audit: runs the `Q0`–`Q7` gate kernels of
//! [`kayo_lang_verify::lang::funnel_v2`] over audit-engine evidence.
//!
//! - `Q1` consumes [`super::law_antecedents`] (`law_antecedent::<law>` obligations, Z3 verdicts,
//!   committed-rule witnesses);
//! - `Q4` builds the unified branch universe of the refinement's Z3 slice, credits rich-coverage
//!   and fuzzer hits, and exports the Stage 5 `kayo-fuzz` handoff;
//! - `Q5` reuses [`super::mutant_dominators`] to attach Ammann/Kurtz dominator summaries and to
//!   report the highest-leverage surviving mutant as the witness.

use std::collections::{BTreeMap, BTreeSet};

use kayo_lang_verify::lang::funnel_v2::{
    AdequacyInputs, AdequacyReport, BlameTarget, BranchUniverse, CoverageFloorReport, CtClaim, DeadBranchProof,
    GateFailure, GateId, GateResult, HarnessSubmission, HookTapeLeg, MutantOrigin,
    MutationKillCounts, NonVacuityEvidence, ObservationSample, RelationMutants, Stage5Handoff,
    UbObservation,
    Waiver, branch_universe, classify_branches, hits_from_rich_coverage, q5_mutation_kills,
    run_adequacy_gates,
};

use super::law_antecedents::evaluate_law_antecedent_obligations;
use super::mutant_dominators::{
    build_dominator_summary, kill_matrix_of, leverage_ordered_survivors, rank_surviving_mutants,
};
use crate::lang::core_eval::{
    eval_fn_with_rich_coverage, eval_program_all_tests_with_rich_coverage,
};
use crate::lang::core_ir::{CoreProgram, DeclNamespace};
use crate::lang::coverage::RichCaseCoverage;
use crate::lang::hillclimb::{MutantDominatorSummary, MutationKillReport};
use crate::lang::val::{CodeInterner, Val};

/// `Q5` result with per-origin dominator accounting.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutationAdequacy {
    /// Gate result; a failure's witness is the highest-leverage survivor of its origin.
    pub result: GateResult,
    /// Ammann/Kurtz dominator summary per origin.
    pub dominators: BTreeMap<MutantOrigin, MutantDominatorSummary>,
    /// Surviving mutants per origin in leverage order.
    pub leverage_survivors: BTreeMap<MutantOrigin, Vec<String>>,
}

/// `Q5` over scoped kill reports (see `hillclimb::run_scoped_mutation_kills`) under the
/// `relation` population policy of the audited refinement.
#[must_use]
pub fn q5_with_dominators(
    reports: &BTreeMap<MutantOrigin, MutationKillReport>,
    relation: RelationMutants,
) -> MutationAdequacy {
    let mut dominators = BTreeMap::new();
    let mut leverage_survivors = BTreeMap::new();
    for (origin, report) in reports {
        let mut survivors = report.survived.clone();
        survivors.extend(report.inconclusive.keys().cloned());
        let ranking =
            rank_surviving_mutants(&[], &survivors, &report.coverage_lies, &report.unreached);
        let (matrix, complete) = kill_matrix_of(report);
        dominators.insert(
            *origin,
            build_dominator_summary(&matrix, &complete, &ranking),
        );
        leverage_survivors.insert(
            *origin,
            leverage_ordered_survivors(&ranking)
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>(),
        );
    }
    let counts: BTreeMap<MutantOrigin, MutationKillCounts> = reports
        .iter()
        .map(|(o, r)| (*o, MutationKillCounts::from(r)))
        .collect();
    let result = q5_mutation_kills(&counts, relation).map_err(|mut f: GateFailure| {
        let origin = leverage_survivors
            .iter()
            .find(|(_, ids)| f.witness.as_ref().is_some_and(|w| ids.contains(w)))
            .map(|(o, _)| *o);
        if let Some(best) = origin
            .and_then(|o| leverage_survivors.get(&o))
            .and_then(|ids| ids.first())
        {
            f.witness = Some(best.clone());
        }
        f
    });
    let fault = reports.values().find_map(|r| r.soundness_faults.first_key_value());
    let result = match fault {
        Some((mutant, reason)) => Err(GateFailure::new(
            GateId::Q5,
            BlameTarget::Toolchain,
            format!("replaying `{mutant}` has a soundness fault: {reason}"),
        )),
        None => result,
    };
    MutationAdequacy {
        result,
        dominators,
        leverage_survivors,
    }
}

/// `Q1` evidence from the audit engine: evaluates the `law_antecedent::<law>` obligations of
/// `core` against `rich` and the Z3 rows (`z3_checked` = Z3 actually ran), minus `waived`.
#[must_use]
pub fn non_vacuity_evidence(
    core: &CoreProgram,
    rich: &RichCaseCoverage,
    z3_laws: &[super::ProofLawRow],
    z3_checked: bool,
    waived: &BTreeSet<String>,
) -> NonVacuityEvidence {
    evaluate_law_antecedent_obligations(core, rich, z3_laws, z3_checked)
        .to_non_vacuity_evidence(waived, z3_laws, rich)
}

/// One Stage 5 fuzz input: a function of the audited program and its arguments.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FuzzCase {
    /// Entry function.
    pub function: String,
    /// Arguments.
    pub args: Vec<Val>,
}

/// Rich coverage of `core`'s `test` corpus plus the replay of every fuzz case.
fn replayed_coverage(core: &CoreProgram, fuzz: &BTreeSet<FuzzCase>) -> RichCaseCoverage {
    let hooks = BTreeMap::new();
    let mut rich = eval_program_all_tests_with_rich_coverage(core, &hooks);
    for case in fuzz {
        let (_, cov) = eval_fn_with_rich_coverage(core, &case.function, case.args.clone(), &hooks);
        rich.merge(&cov);
    }
    rich
}

/// Audit-engine evidence for [`run_adequacy_v2`]. A missing input fails its gate closed.
#[derive(Debug, Clone)]
pub struct AdequacyAuditInputs<'a> {
    /// Sealed program containing the refinement.
    pub core: &'a CoreProgram,
    /// Refinement under audit.
    pub refinement: String,
    /// `Q0` witnesses.
    pub observations: Option<Vec<ObservationSample>>,
    /// `Q1` evidence (see [`non_vacuity_evidence`]).
    pub non_vacuity: Option<NonVacuityEvidence>,
    /// `Q2` tapes.
    pub hook_tapes: Option<Vec<HookTapeLeg>>,
    /// `Q3` code interner.
    pub interner: CodeInterner,
    /// `Q3` runs.
    pub ub: Option<Vec<UbObservation>>,
    /// Whether `Q4` coverage is evaluated (`None` = no coverage evidence). The coverage itself
    /// is never taken from the caller: it is recomputed from `core`'s own `test` corpus.
    pub rich: Option<&'a RichCaseCoverage>,
    /// `Q4` Stage 5 fuzz inputs. Each is replayed against `core`; only the branches a replay
    /// witnesses are credited.
    pub fuzz_hits: BTreeSet<FuzzCase>,
    /// `Q4` branch IDs → `verify_dead_branch_with_z3` proofs (re-validated against the universe).
    pub z3_dead: BTreeMap<String, DeadBranchProof>,
    /// `Q4` `trust-ledger.toml` waivers.
    pub waivers: Vec<Waiver>,
    /// `Q4` waiver reference date (`YYYY-MM-DD`).
    pub today: String,
    /// `Q5` scoped kill reports.
    pub mutation: Option<BTreeMap<MutantOrigin, MutationKillReport>>,
    /// `Q6` claim (`None` = constant time not claimed).
    pub ct: Option<CtClaim>,
    /// `Q7` submission observed by the trusted harness.
    pub submission: Option<HarnessSubmission>,
}

/// Result of [`run_adequacy_v2`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdequacyAuditV2 {
    /// Per-gate results.
    pub report: AdequacyReport,
    /// Unified branch universe of the refinement's Z3 slice.
    pub universe: BranchUniverse,
    /// `Q4` classification, when coverage evidence was supplied.
    pub coverage: Option<CoverageFloorReport>,
    /// `Q5` dominator accounting, when kill reports were supplied.
    pub mutation: Option<MutationAdequacy>,
}

impl AdequacyAuditV2 {
    /// First failing gate.
    #[must_use]
    pub fn gate_failure(&self) -> Option<&GateFailure> {
        self.report.first_failure()
    }

    /// Stage 5 `kayo-fuzz` handoff of uncovered branches.
    #[must_use]
    pub fn stage5_handoff(&self) -> Option<&Stage5Handoff> {
        self.coverage.as_ref().map(|c| &c.handoff)
    }
}

/// Runs `Q0`–`Q7` for one refinement.
#[must_use]
pub fn run_adequacy_v2(inputs: &AdequacyAuditInputs<'_>) -> AdequacyAuditV2 {
    let universe = branch_universe(
        inputs.core,
        &[(DeclNamespace::Refinement, inputs.refinement.clone())],
    );
    let coverage = inputs.rich.map(|_| {
        let hits = hits_from_rich_coverage(
            &universe,
            &replayed_coverage(inputs.core, &inputs.fuzz_hits),
        );
        classify_branches(
            &universe,
            &hits,
            &inputs.z3_dead,
            &inputs.waivers,
            &inputs.today,
        )
    });
    let relation = RelationMutants::of(inputs.core, &inputs.refinement);
    let mutation = inputs
        .mutation
        .as_ref()
        .map(|reports| q5_with_dominators(reports, relation));
    let gate_inputs = AdequacyInputs {
        core: inputs.core,
        refinement: inputs.refinement.clone(),
        observations: inputs.observations.clone(),
        non_vacuity: inputs.non_vacuity.clone(),
        hook_tapes: inputs.hook_tapes.clone(),
        interner: inputs.interner.clone(),
        ub: inputs.ub.clone(),
        coverage: coverage.clone(),
        mutation: inputs.mutation.as_ref().map(|reports| {
            reports
                .iter()
                .map(|(o, r)| (*o, MutationKillCounts::from(r)))
                .collect()
        }),
        ct: inputs.ct.clone(),
        submission: inputs.submission.clone(),
    };
    let mut report = run_adequacy_gates(&gate_inputs);
    if let Some(m) = &mutation
        && let Some((_, slot)) = report.results.iter_mut().find(|(g, _)| *g == GateId::Q5)
    {
        slot.clone_from(&m.result);
    }
    AdequacyAuditV2 {
        report,
        universe,
        coverage,
        mutation,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_eval::eval_program_all_tests_with_rich_coverage;
    use crate::lang::hillclimb::{MutationScope, run_scoped_mutation_kills};
    use kayo_lang_verify::lang::funnel_v2::BlameTarget;

    fn elaborate(src: &str) -> CoreProgram {
        kayo_lang_eval::lang::elaborate_spec(src).unwrap_or_else(|e| panic!("elaborate: {e:?}"))
    }

    const COUNTER: &str = r"
pub abi CounterAbi {
    fn value() -> U64;
    rule tick();
}
pub machine SpecCounter : CounterAbi [] {
    tapes { n: U64 }
    rule tick() {
        n: v => v + 1,
    }
    rule value() -> U64 {
        n: v,
    } where {
        v
    }
}
pub machine ImplCounter : CounterAbi [] {
    tapes { n: U64, shadow: U64 }
    rule tick() {
        n: v => if (v < 1000) { v + 1 } else { v },
        shadow: s => s + 2,
    } where {
        requires v < 2000;
    }
    rule value() -> U64 {
        n: v,
    } where {
        v
    }
}
refinement ImplRefinesSpec : ImplCounter => SpecCounter {
    observes = { value };
}
fn bump(x: U8) -> U8 { if (x < 255) { x + 1 } else { x } }
law bump_grows: forall x: U8. bump(x) < 255 ==> x < bump(x);
";

    fn inputs<'a>(
        core: &'a CoreProgram,
        rich: Option<&'a RichCaseCoverage>,
    ) -> AdequacyAuditInputs<'a> {
        AdequacyAuditInputs {
            core,
            refinement: "ImplRefinesSpec".to_owned(),
            observations: None,
            non_vacuity: None,
            hook_tapes: None,
            interner: CodeInterner::new(),
            ub: None,
            rich,
            fuzz_hits: BTreeSet::new(),
            z3_dead: BTreeMap::new(),
            waivers: Vec::new(),
            today: "2026-12-23".to_owned(),
            mutation: None,
            ct: None,
            submission: None,
        }
    }

    #[test]
    fn q1_consumes_law_antecedent_obligations_and_rule_witnesses() {
        let core = elaborate(COUNTER);
        let mut rich = RichCaseCoverage::default();
        rich.fn_hits.insert("bump".to_owned(), 1);
        rich.rule_fired.insert("SpecCounter::tick".to_owned(), 2);
        rich.rule_fired.insert("ImplCounter::tick".to_owned(), 2);
        let eval = evaluate_law_antecedent_obligations(&core, &rich, &[], false);
        assert!(eval.eligible.contains("law_antecedent::bump_grows"));

        let evidence = non_vacuity_evidence(&core, &rich, &[], false, &BTreeSet::new());
        let mut i = inputs(&core, None);
        i.non_vacuity = Some(evidence);
        let audit = run_adequacy_v2(&i);
        let q1 = &audit.report.results[1];
        let f = q1.1.as_ref().expect_err("unverified antecedent fails Q1");
        assert_eq!(
            (f.gate, f.witness.as_deref()),
            (GateId::Q1, Some("law_antecedent::bump_grows"))
        );

        let waived = BTreeSet::from(["law_antecedent::bump_grows".to_owned()]);
        let evidence = non_vacuity_evidence(&core, &rich, &[], false, &waived);
        i.non_vacuity = Some(evidence);
        let f = run_adequacy_v2(&i).report.results[1]
            .1
            .clone()
            .expect_err("a waived antecedent still needs a Z3 non-vacuity verdict");
        assert_eq!(
            (f.blame, f.witness.as_deref()),
            (BlameTarget::Toolchain, Some("bump_grows"))
        );
        if !kayo_lang_verify::lang::prove::z3_available() {
            return;
        }
        let z3 = kayo_lang_verify::lang::prove::prove_core_laws_with_z3(&core).expect("z3");
        let with_z3 = |rich: &RichCaseCoverage| {
            let mut e = non_vacuity_evidence(&core, rich, &[], false, &waived);
            e.z3_laws.clone_from(&z3.laws);
            e
        };
        i.non_vacuity = Some(with_z3(&rich));
        assert!(
            run_adequacy_v2(&i).report.results[1].1.is_ok(),
            "{:?}",
            run_adequacy_v2(&i).report.results[1]
        );

        rich.rule_fired.remove("ImplCounter::tick");
        let evidence = with_z3(&rich);
        i.non_vacuity = Some(evidence);
        let audit = run_adequacy_v2(&i);
        let f = audit.report.results[1]
            .1
            .as_ref()
            .expect_err("unreachable impl");
        assert_eq!(f.blame, BlameTarget::ImplCode);
    }

    #[test]
    fn q4_uses_refinement_slice_rich_coverage_and_exports_stage5_handoff() {
        let mut rich = RichCaseCoverage::default();
        for r in [
            "SpecCounter::tick",
            "SpecCounter::value",
            "ImplCounter::tick",
            "ImplCounter::value",
        ] {
            rich.rule_fired.insert(r.to_owned(), 1);
            rich.rule_matched.insert(r.to_owned(), 1);
        }
        let core = elaborate(
            &COUNTER
                .replace(
                    "n: v => if (v < 1000) { v + 1 } else { v },",
                    "n: v => cap(v),",
                )
                .replace(
                    "fn bump(",
                    "fn cap(v: U64) -> U64 { if (v < 1000) { v + 1 } else { v } }\nfn bump(",
                ),
        );
        let mut i = inputs(&core, Some(&rich));
        let audit = run_adequacy_v2(&i);
        let ids: Vec<&str> = audit
            .universe
            .branches
            .iter()
            .map(|b| b.id.as_str())
            .collect();
        assert!(ids.contains(&"rule::ImplCounter::tick::reject"), "{ids:?}");
        let cap_else = *ids
            .iter()
            .find(|id| id.starts_with("fn_if::cap") && id.ends_with("::else"))
            .unwrap_or_else(|| panic!("the slice reaches `cap`: {ids:?}"));
        assert!(
            ids.iter().all(|id| !id.contains("bump")),
            "unrelated fns are sliced away: {ids:?}"
        );
        let f = audit.report.results[4]
            .1
            .as_ref()
            .expect_err("uncovered branches");
        assert_eq!(f.gate, GateId::Q4);
        let handoff = audit.stage5_handoff().expect("handoff");
        let open: BTreeSet<&str> = handoff.entries.iter().map(|e| e.branch.as_str()).collect();
        assert!(open.contains("rule::ImplCounter::tick::reject"), "{open:?}");
        assert!(
            open.contains("rule::SpecCounter::tick"),
            "caller-supplied coverage is never credited: {open:?}"
        );

        assert!(open.contains(cap_else), "{open:?}");

        i.fuzz_hits = BTreeSet::from([FuzzCase {
            function: "cap".to_owned(),
            args: vec![Val::Int(crate::lang::core_ir::IntWidth::U64, 5000)],
        }]);
        let audit = run_adequacy_v2(&i);
        let handoff = audit.stage5_handoff().expect("handoff");
        let replayed: BTreeSet<&str> = handoff.entries.iter().map(|e| e.branch.as_str()).collect();
        assert!(
            !replayed.contains(cap_else),
            "the replayed fuzz input witnesses the branch: {replayed:?}"
        );
        assert!(
            replayed.contains("rule::SpecCounter::tick"),
            "{replayed:?}"
        );
        assert!(audit.report.results[4].1.is_err());
    }

    #[test]
    fn q5_reports_highest_leverage_survivor_with_dominators() {
        let mut spec = MutationKillReport {
            total: 4,
            killed: 2,
            survived: vec![
                "spec::fn.a.binop-Eq-to-Ne".to_owned(),
                "spec::fn.a.binop-Lt-to-Gt".to_owned(),
            ],
            coverage_lies: vec!["spec::fn.a.binop-Lt-to-Gt".to_owned()],
            ..MutationKillReport::default()
        };
        spec.killed_by_all
            .insert("spec::fn.a.swap-if".to_owned(), vec!["t1".to_owned()]);
        spec.killed_by_all.insert(
            "spec::fn.a.flip-bool".to_owned(),
            vec!["t1".to_owned(), "t2".to_owned()],
        );
        spec.complete_kill_matrix_tags
            .insert("spec::fn.a.swap-if".to_owned());
        spec.complete_kill_matrix_tags
            .insert("spec::fn.a.flip-bool".to_owned());
        let reports = BTreeMap::from([(MutantOrigin::Spec, spec)]);
        let m = q5_with_dominators(&reports, RelationMutants::Required);
        let f = m.result.expect_err("spec survivors");
        assert_eq!(f.witness.as_deref(), Some("spec::fn.a.binop-Lt-to-Gt"));
        let d = &m.dominators[&MutantOrigin::Spec];
        assert_eq!(
            (
                d.dynamic_dominators,
                d.dynamic_subsumed,
                d.surviving_dominators
            ),
            (1, 1, 2)
        );
    }

    #[test]
    fn q5_end_to_end_with_scoped_core_mutants() {
        let core = elaborate(
            "fn spec_clamp(x: U8) -> U8 { if (x > 10) { 10 } else { x } }\n\
             fn impl_clamp(x: U8) -> U8 { if (x < 11) { x } else { 10 } }\n\
             fn clamp_rel(x: U8, y: U8) -> Bool { x == y }\n\
             test s3 { spec_clamp(3) }\ntest s20 { spec_clamp(20) }\n\
             test i3 { impl_clamp(3) }\ntest i20 { impl_clamp(20) }\n\
             test r_eq { clamp_rel(3, 3) }\ntest r_ne { clamp_rel(3, 4) }\n",
        );
        let mut scope = MutationScope {
            spec: BTreeSet::from([(DeclNamespace::Value, "spec_clamp".to_owned())]),
            relation: BTreeSet::new(),
            impl_decls: BTreeSet::from([(DeclNamespace::Value, "impl_clamp".to_owned())]),
        };
        let f = q5_with_dominators(
            &run_scoped_mutation_kills(&core, &scope, 16),
            RelationMutants::Required,
        )
            .result
            .expect_err("an empty relation scope fails closed");
        assert_eq!(f.blame, BlameTarget::RefinementMap);
        scope.relation = BTreeSet::from([(DeclNamespace::Value, "clamp_rel".to_owned())]);
        let reports = run_scoped_mutation_kills(&core, &scope, 16);
        let m = q5_with_dominators(&reports, RelationMutants::Required);
        assert!(m.result.is_ok(), "{:?}", m.result);
        assert!(m.dominators[&MutantOrigin::Spec].total_killed > 0);
        let rich = eval_program_all_tests_with_rich_coverage(&core, &BTreeMap::new());
        assert!(rich.fn_hits.contains_key("spec_clamp"));
    }

    #[test]
    fn q4_credits_only_verified_z3_dead_branch_proofs() {
        let core = elaborate(
            "fn classify(x: U8) -> U8 { if (x > 200) { 2 } else { if (x > 250) { 3 } else { 1 } } }\n\
             test lo { classify(3) }\ntest hi { classify(201) }\n",
        );
        let roots = [(DeclNamespace::Value, "classify".to_owned())];
        let universe = branch_universe(&core, &roots);
        let rich = eval_program_all_tests_with_rich_coverage(&core, &BTreeMap::new());
        let hits = hits_from_rich_coverage(&universe, &rich);
        let dead: Vec<String> = universe
            .branches
            .iter()
            .filter(|b| !hits.contains(&b.id))
            .map(|b| b.id.clone())
            .collect();
        assert_eq!(dead.len(), 1, "{dead:?}");
        let floor = classify_branches(&universe, &hits, &BTreeMap::new(), &[], "2026-12-23");
        assert!(kayo_lang_verify::lang::funnel_v2::q4_branch_coverage(&floor).is_err());
        if !kayo_lang_verify::lang::prove::z3_available() {
            return;
        }
        let proof =
            kayo_lang_verify::lang::funnel_v2::verify_dead_branch_with_z3(&core, &roots, &dead[0])
                .expect("z3 proves the nested branch dead");
        let floor = classify_branches(
            &universe,
            &hits,
            &BTreeMap::from([(dead[0].clone(), proof)]),
            &[],
            "2026-12-23",
        );
        assert!(kayo_lang_verify::lang::funnel_v2::q4_branch_coverage(&floor).is_ok());
    }

    #[test]
    fn missing_evidence_fails_closed_except_unclaimed_ct() {
        let core = elaborate(COUNTER);
        let audit = run_adequacy_v2(&inputs(&core, None));
        assert_eq!(audit.report.passed_gates(), BTreeSet::from([GateId::Q6]));
        assert_eq!(audit.gate_failure().map(|f| f.gate), Some(GateId::Q0));
        assert!(audit.stage5_handoff().is_none());
    }
}
