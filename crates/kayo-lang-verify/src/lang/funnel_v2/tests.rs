use super::*;
use crate::lang::core_ir::DeclNamespace;
use crate::lang::core_ir::IntWidth;
use crate::lang::ide::LawProofEntry;
use crate::lang::val::CodeInterner;

fn elaborate(src: &str) -> crate::lang::core_ir::CoreProgram {
    crate::lang::elaborate_spec(src).unwrap_or_else(|e| panic!("elaborate: {e:?}"))
}

struct Scripted(BTreeMap<FunnelStage, GateResult>);

impl FunnelDriver for Scripted {
    fn run_stage(&mut self, stage: FunnelStage) -> GateResult {
        self.0
            .remove(&stage)
            .unwrap_or_else(|| passed(format!("{stage:?} ok")))
    }
}

fn digest(tag: &str) -> kayo_cas_core::ContentDigest {
    FrozenSixTuple::dep_manifest_digest(tag.as_bytes())
}

fn six(impl_tag: &str, toolchain: &str) -> FrozenSixTuple {
    FrozenSixTuple {
        stmt_digest: digest("stmt"),
        subject_bound_impl: digest(impl_tag),
        subject_bound_spec: digest("spec"),
        toolchain_id: digest(toolchain),
        comparator_cfg_digest: digest("cfg"),
        dep_manifest_digest: digest("deps"),
        claim_digest: digest(&format!("claim:{impl_tag}")),
    }
}

#[test]
fn funnel_stops_at_first_failure_and_routes_by_blame() {
    let failure = GateFailure::new(GateId::D3, BlameTarget::ProofScript, "rule pending");
    let mut driver = Scripted(BTreeMap::from([(
        FunnelStage::D3_PerRuleRefine,
        Err(failure.clone()),
    )]));
    let report = run_funnel(&mut driver, FunnelStage::D0_DiffFuzz);
    assert_eq!(report.stages.len(), 4);
    assert_eq!(report.failure(), Some(&failure));
    assert_eq!(report.next_lane(), Some(RepairLane::ProofOnly));
    assert!(!report.accepted());

    let mut ok = Scripted(BTreeMap::new());
    let report = run_funnel(&mut ok, FunnelStage::D4_ProofSketch);
    assert_eq!(report.stages.len(), 3);
    assert!(report.accepted());

    for (blame, lane) in [
        (BlameTarget::SpecContract, RepairLane::ContractEdit),
        (BlameTarget::ImplCode, RepairLane::ContractEdit),
        (BlameTarget::RefinementMap, RepairLane::ContractEdit),
        (BlameTarget::HookTape, RepairLane::ContractEdit),
        (BlameTarget::ProofScript, RepairLane::ProofOnly),
        (BlameTarget::SidecarProof, RepairLane::ProofOnly),
        (BlameTarget::PremiseLedger, RepairLane::HumanSignOff),
        (BlameTarget::Toolchain, RepairLane::Infrastructure),
    ] {
        assert_eq!(GateFailure::new(GateId::Q0, blame, "").route(), lane);
    }
}

#[test]
fn funnel_rejects_misattributed_gates_and_skipped_comparator() {
    let mut driver = Scripted(BTreeMap::from([(
        FunnelStage::D1_PlausibleOracle,
        Err(GateFailure::new(
            GateId::D4,
            BlameTarget::ImplCode,
            "wrong gate",
        )),
    )]));
    let f = run_funnel(&mut driver, FunnelStage::D0_DiffFuzz)
        .failure()
        .cloned()
        .expect("failure");
    assert_eq!((f.gate, f.blame), (GateId::D1, BlameTarget::Toolchain));

    let mut adequacy_at_d5 = Scripted(BTreeMap::from([(
        FunnelStage::D5_FreezeCheck,
        Err(GateFailure::new(
            GateId::Q4,
            BlameTarget::SpecContract,
            "uncovered",
        )),
    )]));
    let f = run_funnel(&mut adequacy_at_d5, FunnelStage::D5_FreezeCheck)
        .failure()
        .cloned()
        .expect("failure");
    assert_eq!(f.gate, GateId::Q4);

    let mut skipped = Scripted(BTreeMap::from([(
        FunnelStage::D6_SixKernelComparator,
        Ok(StageOutcome::Skipped {
            reason: "no lake".to_owned(),
        }),
    )]));
    let report = run_funnel(&mut skipped, FunnelStage::D6_SixKernelComparator);
    assert_eq!(report.failure().map(|f| f.gate), Some(GateId::D6));
}

fn run(v: Val) -> KayoRun<Val> {
    KayoRun::Done(KayoOut::Ok(v))
}

#[test]
fn d0_compares_legs_and_spec_with_ub_absorption() {
    let u8v = |n| Val::Int(IntWidth::U8, n);
    let obs = |case: &str, spec: KayoRun<Val>, native: KayoRun<Val>| DiffObservation {
        case: case.to_owned(),
        spec,
        impl_legs: BTreeMap::from([
            ("CoreEval".to_owned(), run(u8v(1))),
            ("Native".to_owned(), native),
        ]),
    };
    let f = d0_diff_fuzz(&[obs("c", run(u8v(1)), run(u8v(2)))]).expect_err("leg divergence");
    assert_eq!((f.gate, f.blame), (GateId::D0, BlameTarget::Toolchain));
    let f = d0_diff_fuzz(&[obs("c", run(u8v(3)), run(u8v(1)))]).expect_err("spec mismatch");
    assert_eq!(
        (f.blame, f.witness.as_deref()),
        (BlameTarget::ImplCode, Some("c"))
    );
    let undef_spec = obs("u", KayoRun::Done(KayoOut::Undef(3)), run(u8v(1)));
    let exhausted = KayoRun::Exhausted(crate::lang::val::ExhaustReason::Fuel);
    let one_leg = obs("c", run(u8v(1)), exhausted);
    assert!(d0_diff_fuzz(std::slice::from_ref(&one_leg)).is_ok());
    assert!(
        d0_diff_fuzz(&[undef_spec, one_leg]).is_ok(),
        "one compared case is evidence even when another is absorbed"
    );
}

fn assert_inconclusive(result: GateResult, gate: GateId, reason: &str) {
    let f = result.expect_err("a run that evaluated nothing must not pass");
    assert_eq!((f.gate, f.kind), (gate, FailureKind::Inconclusive), "{f}");
    assert!(f.detail.contains(reason), "{f}");
    assert!(f.to_string().contains("inconclusive"), "{f}");
}

#[test]
fn d0_with_zero_compared_probes_is_inconclusive() {
    let one = run(Val::Int(IntWidth::U8, 1));
    let undef = KayoRun::Done(KayoOut::Undef(3));
    let exhausted = KayoRun::Exhausted(crate::lang::val::ExhaustReason::Fuel);
    let obs = |spec: &KayoRun<Val>, native: Option<&KayoRun<Val>>| DiffObservation {
        case: "c".to_owned(),
        spec: spec.clone(),
        impl_legs: native
            .map(|n| ("Native".to_owned(), n.clone()))
            .into_iter()
            .collect(),
    };
    let skipped = [
        obs(&undef, Some(&one)),
        obs(&one, Some(&undef)),
        obs(&exhausted, Some(&one)),
        obs(&one, Some(&exhausted)),
        obs(&one, None),
    ];
    assert_inconclusive(d0_diff_fuzz(&[]), GateId::D0, "0 probes compared");
    for o in &skipped {
        assert_inconclusive(
            d0_diff_fuzz(std::slice::from_ref(o)),
            GateId::D0,
            "0 probes compared",
        );
    }
    assert_inconclusive(d0_diff_fuzz(&skipped), GateId::D0, "3 exhausted");
}

#[test]
fn d1_with_zero_trials_is_inconclusive() {
    let row = |obligation: &str, verdict| OracleRow {
        obligation: obligation.to_owned(),
        blame: BlameTarget::ImplCode,
        source: OracleSource::KayoPlausible,
        verdict,
    };
    let ran = |trials| OracleVerdict::NoCounterexample { trials };
    let unsupported = || OracleVerdict::Unsupported {
        reason: "nonlinear".to_owned(),
    };
    assert_inconclusive(d1_plausible_oracle(&[]), GateId::D1, "0 trials evaluated");
    assert_inconclusive(
        d1_plausible_oracle(&[row("a", unsupported()), row("b", unsupported())]),
        GateId::D1,
        "2 unsupported",
    );
    assert_inconclusive(
        d1_plausible_oracle(&[row("a", ran(1000)), row("b", ran(0))]),
        GateId::D1,
        "0 trials evaluated for `b`",
    );
    assert!(d1_plausible_oracle(&[row("a", ran(0)), row("a", ran(5))]).is_ok());
    assert!(d1_plausible_oracle(&[row("a", ran(5)), row("b", unsupported())]).is_ok());

    let f = d1_plausible_oracle(&[
        row("a", ran(0)),
        row(
            "b",
            OracleVerdict::Counterexample {
                witness: "x = 1".to_owned(),
            },
        ),
    ])
    .expect_err("counterexample");
    assert_eq!(
        (f.kind, f.witness.as_deref()),
        (FailureKind::Violation, Some("x = 1")),
        "a counterexample outranks an obligation without trials"
    );
}

#[test]
fn an_inconclusive_stage_stops_the_funnel() {
    let mut driver = Scripted(BTreeMap::from([(
        FunnelStage::D0_DiffFuzz,
        d0_diff_fuzz(&[]),
    )]));
    let report = run_funnel(&mut driver, FunnelStage::D0_DiffFuzz);
    assert_eq!(report.stages.len(), 1);
    assert!(!report.accepted());
    assert_eq!(
        report.failure().map(|f| f.kind),
        Some(FailureKind::Inconclusive)
    );
}

#[test]
fn d1_counterexample_blames_its_obligation() {
    let rows = [
        OracleRow {
            obligation: "rule_tick_preserves_n".to_owned(),
            blame: BlameTarget::ImplCode,
            source: OracleSource::BvDecideOracle,
            verdict: OracleVerdict::NoCounterexample { trials: 1000 },
        },
        OracleRow {
            obligation: "acc_lt_7".to_owned(),
            blame: BlameTarget::ImplCode,
            source: OracleSource::KayoPlausible,
            verdict: OracleVerdict::Counterexample {
                witness: "acc = 7".to_owned(),
            },
        },
    ];
    let f = d1_plausible_oracle(&rows).expect_err("counterexample");
    assert_eq!(
        (f.gate, f.witness.as_deref()),
        (GateId::D1, Some("acc = 7"))
    );
    assert!(d1_plausible_oracle(&rows[..1]).is_ok());
}

fn report(entries: Vec<LawProofEntry>) -> ProveReport {
    ProveReport {
        total: entries.len(),
        proved: 0,
        refuted: 0,
        unknown: 0,
        tool_errors: 0,
        cache_hits: 0,
        laws: entries,
        overlaps: vec![],
        bounds_safe: 0,
        bounds_warnings: vec![],
        unsupported_bounds: vec![],
        non_vacuous: std::collections::BTreeMap::new(),
    }
}

#[test]
fn d2_admits_only_proved_invariants() {
    let entry = |name: &str, status| LawProofEntry {
        name: name.to_owned(),
        status,
        detail: None,
    };
    let r = report(vec![
        entry("inv_a", LawProofStatus::Proved),
        entry("inv_b", LawProofStatus::Unknown),
        entry("inv_c", LawProofStatus::Refuted),
    ]);
    assert!(d2_invariant_synth(&r, &["inv_a".into(), "inv_b".into()]).is_ok());
    let f = d2_invariant_synth(&r, &["inv_c".into()]).expect_err("refuted");
    assert_eq!(f.blame, BlameTarget::RefinementMap);
    let f = d2_invariant_synth(&r, &["inv_z".into()]).expect_err("never reached Z3");
    assert_eq!(f.blame, BlameTarget::Toolchain);
}

#[test]
fn bv_routing_bans_bv_decide_and_routes_sat_to_kayo_lrat() {
    let p = |input_bits, max_width, nonlinear, bitwise| BvProfile {
        input_bits,
        max_width,
        nonlinear,
        bitwise,
    };
    assert_eq!(route_bv_obligation(&p(8, 8, true, true)), BvTier::Bv0Decide);
    assert_eq!(
        route_bv_obligation(&p(64, 32, false, false)),
        BvTier::Bv1Omega
    );
    assert_eq!(
        route_bv_obligation(&p(64, 32, false, true)),
        BvTier::Bv2Normalize
    );
    assert_eq!(
        route_bv_obligation(&p(64, 32, true, false)),
        BvTier::Bv3KayoLrat
    );

    let lrat = format!("exact {}", kayo_lrat_replay_term("cnf", "cert"));
    assert!(check_tactic_script(&lrat, BvTier::Bv3KayoLrat).is_ok());
    assert_eq!(
        check_tactic_script("bv_decide", BvTier::Bv3KayoLrat),
        Err(TacticViolation::Banned {
            token: "bv_decide".to_owned()
        })
    );
    assert_eq!(
        check_tactic_script("omega", BvTier::Bv3KayoLrat),
        Err(TacticViolation::MissingLratReplay)
    );
    assert_eq!(
        check_tactic_script("decide  +native", BvTier::Bv0Decide),
        Err(TacticViolation::NativeDecide)
    );
    assert!(
        check_tactic_script(
            "-- bv_decide was the oracle\ndecide +kernel",
            BvTier::Bv0Decide
        )
        .is_ok()
    );

    let wide = RuleObligation {
        machine: "Alu".to_owned(),
        rule: "mul".to_owned(),
        profile: p(64, 32, true, false),
        status: RuleStatus::Discharged {
            tactic: "bv_decide".to_owned(),
        },
    };
    let f = d3_per_rule_refine(std::slice::from_ref(&wide)).expect_err("bv_decide is not a proof");
    assert_eq!((f.gate, f.blame), (GateId::D3, BlameTarget::ProofScript));
    let replayed = RuleObligation {
        status: RuleStatus::Discharged { tactic: lrat },
        ..wide.clone()
    };
    assert!(d3_per_rule_refine(&[replayed]).is_ok());
    let refuted = RuleObligation {
        status: RuleStatus::Refuted {
            witness: "a=3,b=5".to_owned(),
        },
        ..wide
    };
    assert_eq!(
        d3_per_rule_refine(&[refuted]).map_err(|f| f.blame),
        Err(BlameTarget::ImplCode)
    );
}

#[test]
fn d4_scopes_proof_lane_paths_and_rejects_holes() {
    let file = |path: &str, source: &str| ProofFile {
        path: path.to_owned(),
        source: source.to_owned(),
    };
    assert!(proof_only_path("Pkg", "Pkg/Proofs.lean"));
    assert!(proof_only_path("Pkg", "Pkg/Proofs/Step.lean"));
    assert!(proof_only_path("Pkg", "Pkg/Sidecar/Proofs/Fri.lean"));
    assert!(!proof_only_path("Pkg", "Pkg/Impl.lean"));
    assert!(!proof_only_path("Pkg", "Pkg/Proofs/../Impl.lean"));
    assert!(!proof_only_path("Pkg", "Other/Proofs.lean"));

    let ok = file("Pkg/Proofs.lean", "theorem t : 1 = 1 := rfl");
    assert!(d4_proof_sketch("Pkg", RepairLane::ProofOnly, std::slice::from_ref(&ok)).is_ok());
    let f = d4_proof_sketch("Pkg", RepairLane::ProofOnly, &[file("Pkg/Spec.lean", "")])
        .expect_err("scope");
    assert_eq!(f.gate, GateId::D4);
    let f = d4_proof_sketch(
        "Pkg",
        RepairLane::ProofOnly,
        &[file(
            "Pkg/Sidecar/Proofs/Fri.lean",
            "theorem t : False := by sorry",
        )],
    )
    .expect_err("hole");
    assert_eq!(f.blame, BlameTarget::SidecarProof);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one scenario covering D5 freeze, report binding, and D6 kernels"
)]
fn d5_and_d6_enforce_freeze_and_six_kernels() {
    let frozen = six("impl", "lean");
    assert!(d5_freeze_check(SubmissionLane::ProofOnly, &frozen, &frozen, None).is_ok());
    let f = d5_freeze_check(
        SubmissionLane::ProofOnly,
        &frozen,
        &six("impl", "lean2"),
        None,
    )
    .expect_err("toolchain drift");
    assert_eq!(
        (f.blame, f.witness.as_deref()),
        (BlameTarget::Toolchain, Some("toolchain_id"))
    );
    let f = d5_freeze_check(
        SubmissionLane::ContractEdit,
        &frozen,
        &six("impl2", "lean"),
        None,
    )
    .expect_err("contract edit without adequacy");
    assert_eq!(f.blame, BlameTarget::SpecContract);
    let results: Vec<_> = GateId::ADEQUACY
        .iter()
        .map(|g| (*g, passed("ok")))
        .collect();
    let all_pass = AdequacyReport::bound(results.clone(), &six("impl2", "lean"));
    assert!(all_pass.all_passed());
    assert!(
        d5_freeze_check(
            SubmissionLane::ContractEdit,
            &frozen,
            &six("impl2", "lean"),
            Some(&all_pass)
        )
        .is_ok()
    );
    let unbound = AdequacyReport {
        results: results.clone(),
        binding: None,
    };
    assert!(unbound.all_passed());
    let f = d5_freeze_check(
        SubmissionLane::ContractEdit,
        &frozen,
        &six("impl2", "lean"),
        Some(&unbound),
    )
    .expect_err("an unbound report is rejected");
    assert_eq!((f.gate, f.blame), (GateId::D5, BlameTarget::Toolchain));
    let f = d5_freeze_check(
        SubmissionLane::ContractEdit,
        &frozen,
        &six("impl3", "lean"),
        Some(&all_pass),
    )
    .expect_err("a report bound to another 6-tuple is rejected");
    assert!(f.detail.contains("different frozen 6-tuple"), "{f}");
    let mut tampered = all_pass.clone();
    tampered.results[0].1 = passed("forged");
    assert!(
        d5_freeze_check(
            SubmissionLane::ContractEdit,
            &frozen,
            &six("impl2", "lean"),
            Some(&tampered)
        )
        .is_err(),
        "results edited after binding are rejected"
    );
    let skipped = AdequacyReport::bound(
        GateId::ADEQUACY
            .iter()
            .map(|g| {
                (
                    *g,
                    Ok(StageOutcome::Skipped {
                        reason: "nothing".to_owned(),
                    }),
                )
            })
            .collect(),
        &six("impl2", "lean"),
    );
    assert!(
        !skipped.all_passed(),
        "Skipped gates do not count as passed"
    );

    let kernels: Vec<String> = [
        "lean",
        "nanoda",
        "lean4lean",
        "lean4checker",
        "leanchecker",
        "trepplein",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    let mut ev = ComparatorEvidence {
        kernels_passed: kernels,
        axioms: vec!["propext".to_owned()],
        sandboxed: true,
        paranoid: true,
        rejection: None,
    };
    assert!(d6_six_kernel_comparator(&ev).is_ok());
    ev.axioms.push("Lean.ofReduceBool".to_owned());
    assert_eq!(
        d6_six_kernel_comparator(&ev).map_err(|f| f.blame),
        Err(BlameTarget::ProofScript)
    );
    ev.axioms.pop();
    ev.kernels_passed.pop();
    assert_eq!(
        d6_six_kernel_comparator(&ev).map_err(|f| f.blame),
        Err(BlameTarget::Toolchain)
    );
}

const LAW_GROUPS: &str = r#"
fn add(a: U64, b: U64) -> U64 { a + b }
law_group arith@"1.0.0" {
    law add_comm: forall a: U64. add(a, 1) == add(1, a);
    law add_zero: forall a: U64. add(a, 0) == a;
}
law user: forall x: U64. add(x, 0) == x using arith@"1.0.0" except { add_zero };
law ambient: forall x: U64. add(x, 2) == add(2, x);
premise assumed_p: forall x: U64. add(x, x) == add(x, x);
"#;

#[test]
fn z3_slice_keeps_unused_laws_hooks_and_excluded_members_out_of_z3() {
    let core = elaborate(LAW_GROUPS);
    let roots = [
        (DeclNamespace::Law, "user".to_owned()),
        (DeclNamespace::Law, "assumed_p".to_owned()),
    ];
    let (sliced, admission) = crate::lang::prove::z3_slice(&core, &roots).expect("slice");
    assert_eq!(admission.admitted_laws, ["arith::add_comm", "user"]);
    assert_eq!(admission.assumed_premises, ["assumed_p"]);
    assert!(
        admission.shaken_laws.contains(&"ambient".to_owned()),
        "{admission:?}"
    );
    assert_eq!(admission.law_group_members["arith"], ["add_comm"]);
    assert_eq!(admission.excluded_members["arith"], ["add_zero"]);
    assert!(sliced.laws.iter().all(|l| l.name != "ambient"));
    assert!(crate::lang::prove::z3_slice(&core, &[]).is_err());

    if crate::lang::prove::z3_available() {
        let (report, _) = crate::lang::prove::prove_slice_with_z3(&core, &roots).expect("z3");
        let mut names: Vec<&str> = report.laws.iter().map(|l| l.name.as_str()).collect();
        names.sort_unstable();
        assert_eq!(
            names,
            ["arith::add_comm", "user"],
            "premises, excluded members, and shaken laws never reach Z3"
        );
        assert_eq!(report.total, 2);
        assert!(d2_invariant_synth(&report, &["user".to_owned()]).is_ok());
    }
}

#[test]
fn branch_universe_assigns_unified_ids_with_path_conditions() {
    let core = elaborate(
        "
fn safe_div(a: U8, b: U8) -> U8 requires b != 0 { if (a > b) { a / b } else { 0 } }
pub machine Gas {
    tapes { gas: U64 }
    rule burn() {
        gas: g => g - 2,
    } where {
        requires g >= 2;
    }
}
",
    );
    let u = branch_universe(&core, &[]);
    let ids: Vec<&str> = u.branches.iter().map(|b| b.id.as_str()).collect();
    for id in [
        "prim::fn::safe_div#0::div::ok",
        "prim::fn::safe_div#0::div::trap",
        "rule::Gas::burn::fire",
        "rule::Gas::burn::reject",
    ] {
        assert!(ids.contains(&id), "{id} missing from {ids:?}");
    }
    let trap = u
        .branches
        .iter()
        .find(|b| b.id == "prim::fn::safe_div#0::div::trap")
        .expect("trap");
    assert_eq!(trap.kind, BranchKind::PrimTrap);
    assert!(
        trap.path_condition.len() >= 3,
        "requires + if + trap: {:?}",
        trap.path_condition
    );
    assert!(u.branches.iter().any(|b| b.kind == BranchKind::IfThen));

    let floor = classify_branches(&u, &BTreeSet::new(), &BTreeMap::new(), &[], "2026-12-23");
    assert_eq!(floor.handoff.format, STAGE5_HANDOFF_FORMAT);
    assert_eq!(floor.handoff.entries.len(), u.branches.len());
    let json = serde_json::to_string(&floor.handoff).expect("handoff serializes");
    assert!(json.contains("prim::fn::safe_div#0::div::trap"));

    let sliced = branch_universe(&core, &[(DeclNamespace::Value, "safe_div".to_owned())]);
    assert!(sliced.branches.iter().all(|b| !b.id.starts_with("rule::")));
}

#[test]
fn adequacy_suite_fails_closed_on_missing_evidence() {
    let core = elaborate("fn f(x: U8) -> U8 { x }\n");
    let inputs = AdequacyInputs {
        core: &core,
        refinement: "Missing".to_owned(),
        observations: None,
        non_vacuity: None,
        hook_tapes: None,
        interner: CodeInterner::new(),
        ub: None,
        coverage: None,
        mutation: None,
        ct: None,
        submission: None,
    };
    let report = run_adequacy_gates(&inputs);
    assert_eq!(report.results.len(), 8);
    assert_eq!(report.passed_gates(), BTreeSet::from([GateId::Q6]));
    assert_eq!(report.first_failure().map(|f| f.gate), Some(GateId::Q0));
    let frozen = six("impl", "lean");
    assert!(
        d5_freeze_check(
            SubmissionLane::ContractEdit,
            &frozen,
            &frozen,
            Some(&report)
        )
        .is_err()
    );
}

#[test]
fn q1_rejects_a_vacuous_implication_conjoined_with_a_non_implication() {
    if !crate::lang::prove::z3_available() {
        return;
    }
    let q1 = |src: &str| {
        let core = elaborate(src);
        let report = crate::lang::prove::prove_core_laws_with_z3(&core).expect("z3");
        q1_non_vacuity(
            &core,
            &NonVacuityEvidence {
                z3_laws: report.laws,
                ..NonVacuityEvidence::default()
            },
        )
    };
    let f = q1("law vac: forall x: U64 . ((x > 5 && x < 3) ==> x == 99) && x >= 0;")
        .expect_err("a vacuous conjoined implication must fail Q1");
    assert_eq!(f.gate, GateId::Q1);
    assert_eq!(f.witness.as_deref(), Some("vac"));
    assert!(
        q1("law fine: forall x: U64 . (x > 5 ==> x > 4) && x >= 0;").is_ok(),
        "a non-vacuous conjoined implication passes Q1"
    );
}

#[test]
fn q1_rejects_a_law_whose_premise_witness_is_unverified() {
    let core = elaborate("law l: forall x: U64 . x > 5 ==> x > 4;");
    let evidence = NonVacuityEvidence {
        z3_laws: vec![LawProofEntry {
            name: "l".to_owned(),
            status: LawProofStatus::Unknown,
            detail: Some(format!(
                "{}: premise #0: timeout",
                crate::lang::prove::NON_VACUITY_UNVERIFIED
            )),
        }],
        ..NonVacuityEvidence::default()
    };
    let f = q1_non_vacuity(&core, &evidence).expect_err("unverified non-vacuity");
    assert_eq!(f.witness.as_deref(), Some("l"));
    assert!(f.detail.contains("satisfiability witness"), "{}", f.detail);
}

fn tie_package(src: &str) -> (crate::lang::core_ir::CoreProgram, BTreeMap<String, Vec<u8>>) {
    use crate::lang::backend::lean::v2::{V2Options, V2Package, emit_v2_package};
    let core = elaborate(src);
    let pkg = V2Package::from_core(&core, "Tie").expect("from_core");
    let out = emit_v2_package(
        &pkg,
        &V2Options {
            prelude_dir: std::env::temp_dir(),
            plausible_dir: None,
        },
    )
    .expect("emit");
    let files = out
        .files
        .into_iter()
        .map(|f| (f.path, f.contents.into_bytes()))
        .collect();
    (core, files)
}

fn tie_submission(
    lane: SubmissionLane,
    expected: FrozenSixTuple,
    recomputed: FrozenSixTuple,
) -> ProofLaneSubmission {
    ProofLaneSubmission {
        package: "Tie".to_owned(),
        lane,
        expected,
        recomputed,
        changed_files: Vec::new(),
        challenge_source: String::new(),
        stmt_cone: BTreeSet::new(),
        proof_only: Vec::new(),
        sidecars: Vec::new(),
        accepted_theorems: BTreeSet::new(),
    }
}

const TIE_SRC: &str = "pub fn step(x: U8) -> U8 { if (x == 7) { 0 } else { x } }\nlaw step_le: forall x: U8. step(x) <= x;\n";

#[test]
fn q7_ties_the_harness_submission_to_the_audited_program() {
    let (core, files) = tie_package(TIE_SRC);
    let frozen = six("impl", "lean");
    let honest = HarnessSubmission::forged(
        tie_submission(SubmissionLane::ContractEdit, frozen, frozen),
        files.clone(),
    );
    honest
        .tie_to_core(&core)
        .expect("the judged package is the program's emission");
    let inputs = |core, sub: HarnessSubmission| AdequacyInputs {
        core,
        refinement: "Missing".to_owned(),
        observations: None,
        non_vacuity: None,
        hook_tapes: None,
        interner: CodeInterner::new(),
        ub: None,
        coverage: None,
        mutation: None,
        ct: None,
        submission: Some(sub),
    };
    let report = run_adequacy_gates(&inputs(&core, honest.clone()));
    assert!(report.results[7].1.is_ok(), "{:?}", report.results[7]);
    assert!(report.verify_binding(&frozen));

    let (other, _) = tie_package(&TIE_SRC.replace("{ 0 }", "{ 1 }"));
    let f = honest
        .tie_to_core(&other)
        .expect_err("a package of another program is not tied to it");
    assert_eq!(
        (f.gate, f.blame),
        (GateId::Q7, BlameTarget::ImplCode),
        "{f}"
    );
    let report = run_adequacy_gates(&inputs(&other, honest.clone()));
    assert!(report.results[7].1.is_err());

    let mut forged = files;
    forged.insert(
        "Tie/Challenge.lean".to_owned(),
        b"theorem t : True := trivial".to_vec(),
    );
    let f = HarnessSubmission::forged(
        tie_submission(SubmissionLane::ContractEdit, frozen, frozen),
        forged,
    )
    .tie_to_core(&core)
    .expect_err("a forged generated file is not tied");
    assert_eq!(f.witness.as_deref(), Some("Tie/Challenge.lean"));
}

#[test]
fn q7_ties_a_package_with_prover_sidecars_to_the_audited_program() {
    use crate::lang::backend::lean::v2::{V2Options, V2Package, emit_v2_package};
    let src = format!("{TIE_SRC}premise step_zero: step(0) == 0;\n");
    let core = elaborate(&src);
    let emit = |sidecars: &[&str]| -> BTreeMap<String, Vec<u8>> {
        let mut pkg = V2Package::from_core(&core, "Tie").expect("from_core");
        pkg.add_sidecars(sidecars.iter().map(|s| (*s).to_owned()))
            .expect("premise sidecar");
        emit_v2_package(
            &pkg,
            &V2Options {
                prelude_dir: std::env::temp_dir(),
                plausible_dir: None,
            },
        )
        .expect("emit")
        .files
        .into_iter()
        .map(|f| (f.path, f.contents.into_bytes()))
        .collect()
    };
    let mut files = emit(&["step_zero"]);
    assert!(
        String::from_utf8_lossy(&files["kayo-v2.toml"]).contains("step_zero"),
        "the manifest declares the sidecar"
    );
    files.insert(
        "Tie/Proofs.lean".to_owned(),
        b"-- prover-owned proofs".to_vec(),
    );
    files.insert(
        "Tie/Sidecar/Proofs/StepZero.lean".to_owned(),
        b"-- prover-owned sidecar".to_vec(),
    );
    let frozen = six("impl", "lean");
    let sub = |files| {
        HarnessSubmission::forged(
            tie_submission(SubmissionLane::ContractEdit, frozen, frozen),
            files,
        )
    };
    sub(files.clone())
        .tie_to_core(&core)
        .expect("a sidecar package with prover files is tied to its program");

    let mut dropped = emit(&[]);
    dropped.insert(
        "Tie/Challenge.lean".to_owned(),
        files["Tie/Challenge.lean"].clone(),
    );
    let f = sub(dropped)
        .tie_to_core(&core)
        .expect_err("a sidecar challenge without its manifest entry is not tied");
    assert_eq!(f.witness.as_deref(), Some("Tie/Challenge.lean"), "{f}");

    let mut bogus = files;
    let manifest = String::from_utf8_lossy(&bogus["kayo-v2.toml"]).replace(
        "= \"step_zero\"",
        "= \"step_le\"",
    );
    assert!(manifest.contains("\"step_le\""), "{manifest}");
    bogus.insert("kayo-v2.toml".to_owned(), manifest.into_bytes());
    let f = sub(bogus)
        .tie_to_core(&core)
        .expect_err("a sidecar for a non-premise is never emitted");
    assert_eq!((f.gate, f.blame), (GateId::Q7, BlameTarget::SpecContract), "{f}");
    assert!(f.detail.contains("not a premise"), "{f}");
}

#[test]
fn d5_on_harness_evidence_ignores_caller_supplied_six_tuples() {
    let (_, files) = tie_package(TIE_SRC);
    let frozen = six("impl", "lean");
    let drifted = six("impl2", "lean");
    let evidence = HarnessSubmission::forged(
        tie_submission(SubmissionLane::ProofOnly, frozen, drifted),
        files,
    );
    assert!(
        d5_freeze_check(SubmissionLane::ProofOnly, &frozen, &frozen, None).is_ok(),
        "the pure kernel trusts its inputs"
    );
    let f = d5_harness_freeze_check(&frozen, &evidence, None)
        .expect_err("the harness 6-tuple drifted in the proof-only lane");
    assert_eq!(
        (f.gate, f.blame),
        (GateId::D5, BlameTarget::ImplCode),
        "{f}"
    );
    let results: Vec<_> = GateId::ADEQUACY
        .iter()
        .map(|g| (*g, passed("ok")))
        .collect();
    let caller_bound = AdequacyReport::bound(results.clone(), &frozen);
    let contract = HarnessSubmission::forged(
        tie_submission(SubmissionLane::ContractEdit, frozen, drifted),
        BTreeMap::new(),
    );
    let f = d5_harness_freeze_check(&frozen, &contract, Some(&caller_bound))
        .expect_err("a report bound to a caller-chosen 6-tuple is rejected");
    assert_eq!((f.gate, f.blame), (GateId::D5, BlameTarget::Toolchain));
    let harness_bound = AdequacyReport::bound(results, &drifted);
    assert!(d5_harness_freeze_check(&frozen, &contract, Some(&harness_bound)).is_ok());
}

#[test]
fn q4_dead_branch_proofs_are_re_solved_and_cannot_be_edited() {
    if !crate::lang::prove::z3_available() {
        return;
    }
    let core = elaborate(
        "fn classify(x: U8) -> U8 { if (x > 200) { 2 } else { if (x > 250) { 3 } else { 1 } } }\n",
    );
    let roots = [(DeclNamespace::Value, "classify".to_owned())];
    let universe = branch_universe(&core, &roots);
    let dead = universe
        .branches
        .iter()
        .find(|b| verify_dead_branch_with_z3(&core, &roots, &b.id).is_ok())
        .expect("a dead branch")
        .id
        .clone();
    let proof = verify_dead_branch_with_z3(&core, &roots, &dead).expect("proof");
    assert!(proof.z3_unsat_verified());
    assert_eq!(proof.slice_digest(), universe.digest);
    let floor = classify_branches(
        &universe,
        &BTreeSet::new(),
        &BTreeMap::from([(dead.clone(), proof.clone())]),
        &[],
        "2026-12-23",
    );
    assert!(
        floor
            .rows
            .iter()
            .any(|(b, c)| b.id == dead && matches!(c, BranchClass::Z3ProvenDead { .. }))
    );
    let live = universe
        .branches
        .iter()
        .find(|b| b.id != dead && verify_dead_branch_with_z3(&core, &roots, &b.id).is_err())
        .expect("a live branch");
    let mut replayed = proof;
    replayed.branch.clone_from(&live.id);
    replayed.query_digest =
        super::smt::query_digest("kayo/v2/Q4DeadBranchQuery/1", &dead_branch_query(live));
    let floor = classify_branches(
        &universe,
        &BTreeSet::new(),
        &BTreeMap::from([(live.id.clone(), replayed)]),
        &[],
        "2026-12-23",
    );
    assert!(
        floor
            .rows
            .iter()
            .any(|(b, c)| b.id == live.id && *c == BranchClass::Uncovered),
        "a proof re-targeted at a satisfiable branch is re-solved and rejected"
    );
}

#[test]
fn submitted_prover_files_get_the_prover_allow_list() {
    for (path, src) in [
        ("Pkg/Proofs.lean", "module\n\n#eval! IO.println 1\n"),
        (
            "Pkg/Sidecar/Proofs/Fri.lean",
            "module\n\n#eval! IO.println 1\n",
        ),
        (
            "Pkg/Proofs.lean",
            "module\n\n@[command_elab Lean.Parser.Command.check] public meta def evil : Lean.Elab.Command.CommandElab := fun _ => pure ()\n",
        ),
    ] {
        let v = proof_source_violations(path, src);
        assert!(!v.is_empty(), "{path}: {src:?} passed the prover policy");
    }
    assert!(
        proof_source_violations("Pkg/Proofs.lean", "theorem t : 1 = 1 := rfl").is_empty(),
        "{:?}",
        proof_source_violations("Pkg/Proofs.lean", "theorem t : 1 = 1 := rfl")
    );
}
