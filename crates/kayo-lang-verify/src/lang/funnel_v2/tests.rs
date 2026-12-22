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
    assert!(d0_diff_fuzz(&[obs("c", KayoRun::Done(KayoOut::Undef(3)), run(u8v(1)))]).is_ok());
    let exhausted = KayoRun::Exhausted(crate::lang::val::ExhaustReason::Fuel);
    assert!(d0_diff_fuzz(&[obs("c", run(u8v(1)), exhausted)]).is_ok());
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
