use super::*;
use crate::lang::compare::evaluate_native_coverage;
use crate::lang::core_eval::eval_test_with_shared_schema;
use crate::lang::coverage::CoverageSchema;

fn parity(root: &Path, count: usize, supported: bool) {
    let (manifest, loaded) =
        prepare_kayo_flow(&root.join("hillclimb.toml"), None).expect("load corpus");
    let core = check_and_elaborate(&loaded.base_program).expect("elaborate spec");
    let schema = Arc::new(CoverageSchema::from_program(&core));
    let vectors: Vec<_> = loaded.vectors.iter().flat_map(|(_, vs)| vs).collect();
    assert_eq!(vectors.len(), count, "vector count in {}", root.display());
    let tests: Vec<_> = vectors
        .iter()
        .map(|v| resolve_vector_test(&loaded, &core, v).expect("resolve vector"))
        .collect();
    let refs: Vec<_> = tests.iter().collect();
    let rows = evaluate_native_coverage(&core, &refs, &loaded.wasm_hooks)
        .expect("coverage build and protocol");
    assert_eq!(rows.is_some(), supported);
    let fallback = (!supported).then(|| collect_flow_spec_coverage(&core, &loaded));
    let mut projections = BTreeMap::new();
    for (i, (v, t)) in vectors.iter().zip(&tests).enumerate() {
        let (outcome, expected) =
            eval_test_with_shared_schema(&core, t, &schema, &loaded.wasm_hooks);
        let actual = if let Some(rows) = &rows {
            let canonical = match outcome {
                crate::lang::core_eval::EvalOutcome::Finished(val) => CanonicalOutcome::Finished {
                    value: crate::lang::compare::canonicalize_val_for(&val, Some(&core)),
                },
                crate::lang::core_eval::EvalOutcome::Refused(reason) => CanonicalOutcome::Refused {
                    code: reason,
                    phase: RefusalPhase::Runtime,
                },
                crate::lang::core_eval::EvalOutcome::Incomplete { reason } => {
                    CanonicalOutcome::Incomplete { reason }
                }
            };
            assert_eq!(rows[i].0, canonical, "{}", v.id);
            &rows[i].1
        } else {
            &fallback.as_ref().expect("CoreEval fallback").per_case_rich[&v.id]
        };
        assert_eq!(*actual, expected, "{}", v.id);
        if let Some(p) = manifest.projection_for(v) {
            *projections.entry(p.name.as_str()).or_insert(0usize) += 1;
        }
    }
    if projections.len() > 1 {
        assert_eq!(
            projections,
            BTreeMap::from([
                ("result", 277),
                ("static-check", 277),
                ("modules-check", 52),
            ])
        );
    }
}

#[test]
fn native_coverage_full_corpora() {
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(|| {
            let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics");
            parity(&root.join("kayo-lang-ir"), 102, true);
            parity(&root.join("kayo-lang"), 606, true);
        })
        .expect("spawn parity worker")
        .join()
        .expect("parity worker");
}

#[test]
fn native_coverage_scanner_and_data_dependent_fallback() {
    let Some(root) = std::env::var_os("KAYO_EXTERNAL_SEMANTICS_DIR") else {
        return;
    };
    parity(&Path::new(&root).join("mini-python"), 8, false);
    parity(&Path::new(&root).join("wire-and-ddg"), 9, false);
}

#[test]
fn mixed_batch_preserves_order_and_reuses_cached_witnesses() {
    let core = crate::lang::elaborate_spec(
        "fn inc(x: Int) -> Int { x + 1 }
         test a { inc(1) }
         test b { inc(2) + inc(3) }
         test c { inc(4) }",
    )
    .expect("mixed batch");
    let hooks = BTreeMap::new();
    let tests: Vec<_> = core.tests.iter().collect();
    let mut native = NativeCoverage::new();
    let outcomes = joint_native_batch(
        &core,
        &tests,
        &hooks,
        |idx| tests[idx].name.clone(),
        &mut native,
    )
    .expect("joint execution");
    assert_eq!(
        outcomes,
        evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &hooks)
    );
    assert_eq!(native.len(), 2);
    assert!(!native.contains_key("b"));
    let cache = crate::lang::cache::MemoryCache::new();
    let tc = ToolchainId::ephemeral();
    let cases: Vec<_> = tests
        .iter()
        .map(|&t| (t.name.as_str(), t.name.as_str(), t))
        .collect();
    let collect =
        |hits| collect_case_witnesses(&core, &cases, &hooks, Some(&cache), Some(&tc), hits);
    let cold = collect(native.clone());
    for (slot, count) in cold.iter().zip([1, 2, 1]) {
        assert_eq!(slot.as_ref().expect("witness").0.fn_hits["inc"], count);
    }
    // On a warm cache the persisted witnesses take priority over any new rows.
    native.get_mut("a").expect("a").1.fn_hits.clear();
    assert_eq!(cold, collect(native));
}

fn named_flow(root: &Path, src: &str, names: &[&str]) -> PathBuf {
    fs::write(root.join("main.kayo"), src).expect("spec");
    let path = root.join("FLOW.toml");
    let mut manifest = String::from(
        "[spec]\nentry = \"main.kayo\"\ndriver = \"kayo-tests\"\n[oracle]\nkind = \"none\"\n",
    );
    for name in names {
        writeln!(manifest, "[[program]]\nid = \"{name}\"\nfile = \"{name}\"").expect("program");
    }
    fs::write(&path, manifest).expect("manifest");
    path
}

#[test]
fn named_case_cache_tracks_order_bodies_and_observer_closure() {
    let dir = tempfile::tempdir().expect("tempdir");
    let cache = crate::lang::cache::MemoryCache::new();
    let outcomes = artifacts::Outcomes::new(Some(&cache));
    let run = |inner, offset, names: &[&str]| {
        let source = format!(
            "query inner() -> Bool {{ {inner} }}
            law bridge: inner();
            query outer() -> Bool {{ bridge() }}
            test a {{ if outer() {{ 1 }} else {{ 2 }} }}
            test b {{ {offset} }}"
        );
        let path = named_flow(dir.path(), &source, names);
        let (_, _, report) = run_cached(&path, None, None, &outcomes, None).expect("cached flow");
        report
            .cases
            .into_iter()
            .map(|c| c.legs["core-eval"].clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(run(true, 3, &["a"]), ["finished:int(1)"]);
    assert_eq!(run(true, 3, &["b"]), ["finished:int(3)"]);
    assert_eq!(run(true, 4, &["b"]), ["finished:int(4)"]);
    assert_eq!(run(false, 4, &["a"]), ["finished:int(2)"]);
    assert_eq!(
        run(true, 4, &["a", "b"]),
        ["finished:int(1)", "finished:int(4)"]
    );
    assert_eq!(
        run(true, 4, &["b", "a"]),
        ["finished:int(4)", "finished:int(1)"]
    );
    assert_eq!(
        run(true, 4, &["a", "b"]),
        ["finished:int(1)", "finished:int(4)"]
    );
    assert_eq!(outcomes.hits.load(std::sync::atomic::Ordering::Relaxed), 1);
}

#[test]
fn warm_native_batch_replays_witness_without_deferred_search() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = "fn f() -> Int { 1 } fn g() -> Int { 3 } test t { f() } test other { g() }";
    let path = named_flow(dir.path(), src, &["t", "other"]);
    let store = crate::lang::cache::MemoryCache::new();
    let cache = artifacts::Outcomes::new(Some(&store));
    let tc = ToolchainId::ephemeral();
    let run = |warm| {
        let mut native = NativeBatch::default();
        let (manifest, loaded, baseline) = run_cached(
            &path,
            Some(&[CompareLeg::CoreEval, CompareLeg::Native]),
            None,
            &cache,
            Some(&mut native),
        )
        .expect("baseline");
        assert_eq!(native.cache_hit, warm);
        assert_eq!(native.coverage.is_empty(), warm);
        assert!(!native.needs_deferred_search());
        let core = check_and_elaborate(&loaded.base_program).expect("base");
        let edits = [KayoFlowMutationInput {
            id: "edit".into(),
            misunderstanding: String::new(),
            expect_survive: false,
            overrides: BTreeMap::from([(loaded.entry_path.clone(), src.replace("{ 1 }", "{ 2 }"))]),
        }];
        let mut campaign = schemata::Campaign::prepare(None, &loaded, &edits, 1, Vec::new());
        campaign.propose(&core, &loaded, &baseline, &edits, &native);
        if warm {
            assert_eq!(campaign.killers, [None]);
        }
        let coverage = collect_with_native(
            &core,
            &loaded,
            None,
            Some(&store),
            Some(&tc),
            native.coverage,
        );
        assert_eq!(coverage.per_case_rich["t"].fn_hits["f"], 1);
        let base = core.digest_table();
        let grade = || {
            grade_curated(
                &manifest,
                &loaded,
                &baseline,
                &edits,
                CompareLeg::CoreEval,
                false,
                Some(&base),
                Some(&coverage.case_dep_sets),
                Some(&store),
                Some(&tc),
                &campaign,
            )
            .entries
            .remove(0)
        };
        let entry = grade();
        assert_eq!(entry.status, "killed");
        assert_eq!(entry.killer_case.as_deref(), Some("t"));
        assert_eq!(
            entry
                .detail
                .expect("detail")
                .starts_with("witness-reverified"),
            warm
        );
        if warm {
            let mutant = campaign.curated[0].as_ref().expect("mutant").digest_table();
            let mut witness = MutantKillWitness::lookup(
                &store,
                &tc,
                base.world1_digest,
                mutant.world1_digest,
                CompareLeg::CoreEval.as_str(),
            )
            .expect("lookup")
            .expect("witness");
            witness.killer_case_id = "other".into();
            witness.store(&store, &tc).expect("stale witness");
            assert_eq!(grade().killer_case.as_deref(), Some("t"));
        }
        coverage.case_dep_sets
    };
    assert_eq!(run(false), run(true));
}

#[test]
fn automatic_kill_witness_is_only_a_candidate_for_core_replay() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = "fn f(x: Int) -> Int { x } test a { f(0) } test b { f(1) }";
    let path = named_flow(dir.path(), src, &["a", "b"]);
    let (_, loaded, baseline) = run_kayo_flow(&path, None, None).expect("flow");
    let core = check_and_elaborate(&loaded.base_program).expect("base");
    let mutant = crate::lang::elaborate_spec(&src.replace("{ x }", "{ x + x }")).expect("edit");
    let table = mutant.digest_table();
    let coverage = collect_flow_spec_coverage(&core, &loaded);
    let campaign =
        schemata::Campaign::prepare(None, &loaded, &[], 1, vec![("edit".into(), mutant)]);
    let store = crate::lang::cache::MemoryCache::new();
    let tc = ToolchainId::ephemeral();
    let base = core.digest_table();
    let grade = |baseline: &KayoFlowReport| {
        grade_auto(
            &loaded,
            baseline,
            Some(&coverage),
            &campaign,
            Some(&AutoWitnesses {
                cache: &store,
                toolchain: &tc,
                base: &base,
            }),
        )
    };
    let cold = grade(&baseline);
    assert_eq!(cold.killed_by, [Some("b".into())]);
    let witness = || {
        MutantKillWitness::lookup(
            &store,
            &tc,
            base.world1_digest,
            table.world1_digest,
            CompareLeg::CoreEval.as_str(),
        )
        .expect("lookup")
        .expect("witness")
    };
    assert_eq!(witness().killer_case_id, "b");
    assert_eq!(grade(&baseline), cold);
    let mut stale = witness();
    stale.killer_case_id = "a".into();
    stale.store(&store, &tc).expect("stale");
    assert_eq!(grade(&baseline), cold);
    assert_eq!(witness().killer_case_id, "b");
    let mut changed = baseline;
    changed.cases[1].holds = false;
    assert_eq!(grade(&changed).killed, 0);
}

#[test]
fn cached_composed_helper_preserves_child_rule_kill() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = include_str!("../../../../../semantics/kayo-lang/corpus/69-compose-law-and-z3.kayo");
    let name = "compose_law_and_z3";
    let path = named_flow(dir.path(), src, &[name]);
    let (manifest, loaded, baseline) =
        run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None).expect("flow");
    let base = check_and_elaborate(&loaded.base_program).expect("base");
    let schema = Arc::new(CoverageSchema::from_program(&base));
    let cache = crate::lang::cache::MemoryCache::new();
    let tc = ToolchainId::ephemeral();
    let collect = || {
        crate::lang::depset::eval_test_rich_coverage_cached(
            &base,
            &base.digest_table(),
            &base.tests[0],
            &schema,
            &loaded.wasm_hooks,
            &cache,
            &tc,
            name,
        )
        .expect("CoreEval coverage")
    };
    let (_, cold, hit) = collect();
    assert!(!hit);
    let (_, warm, hit) = collect();
    assert!(hit);
    assert_eq!(cold, warm);
    let changed = src.replace("t + delta", "t + 1");
    let mutant = crate::lang::elaborate_spec(&changed).expect("mutant");
    assert!(warm.is_affected_by_world1(&mutant, &mutant.digest_table()));
    let edit = KayoFlowMutationInput {
        id: "child".into(),
        misunderstanding: String::new(),
        expect_survive: false,
        overrides: BTreeMap::from([(loaded.entry_path.clone(), changed)]),
    };
    let grade = |deps| {
        run_kayo_flow_mutations_cached(
            &manifest,
            &loaded,
            &baseline,
            std::slice::from_ref(&edit),
            None,
            true,
            None,
            deps,
            None,
            None,
        )
        .expect("grade")
    };
    let unpruned = grade(None);
    let cached = grade(Some(&BTreeMap::from([(name.to_owned(), warm)])));
    assert_eq!(unpruned.killed, 1, "{unpruned:?}");
    assert_eq!(cached.killed, unpruned.killed);
    assert_eq!(cached.entries[0].killer_case.as_deref(), Some(name));
}

#[test]
fn missing_native_hit_cannot_prune_tuple_key_killer() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = "
        fn hit() -> Int { 7 }
        fn miss() -> Int { 7 }
        fn pick() -> Int {
            let a: Map<(Int, Option<Int>), Int> = Map::insert(Map::empty(), (1, Option::None), 0);
            let b = Map::insert(a, (1, Option::Some(1)), 1);
            match Map::entries(b) {
                [p, ..] => if p.1 == 1 { hit() } else { miss() },
                _ => 0,
            }
        }
        test t { pick() }";
    let path = named_flow(dir.path(), src, &["t"]);
    let (manifest, loaded, baseline) = run_kayo_flow(&path, None, None).expect("flow");
    assert_eq!(baseline.cases[0].legs["core-eval"], "finished:int(7)");
    let core = check_and_elaborate(&loaded.base_program).expect("base");
    let test = &core.tests[0];
    let hooks = BTreeMap::new();
    let mut row = evaluate_native_coverage(&core, &[test], &hooks)
        .expect("runner")
        .expect("supported")
        .remove(0);
    let observed = collect_flow_spec_coverage(&core, &loaded);
    let missed = src.replace("miss() -> Int { 7 }", "miss() -> Int { 9 }");
    let untouched = schemata::Campaign::prepare(
        None,
        &loaded,
        &[],
        1,
        vec![(
            "miss".into(),
            crate::lang::elaborate_spec(&missed).expect("miss mutant"),
        )],
    );
    let survivors = grade_auto(&loaded, &baseline, Some(&observed), &untouched, None);
    assert_eq!(survivors.survived.len(), 1);
    assert!(survivors.coverage_lies.is_empty());
    assert_eq!(row.1.fn_hits.remove("hit"), Some(1));
    row.1.fn_hits.insert("miss".into(), 1);
    let cache = crate::lang::cache::MemoryCache::new();
    let tc = ToolchainId::ephemeral();
    let collect = |native| {
        collect_case_witnesses(
            &core,
            &[("t", "case", test)],
            &hooks,
            Some(&cache),
            Some(&tc),
            native,
        )
    };
    let cold = collect(BTreeMap::from([("t".to_owned(), row)]));
    let warm = collect(BTreeMap::new());
    assert_eq!(cold, warm);
    let deps = BTreeMap::from([("t".to_owned(), warm[0].as_ref().expect("witness").1.clone())]);
    let changed = src.replacen("{ 7 }", "{ 9 }", 1);
    let edit = KayoFlowMutationInput {
        id: "hit".into(),
        misunderstanding: String::new(),
        expect_survive: false,
        overrides: BTreeMap::from([(loaded.entry_path.clone(), changed.clone())]),
    };
    let report = run_kayo_flow_mutations_cached(
        &manifest,
        &loaded,
        &baseline,
        &[edit],
        None,
        true,
        None,
        Some(&deps),
        None,
        None,
    )
    .expect("grade");
    assert_eq!(report.killed, 1, "{report:?}");
    assert_eq!(report.entries[0].killer_case.as_deref(), Some("t"));
    let campaign = schemata::Campaign::prepare(
        None,
        &loaded,
        &[],
        1,
        vec![(
            "hit".into(),
            crate::lang::elaborate_spec(&changed).expect("mutant"),
        )],
    );
    let coverage = FlowSpecCoverage {
        case_dep_sets: deps,
        ..Default::default()
    };
    assert_eq!(
        grade_auto(&loaded, &baseline, Some(&coverage), &campaign, None).killed,
        1
    );
}

#[test]
fn inconclusive_mutants_never_earn_a_kill_or_survival() {
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(|| {
            let dir = tempfile::tempdir().expect("tempdir");
            let path = named_flow(dir.path(), "fn f() -> Int { 1 } test t { f() }", &["t"]);
            let (manifest, loaded, baseline) = run_kayo_flow(&path, None, None).expect("baseline");
            let edit = KayoFlowMutationInput {
                id: "depth".into(),
                misunderstanding: String::new(),
                expect_survive: false,
                overrides: BTreeMap::new(),
            };
            let deep =
                crate::lang::elaborate_spec("partial fn f() -> Int { 1 + f() } test t { f() }")
                    .expect("deep");
            let mut campaign = schemata::Campaign::prepare(
                None,
                &loaded,
                &[],
                1,
                vec![("depth".into(), deep.clone())],
            );
            campaign.curated = vec![
                Ok(deep),
                Err(LangError::Io {
                    context: "read".into(),
                    detail: "unavailable".into(),
                }),
                Err(LangError::parse(
                    crate::lang::span::Span::default(),
                    "invalid",
                )),
            ];
            campaign.killers = vec![None; 4];
            let report = grade_curated(
                &manifest,
                &loaded,
                &baseline,
                &vec![edit; 3],
                CompareLeg::CoreEval,
                false,
                None,
                None,
                None,
                None,
                &campaign,
            );
            assert_eq!(
                (report.killed, report.survived, report.does_not_hold),
                (1, 0, 2),
                "{report:?}"
            );
            assert_eq!(report.entries[0].status, "incomplete");
            assert!(
                report.entries[0]
                    .detail
                    .as_deref()
                    .expect("reason")
                    .contains("call-depth-limit")
            );
            assert_eq!(report.entries[1].status, "error");
            assert_eq!(report.entries[2].status, "static_refused");
            let auto = grade_auto(&loaded, &baseline, None, &campaign, None);
            assert_eq!(
                (auto.killed, auto.survived.len(), auto.inconclusive.len()),
                (0, 0, 1)
            );
        })
        .expect("spawn")
        .join()
        .expect("depth test");
}

#[test]
fn mutation_grading_preserves_phase_and_rejects_unexecuted_legs() {
    let leg = CompareLeg::CoreEval;
    let vector = PreparedVector {
        id: "t".into(),
        kayo_test_src: String::new(),
        test_name: "t".into(),
        oracle_outcome: None,
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Raw,
    };
    let grade = |out| {
        grade_vector_leg_outcomes(
            &vector,
            None,
            false,
            &[leg],
            &BTreeMap::from([(leg, vec![out])]),
            0,
        )
    };
    let refused = |phase| {
        grade(CanonicalOutcome::Refused {
            code: "same".into(),
            phase,
        })
    };
    let base = refused(RefusalPhase::Runtime);
    assert_eq!(
        mutation_changed(&base, &refused(RefusalPhase::Static), leg),
        Ok(true)
    );
    assert_eq!(
        mutation_changed(
            &base,
            &grade(CanonicalOutcome::Error {
                message: "host".into()
            }),
            leg
        ),
        Err("error")
    );
    assert_eq!(
        mutation_changed(
            &base,
            &grade(CanonicalOutcome::NotRun {
                reason: crate::lang::compare::NotRunReason::NoCases
            }),
            leg
        ),
        Err("not_run")
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "exercises VerdictKind, Determination::meet_evaluated, and LegJudgment matrix"
)]
fn leg_judgments_never_count_tool_errors_or_skips_as_kills() {
    use crate::lang::compare::NotRunReason;
    use kayo_verify::{Determination, KillClass, VerdictKind};
    let leg = CompareLeg::CoreEval;
    let vector = PreparedVector {
        id: "t".into(),
        kayo_test_src: String::new(),
        test_name: "t".into(),
        oracle_outcome: None,
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Raw,
    };
    let grade = |out| {
        grade_vector_leg_outcomes(
            &vector,
            None,
            false,
            &[leg],
            &BTreeMap::from([(leg, vec![out])]),
            0,
        )
    };
    let finished = |value: &str| {
        grade(CanonicalOutcome::Finished {
            value: value.into(),
        })
    };
    let base = finished("1");
    let killed = super::mutation_judgment(&base, &finished("2"), leg);
    assert!(killed.is_kill());
    assert_eq!(killed.kill_class, Some(KillClass::ValueDiff));
    let survived = super::mutation_judgment(&base, &finished("1"), leg);
    assert!(!survived.is_kill());
    assert_eq!(survived.verdict, VerdictKind::Pass);
    let errored = super::mutation_judgment(
        &base,
        &grade(CanonicalOutcome::Error {
            message: "host".into(),
        }),
        leg,
    );
    assert!(!errored.is_kill());
    assert_eq!(errored.verdict, VerdictKind::ToolError);
    assert_eq!(errored.determination(), Determination::Inconclusive);

    let kinds = [
        (LegVerdict::Agree, VerdictKind::Pass),
        (LegVerdict::StaticRefusalAgree, VerdictKind::Pass),
        (
            LegVerdict::Disagree {
                expected: CanonicalOutcome::Finished { value: "1".into() },
                actual: CanonicalOutcome::Finished { value: "2".into() },
            },
            VerdictKind::Fail,
        ),
        (
            LegVerdict::Incomplete {
                reason: "gap".into(),
            },
            VerdictKind::Inconclusive,
        ),
        (
            LegVerdict::Error {
                message: "boom".into(),
            },
            VerdictKind::ToolError,
        ),
        (LegVerdict::NotApplicable, VerdictKind::NotEvaluated),
        (
            LegVerdict::NotRun {
                reason: NotRunReason::DisabledByCli,
            },
            VerdictKind::NotEvaluated,
        ),
        (
            LegVerdict::NotRun {
                reason: NotRunReason::ToolchainMissing {
                    tool: "lean".into(),
                },
            },
            VerdictKind::ToolError,
        ),
    ];
    for (verdict, kind) in &kinds {
        assert_eq!(super::leg_verdict_kind(verdict), *kind, "{verdict:?}");
    }
    let aggregate = |verdicts: &[LegVerdict]| {
        Determination::meet_evaluated(verdicts.iter().map(super::leg_verdict_kind))
    };
    assert_eq!(
        aggregate(&[
            LegVerdict::Agree,
            LegVerdict::NotRun {
                reason: NotRunReason::DisabledByCli,
            },
        ]),
        Determination::Holds
    );
    assert_eq!(
        aggregate(&[
            LegVerdict::Agree,
            LegVerdict::Error {
                message: "boom".into(),
            },
        ]),
        Determination::Inconclusive
    );
    assert_eq!(
        aggregate(&[LegVerdict::NotApplicable]),
        Determination::Inconclusive
    );
}

#[test]
fn inline_double_underscore_function_is_covered_and_killed() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = "fn f__x() -> Int { 7 } test t { f__x() + 1 }";
    let path = named_flow(dir.path(), src, &["t"]);
    let (_, loaded, baseline) = run_kayo_flow(&path, None, None).expect("flow");
    let core = check_and_elaborate(&loaded.base_program).expect("base");
    let coverage = collect_flow_spec_coverage(&core, &loaded);
    assert_eq!(coverage.per_case_rich["t"].fn_hits["f__x"], 1);
    let mutant = crate::lang::elaborate_spec(&src.replace('7', "9")).expect("mutant");
    assert!(coverage.case_dep_sets["t"].is_affected_by_world1(&mutant, &mutant.digest_table()));
    let campaign =
        schemata::Campaign::prepare(None, &loaded, &[], 1, vec![("edit".into(), mutant)]);
    let report = grade_auto(&loaded, &baseline, Some(&coverage), &campaign, None);
    assert_eq!(report.killed_by, [Some("t".to_owned())]);
}

#[test]
fn repeated_automatic_edits_keep_distinct_inconclusive_entries() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = "fn f(x: Int) -> Int { x + x + x } test t { f(1) }";
    let path = named_flow(dir.path(), src, &["t"]);
    let (_, loaded, mut baseline) = run_kayo_flow(&path, None, None).expect("baseline");
    let core = check_and_elaborate(&loaded.base_program).expect("core");
    let auto = generate_auto(&core, &loaded, 10);
    for edits in [&auto, &generate_core_mutants(&core, 10)] {
        assert_eq!(edits.len(), 2);
        assert_ne!(edits[0].0, edits[1].0);
    }
    baseline.cases[0].legs.clear();
    let campaign = schemata::Campaign::prepare(None, &loaded, &[], 1, auto);
    let report = grade_auto(&loaded, &baseline, None, &campaign, None);
    assert_eq!(report.total, 2);
    assert_eq!(report.inconclusive.len(), 2, "{report:?}");
}

#[test]
fn spec_scope_id_is_repo_relative_and_machine_independent() {
    let checkout_a = tempfile::tempdir().expect("tempdir a");
    let checkout_b = tempfile::tempdir().expect("tempdir b");
    for root in [checkout_a.path(), checkout_b.path()] {
        std::fs::create_dir_all(root.join(".git")).expect("mkdir .git");
        std::fs::create_dir_all(root.join("specs/demo")).expect("mkdir spec dir");
        std::fs::write(root.join("specs/demo/spec.kayo"), "").expect("write spec");
    }
    let a = spec_scope_id(&checkout_a.path().join("specs/demo/spec.kayo"));
    let b = spec_scope_id(&checkout_b.path().join("specs/demo/spec.kayo"));
    assert_eq!(a, "specs/demo/spec.kayo");
    assert_eq!(a, b, "the same spec in two checkouts shares coverage cache ids");

    let loose = tempfile::tempdir().expect("tempdir loose");
    let nested = loose.path().join("x/y");
    std::fs::create_dir_all(&nested).expect("mkdir loose");
    std::fs::write(nested.join("solo.kayo"), "").expect("write loose spec");
    let scope = spec_scope_id(&nested.join("solo.kayo"));
    assert!(
        scope == "solo.kayo" || !Path::new(&scope).is_absolute(),
        "outside a repository the scope never embeds an absolute path: {scope}"
    );
}
