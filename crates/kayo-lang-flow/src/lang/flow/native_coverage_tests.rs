use super::*;
use crate::lang::compare::{evaluate_core_leg_batch_with_hooks, evaluate_native_coverage};
use crate::lang::core_eval::eval_test_with_shared_schema;
use crate::lang::coverage::CoverageSchema;

fn parity(root: &Path, supported: bool) {
    let (manifest, loaded) =
        prepare_kayo_flow(&root.join("hillclimb.toml"), None).expect("load corpus");
    let core = check_and_elaborate(&loaded.base_program).expect("elaborate spec");
    let schema = Arc::new(CoverageSchema::from_program(&core));
    let vectors: Vec<_> = loaded.vectors.iter().flat_map(|(_, vs)| vs).collect();
    assert!(!vectors.is_empty(), "no vectors in {}", root.display());
    for (entry, vs) in &loaded.vectors {
        assert!(!vs.is_empty(), "case `{}` has no vector", entry.id);
    }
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
                crate::lang::core_eval::EvalOutcome::SoundnessFault { reason } => {
                    panic!("{}: {reason}", v.id)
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
        let modules = manifest.cases.iter().filter(|c| c.modules()).count();
        let single = manifest.cases.len() - modules;
        assert_eq!(
            projections,
            BTreeMap::from([
                ("result", single),
                ("static-check", single),
                ("modules-check", modules),
            ])
        );
    }
}

#[test]
fn native_coverage_full_corpora() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics");
    parity(&root.join("kayo-regex"), true);
    parity(&root.join("kayo-lang-ir"), true);
    parity(&root.join("kayo-lang"), true);
}

#[test]
fn scanner_and_data_dependent_grammars_fall_back_to_core_eval_coverage() {
    for src in [
        "enum Frame { Data(Bytes) }
         grammar Wire : Bytes <-> Frame {
             Frame { len:Bytes::u8 payload:Bytes::take(len) <-> Frame::Data(payload); }
         }
         fn payload(b: Bytes) -> U64 {
             match Wire_parse_bytes(b) {
                 Option::Some(Frame::Data(p)) => Bytes::len(p),
                 Option::None => 99,
             }
         }
         test a { payload(Bytes::from_list([2, 7, 8])) }
         test b { payload(Bytes::from_list([2, 7])) }",
        "enum Tok { A(U64) }
         machine Scan {
             tapes { src: Str, pos: U64, tokens: List<Tok> }
             states { Scanning, terminal Eof }
             rule tok: Scanning -> Scanning {
                 src: src, pos: pos => pos + 1, tokens: ts => List::push(ts, Tok::A(pos)),
             } where { requires pos < Str::len(src); }
             rule eof: Scanning -> Eof { src: src, pos: pos }
                 where { requires pos >= Str::len(src); }
         }
         enum Item { One(U64) }
         enum Prog { Many(List<Item>) }
         grammar G : Scan <-> Prog {
             Prog { xs:Item* <-> Prog::Many(xs); }
             Item { Tok::A(n) <-> Item::One(n); }
         }
         fn count(s: Str) -> U64 {
             match G_parse_str(s) { Option::Some(Prog::Many(xs)) => List::len(xs), Option::None => 99 }
         }
         test a { count(\"\") }
         test b { count(\"xx\") }",
    ] {
        let dir = tempfile::tempdir().expect("tempdir");
        let flow = named_flow(dir.path(), src, &["a", "b"]);
        fs::rename(flow, dir.path().join("hillclimb.toml")).expect("manifest");
        parity(dir.path(), false);
    }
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
        &vec![NormativeLimits::DEFAULT; tests.len()],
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
        .map(|&t| (t.name.as_str(), t.name.as_str(), t, NormativeLimits::DEFAULT))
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

pub(super) fn named_flow(root: &Path, src: &str, names: &[&str]) -> PathBuf {
    fs::write(root.join("main.kayo"), src).expect("spec");
    let path = root.join("FLOW.toml");
    let mut manifest = String::from(
        "[spec]\nentry = \"main.kayo\"\ndriver = \"kayo-tests\"\n",
    );
    for name in names {
        writeln!(manifest, "[[case]]\nid = \"{name}\"\nfile = \"{name}\"").expect("program");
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
        let mut campaign = schemata::Campaign::prepare(&core, &loaded, &edits, 1, None);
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
                &CandidateGuide::new(&loaded, Some(&coverage.case_dep_sets)),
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
            let mutant = campaign
                .elaborate_curated(&loaded, &edits[0])
                .expect("mutant");
            let mutant = MutantFingerprint::from_program(&mutant);
            let baseline_by_id: BTreeMap<&str, &KayoFlowCaseReport> =
                baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
            let corpus_digest = baseline_corpus_digest(
                &loaded,
                Some(&core),
                Some(&manifest),
                &baseline_by_id,
                CompareLeg::CoreEval,
            );
            let mut witness = MutantKillWitness::lookup(
                &store,
                &tc,
                base.world1_digest,
                mutant.world1_digest,
                mutant.world2_digest,
                CompareLeg::CoreEval.as_str(),
                corpus_digest,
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
    let mutant_w2 = crate::lang::core_hash::canon_world2_digest(&mutant);
    let coverage = collect_flow_spec_coverage(&core, &loaded);
    let mut campaign = schemata::Campaign::prepare(&core, &loaded, &[], 1, None);
    campaign.add_sealed(&loaded, "edit", mutant);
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
                manifest: None,
                reuse: true,
            }),
        )
    };
    let cold = grade(&baseline);
    assert_eq!(cold.killed_by, [Some("b".into())]);
    let baseline_by_id: BTreeMap<&str, &KayoFlowCaseReport> =
        baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let corpus_digest = baseline_corpus_digest(
        &loaded,
        Some(&core),
        None,
        &baseline_by_id,
        CompareLeg::CoreEval,
    );
    let witness = || {
        MutantKillWitness::lookup(
            &store,
            &tc,
            base.world1_digest,
            table.world1_digest,
            mutant_w2,
            CompareLeg::CoreEval.as_str(),
            corpus_digest,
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
    let mut untouched = schemata::Campaign::prepare(&core, &loaded, &[], 1, None);
    untouched.add_sealed(
        &loaded,
        "miss",
        crate::lang::elaborate_spec(&missed).expect("miss mutant"),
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
            &[("t", "case", test, NormativeLimits::DEFAULT)],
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
    let mut campaign = schemata::Campaign::prepare(&core, &loaded, &[], 1, None);
    campaign.add_sealed(
        &loaded,
        "hit",
        crate::lang::elaborate_spec(&changed).expect("mutant"),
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
    let dir = tempfile::tempdir().expect("tempdir");
    let path = named_flow(dir.path(), "fn f() -> Int { 1 } test t { f() }", &["t"]);
    let (manifest, loaded, baseline) = run_kayo_flow(&path, None, None).expect("baseline");
    let base = check_and_elaborate(&loaded.base_program).expect("base");
    let deep = "partial fn f() -> Int { 1 + f() } test t { f() }";
    let edit = KayoFlowMutationInput {
        id: "depth".into(),
        misunderstanding: String::new(),
        expect_survive: false,
        overrides: BTreeMap::from([(loaded.entry_path.clone(), deep.to_owned())]),
    };
    let edits = vec![edit; 3];
    let mut campaign = schemata::Campaign::prepare(&base, &loaded, &edits, 1, None);
    campaign.add_sealed(
        &loaded,
        "depth",
        crate::lang::elaborate_spec(deep).expect("deep"),
    );
    campaign.curated[1] = schemata::CuratedMutant::Unbuilt(LangError::Io {
        context: "read".into(),
        detail: "unavailable".into(),
    });
    campaign.curated[2] = schemata::CuratedMutant::Unbuilt(LangError::parse(
        crate::lang::span::Span::default(),
        "invalid",
    ));
    let report = grade_curated(
        &manifest,
        &loaded,
        &baseline,
        &edits,
        CompareLeg::CoreEval,
        false,
        None,
        &CandidateGuide::new(&loaded, None),
        None,
        None,
        &campaign,
    );
    assert_eq!(
        (report.killed, report.survived, report.does_not_hold),
        (0, 0, 3),
        "{report:?}"
    );
    assert_eq!(
        (report.total, report.non_viable, report.budget_exceeded),
        (2, 1, 1)
    );
    assert_eq!(report.entries[0].status, "budget_exceeded");
    assert!(matches!(
        report.entries[0].kill_class,
        Some(kayo_verify::MutantKillClass::BudgetExceeded(_))
    ));
    assert!(
        report.entries[0]
            .detail
            .as_deref()
            .expect("reason")
            .contains("call-depth-limit")
    );
    assert_eq!(report.entries[1].status, "error");
    assert_eq!(report.entries[2].status, "non_viable");
    assert!(
        report.entries[2]
            .kill_class
            .as_ref()
            .is_some_and(kayo_verify::MutantKillClass::is_catalog_error)
    );
    let auto = grade_auto(&loaded, &baseline, None, &campaign, None);
    assert_eq!(
        (auto.killed, auto.survived.len(), auto.inconclusive.len()),
        (0, 0, 1)
    );
}

#[test]
fn mutation_grading_preserves_phase_and_rejects_unexecuted_legs() {
    let check = MutantCheck::Elaborated;
    let leg = CompareLeg::CoreEval;
    let vector = PreparedVector {
        id: "t".into(),
        kayo_test_src: String::new(),
        test_name: "t".into(),
        oracle_outcome: None,
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Raw,
        limits: NormativeLimits::DEFAULT,
    };
    let grade = |out| {
        grade_vector_leg_outcomes(
            &vector,
            None,
            super::CasePins::default(),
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
        mutation_changed(&base, &refused(RefusalPhase::Static), leg, check),
        Ok(true)
    );
    assert_eq!(
        mutation_changed(
            &base,
            &grade(CanonicalOutcome::Error {
                message: "host".into()
            }),
            leg,
            check
        ),
        Err(Unjudged::Undecided("error"))
    );
    assert_eq!(
        mutation_changed(
            &base,
            &grade(CanonicalOutcome::NotRun {
                reason: crate::lang::compare::NotRunReason::NoCases
            }),
            leg,
            check
        ),
        Err(Unjudged::Undecided("not_run"))
    );
}

#[test]
fn budget_exhaustion_is_never_a_kill() {
    let check = MutantCheck::Elaborated;
    assert_eq!(
        budget_reason("refused:call-fuel-exhausted"),
        Some("call-fuel-exhausted")
    );
    assert_eq!(
        budget_reason("refused:runtime:fuel-exhausted:100"),
        Some("fuel-exhausted:100")
    );
    assert_eq!(
        budget_reason("incomplete:call-depth-limit:512"),
        Some("call-depth-limit:512")
    );
    assert_eq!(budget_reason("refused:static:type-mismatch"), None);
    assert_eq!(budget_reason("finished:1"), None);

    let leg = CompareLeg::CoreEval;
    let vector = PreparedVector {
        id: "t".into(),
        kayo_test_src: String::new(),
        test_name: "t".into(),
        oracle_outcome: None,
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Raw,
        limits: NormativeLimits::DEFAULT,
    };
    let grade = |out| {
        grade_vector_leg_outcomes(
            &vector,
            None,
            super::CasePins::default(),
            &[leg],
            &BTreeMap::from([(leg, vec![out])]),
            0,
        )
    };
    let base = grade(CanonicalOutcome::Finished { value: "1".into() });
    let exhausted = grade(CanonicalOutcome::Refused {
        code: "call-fuel-exhausted".into(),
        phase: RefusalPhase::Runtime,
    });
    let judgment = super::leg_judgment(&base, &exhausted, leg);
    assert!(!judgment.is_kill(), "{judgment:?}");
    assert_eq!(judgment.verdict, kayo_verify::VerdictKind::Inconclusive);
    assert_eq!(mutation_changed(&base, &exhausted, leg, check), Err(Unjudged::Undecided("incomplete")));
    assert_eq!(
        mutant_budget_reason(&exhausted, leg).as_deref(),
        Some("call-fuel-exhausted")
    );
    let other = grade(CanonicalOutcome::Finished { value: "2".into() });
    assert_eq!(mutation_changed(&base, &other, leg, check), Ok(true));
}

#[test]
fn unbuilt_mutants_are_non_viable_or_pinned_static_refusals() {
    use kayo_verify::MutantKillClass;
    let span = crate::lang::span::Span::default();
    let m = KayoFlowMutationInput {
        id: "m".into(),
        misunderstanding: String::new(),
        expect_survive: false,
        overrides: BTreeMap::new(),
    };
    let pinned = std::collections::BTreeSet::from(["pinned-code".to_owned()]);

    let parse = classify_unbuilt_mutant(&m, &LangError::parse(span, "bad"), &pinned).0;
    assert_eq!(parse.status, "non_viable");
    assert!(!parse.holds);
    assert!(
        parse
            .kill_class
            .as_ref()
            .is_some_and(|k| k.is_catalog_error() && !k.counts_in_score())
    );

    let hit = classify_unbuilt_mutant(&m, &LangError::refusal("pinned-code", span, "r"), &pinned).0;
    assert_eq!(hit.status, "static_refused");
    assert!(hit.holds);
    assert!(hit.kill_class.as_ref().is_some_and(MutantKillClass::is_kill));

    let miss = classify_unbuilt_mutant(&m, &LangError::refusal("other-code", span, "r"), &pinned).0;
    assert_eq!(miss.status, "static_refused_unpinned");
    assert!(!miss.holds);
    assert_eq!(
        miss.kill_class,
        Some(MutantKillClass::StaticRefused {
            code: "other-code".into(),
            pinned: false,
        })
    );

    let survive = KayoFlowMutationInput {
        expect_survive: true,
        ..m.clone()
    };
    let refused = classify_unbuilt_mutant(
        &survive,
        &LangError::refusal("pinned-code", span, "r"),
        &pinned,
    )
    .0;
    assert!(!refused.holds, "a pinned refusal kills an expected survivor");

    let io = LangError::Io {
        context: "c".into(),
        detail: "d".into(),
    };
    let error = classify_unbuilt_mutant(&m, &io, &pinned).0;
    assert_eq!(error.status, "error");
    assert!(!error.holds);
}

#[test]
fn non_viable_curated_edits_fail_at_catalog_load() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(dir.path().join("spec.kayo"), "fn f() -> Int { 1 }\n").expect("spec");
    let catalog = dir.path().join("MUTATIONS.toml");
    std::fs::write(
        &catalog,
        "[[mutation]]\nid = \"broken\"\n[[mutation.edit]]\nfile = \"spec.kayo\"\nfind = \"{ 1 }\"\nreplace = \"{ 1 +\"\n",
    )
    .expect("catalog");
    let err = load_mutations_toml(&catalog, dir.path()).expect_err("non-viable edit");
    assert!(err.to_string().contains("non-viable"), "{err}");

    std::fs::write(
        &catalog,
        "[[mutation]]\nid = \"ok\"\n[[mutation.edit]]\nfile = \"spec.kayo\"\nfind = \"{ 1 }\"\nreplace = \"{ 2 }\"\n",
    )
    .expect("catalog");
    assert_eq!(load_mutations_toml(&catalog, dir.path()).expect("viable").len(), 1);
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
        limits: NormativeLimits::DEFAULT,
    };
    let grade = |out| {
        grade_vector_leg_outcomes(
            &vector,
            None,
            super::CasePins::default(),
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
    let killed = super::leg_judgment(&base, &finished("2"), leg);
    assert!(killed.is_kill());
    assert_eq!(killed.kill_class, Some(KillClass::ValueDiff));
    let survived = super::leg_judgment(&base, &finished("1"), leg);
    assert!(!survived.is_kill());
    assert_eq!(survived.verdict, VerdictKind::Pass);
    let errored = super::leg_judgment(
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
    let mut campaign = schemata::Campaign::prepare(&core, &loaded, &[], 1, None);
    campaign.add_sealed(&loaded, "edit", mutant);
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
    let mut campaign = schemata::Campaign::prepare(&core, &loaded, &[], 1, None);
    campaign.add_auto(&loaded, 10);
    let selected: Vec<_> = campaign.auto.iter().map(|m| m.tag.clone()).collect();
    let direct: Vec<_> = crate::lang::hillclimb::generate_core_mutants(
        &core,
        10,
        &std::collections::BTreeSet::new(),
    )
    .into_iter()
    .map(|(tag, _)| tag)
    .collect();
    for tags in [&selected, &direct] {
        assert_eq!(tags.len(), 2);
        assert_ne!(tags[0], tags[1]);
    }
    baseline.cases[0].outcomes.clear();
    let report = grade_auto(&loaded, &baseline, None, &campaign, None);
    assert_eq!(report.total, 2);
    assert_eq!(report.inconclusive.len(), 2, "{report:?}");
}

#[test]
fn automatic_edits_reach_dead_declarations_last() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = "fn leaf(x: Int) -> Int { x + 1 } fn root(x: Int) -> Int { leaf(x) + 2 }
        fn helper(x: Int) -> Int { x + 3 } fn unused(x: Int) -> Int { helper(x) + 4 }
        test t { root(1) } test self_only { unused(1) }";
    let path = named_flow(dir.path(), src, &["t"]);
    let (_, loaded, baseline) = run_kayo_flow(&path, None, None).expect("baseline");
    let core = check_and_elaborate(&loaded.base_program).expect("core");
    let is_live = |tag: &str| matches!(tag.split('.').nth(1), Some("leaf" | "root"));

    let all = generate_auto(&core, &loaded, 64, &|_| ());
    let live = all.iter().take_while(|(tag, _)| is_live(tag)).count();
    assert!(live > 0 && live < all.len());
    assert!(all[live..].iter().all(|(tag, _)| !is_live(tag)));

    let mut campaign = schemata::Campaign::prepare(&core, &loaded, &[], 1, None);
    campaign.add_auto(&loaded, live);
    assert!(campaign.auto.iter().all(|m| is_live(&m.tag)));
    let report = grade_auto(&loaded, &baseline, None, &campaign, None);
    assert_eq!((report.killed, report.total), (live, live), "{report:?}");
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

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "exercises cold, warm, and corpus-edit witness invalidation"
)]
fn mutant_kill_witness_extra_killers_stay_deterministic_and_invalidate_on_corpus_edit() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src_v1 = "fn f(x: Int) -> Int { x + 1 } test a { f(1) } test b { f(2) } test c { f(0) }";
    let path = named_flow(dir.path(), src_v1, &["a", "b", "c"]);
    let (manifest_v1, loaded_v1, baseline_v1) =
        run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None).expect("flow v1");
    let core_v1 = check_and_elaborate(&loaded_v1.base_program).expect("core v1");
    let cov_v1 = collect_flow_spec_coverage(&core_v1, &loaded_v1);
    let base_v1 = core_v1.digest_table();
    let edit_v1 = KayoFlowMutationInput {
        id: "add-to-sub".into(),
        misunderstanding: String::new(),
        expect_survive: false,
        overrides: BTreeMap::from([(
            loaded_v1.entry_path.clone(),
            src_v1.replace("x + 1", "x - 1"),
        )]),
    };
    let store = crate::lang::cache::MemoryCache::new();
    let tc = ToolchainId::ephemeral();
    let mut campaign_v1 = schemata::Campaign::prepare(
        &core_v1,
        &loaded_v1,
        std::slice::from_ref(&edit_v1),
        1,
        None,
    );
    campaign_v1.hunt(
        &core_v1,
        &loaded_v1,
        &baseline_v1,
        std::slice::from_ref(&edit_v1),
        &CandidateGuide::new(&loaded_v1, Some(&cov_v1.case_dep_sets)),
    );
    assert!(campaign_v1.matrix_complete[0]);

    // Cold run: verifies schemata's proposed secondary killers on CoreEval and persists witness.
    let cold = grade_curated(
        &manifest_v1,
        &loaded_v1,
        &baseline_v1,
        std::slice::from_ref(&edit_v1),
        CompareLeg::CoreEval,
        false,
        Some(&base_v1),
        &CandidateGuide::new(&loaded_v1, Some(&cov_v1.case_dep_sets)),
        Some(&store),
        Some(&tc),
        &campaign_v1,
    );
    assert_eq!(cold.entries.len(), 1);
    assert!(cold.entries[0].kill_matrix_complete);
    let expected_all = vec!["a".to_owned(), "b".to_owned(), "c".to_owned()];
    assert_eq!(cold.entries[0].killer_cases, expected_all);

    // Warm run with unchanged corpus (and empty campaign, as on a warm native batch):
    // 1-eval witness fast path preserves exact complete kill set!
    let warm_campaign = schemata::Campaign::prepare(
        &core_v1,
        &loaded_v1,
        std::slice::from_ref(&edit_v1),
        1,
        None,
    );
    let warm = grade_curated(
        &manifest_v1,
        &loaded_v1,
        &baseline_v1,
        std::slice::from_ref(&edit_v1),
        CompareLeg::CoreEval,
        false,
        Some(&base_v1),
        &CandidateGuide::new(&loaded_v1, Some(&cov_v1.case_dep_sets)),
        Some(&store),
        Some(&tc),
        &warm_campaign,
    );
    assert!(
        warm.entries[0]
            .detail
            .as_deref()
            .expect("detail")
            .starts_with("witness-reverified")
    );
    assert!(warm.entries[0].kill_matrix_complete);
    assert_eq!(warm.entries[0].killer_cases, expected_all);

    // Now edit test `b` so it no longer calls `f` (making `b` a non-killer) while `f` itself
    // keeps the exact same World-1 digest! The cached witness's `extra_killers_corpus_digest`
    // must NOT match the edited corpus, so stale `b` must NOT be reported as a killer.
    let src_v2 = "fn f(x: Int) -> Int { x + 1 } test a { f(1) } test b { 42 } test c { f(0) }";
    let path_v2 = named_flow(dir.path(), src_v2, &["a", "b", "c"]);
    let (manifest_v2, loaded_v2, baseline_v2) =
        run_kayo_flow(&path_v2, Some(&[CompareLeg::CoreEval]), None).expect("flow v2");
    let core_v2 = check_and_elaborate(&loaded_v2.base_program).expect("core v2");
    let cov_v2 = collect_flow_spec_coverage(&core_v2, &loaded_v2);
    let base_v2 = core_v2.digest_table();
    let edit_v2 = KayoFlowMutationInput {
        id: "add-to-sub".into(),
        misunderstanding: String::new(),
        expect_survive: false,
        overrides: BTreeMap::from([(
            loaded_v2.entry_path.clone(),
            src_v2.replace("x + 1", "x - 1"),
        )]),
    };
    assert_eq!(
        base_v1.world1_digest, base_v2.world1_digest,
        "editing only a test body keeps World-1 digest identical — the exact stale-witness trap"
    );
    let mut campaign_v2 = schemata::Campaign::prepare(
        &core_v2,
        &loaded_v2,
        std::slice::from_ref(&edit_v2),
        1,
        None,
    );
    campaign_v2.propose(
        &core_v2,
        &loaded_v2,
        &baseline_v2,
        std::slice::from_ref(&edit_v2),
        &NativeBatch::default(),
    );
    let after_edit = grade_curated(
        &manifest_v2,
        &loaded_v2,
        &baseline_v2,
        std::slice::from_ref(&edit_v2),
        CompareLeg::CoreEval,
        false,
        Some(&base_v2),
        &CandidateGuide::new(&loaded_v2, Some(&cov_v2.case_dep_sets)),
        Some(&store),
        Some(&tc),
        &campaign_v2,
    );
    assert_eq!(after_edit.entries[0].status, "killed");
    assert!(
        !after_edit.entries[0].killer_cases.iter().any(|id| id == "b"),
        "stale secondary killer `b` leaked across corpus edit: {:?}",
        after_edit.entries[0].killer_cases
    );

    // Revert back to `v1` with an empty campaign (warm baseline): because `MutantKillWitnessKey`
    // isolates witnesses per `corpus_digest`, `v1`'s exact complete kill set `[a, b, c]` MUST
    // still be recovered in 1 eval without having been poisoned by `v2`!
    let reverted = grade_curated(
        &manifest_v1,
        &loaded_v1,
        &baseline_v1,
        std::slice::from_ref(&edit_v1),
        CompareLeg::CoreEval,
        false,
        Some(&base_v1),
        &CandidateGuide::new(&loaded_v1, Some(&cov_v1.case_dep_sets)),
        Some(&store),
        Some(&tc),
        &warm_campaign,
    );
    assert!(reverted.entries[0].kill_matrix_complete);
    assert_eq!(reverted.entries[0].killer_cases, expected_all);

    // Upgrade test: `v2` stored an incomplete witness (`warm_campaign` had no schemata). Running
    // schemata on `v2` later MUST upgrade `v2`'s cached witness to `kill_matrix_complete = true`!
    let mut upgrade_campaign_v2 = schemata::Campaign::prepare(
        &core_v2,
        &loaded_v2,
        std::slice::from_ref(&edit_v2),
        1,
        None,
    );
    upgrade_campaign_v2.hunt(
        &core_v2,
        &loaded_v2,
        &baseline_v2,
        std::slice::from_ref(&edit_v2),
        &CandidateGuide::new(&loaded_v2, Some(&cov_v2.case_dep_sets)),
    );
    let upgraded_v2 = grade_curated(
        &manifest_v2,
        &loaded_v2,
        &baseline_v2,
        std::slice::from_ref(&edit_v2),
        CompareLeg::CoreEval,
        false,
        Some(&base_v2),
        &CandidateGuide::new(&loaded_v2, Some(&cov_v2.case_dep_sets)),
        Some(&store),
        Some(&tc),
        &upgrade_campaign_v2,
    );
    assert!(upgraded_v2.entries[0].kill_matrix_complete);
    assert_eq!(
        upgraded_v2.entries[0].killer_cases,
        vec!["a".to_owned(), "c".to_owned()]
    );

    // Round-4 P0 regression: `grade_auto` sharing the same mutant World-1 digest with a cached
    // witness whose primary killer (`b`) differs from `campaign.killers` (`a`) MUST preserve
    // `b` in `killed_by_all` and NEVER overwrite CAS with a shrunken complete matrix!
    let base_by_id_v1: BTreeMap<&str, &KayoFlowCaseReport> =
        baseline_v1.cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let cd_v1 = baseline_corpus_digest(
        &loaded_v1,
        Some(&core_v1),
        Some(&manifest_v1),
        &base_by_id_v1,
        CompareLeg::CoreEval,
    );
    let mut_core_v1 = campaign_v1
        .elaborate_curated(&loaded_v1, &edit_v1)
        .expect("mut_core_v1");
    let mut_fp_v1 = MutantFingerprint::from_program(&mut_core_v1);
    let mut seeded = MutantKillWitness::lookup(
        &store,
        &tc,
        base_v1.world1_digest,
        mut_fp_v1.world1_digest,
        mut_fp_v1.world2_digest,
        CompareLeg::CoreEval.as_str(),
        cd_v1,
    )
    .expect("lookup")
    .expect("witness");
    // Swap primary killer to `b` with extras `[a, c]` and complete = true.
    seeded.killer_case_id = "b".into();
    seeded.extra_killer_case_ids = vec!["a".into(), "c".into()];
    seeded.kill_matrix_complete = true;
    seeded.store(&store, &tc).expect("store seeded");

    // Simulate an auto campaign where schemata only proposed `(0, 0)` (`a`) with incomplete matrix.
    let mut auto_camp = schemata::Campaign::prepare(&core_v1, &loaded_v1, &[], 1, None);
    auto_camp.add_sealed(&loaded_v1, "m", mut_core_v1);
    auto_camp.killers[0] = Some((0, 0));
    auto_camp.all_killers[0] = vec![(0, 0)];
    auto_camp.matrix_complete[0] = false;
    let auto_rep = grade_auto(
        &loaded_v1,
        &baseline_v1,
        Some(&cov_v1),
        &auto_camp,
        Some(&AutoWitnesses {
            cache: &store,
            toolchain: &tc,
            base: &base_v1,
            manifest: Some(&manifest_v1),
            reuse: true,
        }),
    );
    let tag = &auto_rep.killed_tags[0];
    assert_eq!(auto_rep.killed_by_all[tag], expected_all);
    assert!(auto_rep.complete_kill_matrix_tags.contains(tag));

    // Round-4 P1 regression: hunt receipt prevents repeated warm-cache re-hunting even when a
    // campaign contains surviving mutants!
    let survivor_core =
        crate::lang::elaborate_spec(&src_v1.replace("x + 1", "x + 1 + 0"))
            .expect("survivor");
    let mut surv_camp = schemata::Campaign::prepare(&core_v1, &loaded_v1, &[], 1, None);
    surv_camp.add_sealed(&loaded_v1, "noop-survivor", survivor_core);
    assert!(surv_camp.needs_matrix_hunt(&store, &tc, base_v1.world1_digest, cd_v1));
    let guide_v1 = CandidateGuide::new(&loaded_v1, Some(&cov_v1.case_dep_sets));
    surv_camp.hunt(&core_v1, &loaded_v1, &baseline_v1, &[], &guide_v1);
    surv_camp.record_hunt_receipt(&store, &tc, base_v1.world1_digest, cd_v1);
    assert!(
        !surv_camp.needs_matrix_hunt(&store, &tc, base_v1.world1_digest, cd_v1),
        "hunt receipt must stop warm-cache re-hunting even when a campaign has surviving mutants"
    );
}

const COUNT_SPEC: &str = "partial fn count(n: Int) -> Int { if n == 0 { 0 } else { count(n - 1) } }
    partial fn deep(n: Int) -> Int { if n == 0 { 0 } else { 1 + deep(n - 1) } }
    test long { count(150000) }
    test nested { deep(20) }
    test inline { count(150000) + 1 }";

fn budget_flow(root: &Path, budget: &str, nested: &str) -> PathBuf {
    let path = named_flow(root, COUNT_SPEC, &["long", "inline", "nested"]);
    let manifest = fs::read_to_string(&path).expect("manifest");
    fs::write(&path, format!("{manifest}{nested}\n{budget}")).expect("budget");
    path
}

#[test]
fn manifest_budget_resolves_entry_over_section_over_default() {
    let dir = tempfile::tempdir().expect("tempdir");
    let limits = |budget: &str, nested: &str| {
        let path = budget_flow(dir.path(), budget, nested);
        let (_, loaded) = prepare_kayo_flow(&path, None).expect("load");
        loaded
            .vectors
            .iter()
            .flat_map(|(_, vs)| vs)
            .map(|v| (v.id.clone(), v.limits))
            .collect::<BTreeMap<_, _>>()
    };
    let host_only = limits("[budget]\ntime_ms = 1", "");
    assert!(host_only.values().all(|&l| l == NormativeLimits::DEFAULT));
    let got = limits(
        "[budget]\ncall_fuel = 500000\ncall_depth = 64\nmemory_mb = 1\njobs = 2",
        "budget = { call_depth = 16, machine_steps = 5 }",
    );
    let section = NormativeLimits {
        call_fuel: 500_000,
        call_depth: 64,
        ..NormativeLimits::DEFAULT
    };
    assert_eq!(got["long"], section);
    assert_eq!(
        got["nested"],
        NormativeLimits {
            call_depth: 16,
            machine_steps: 5,
            ..section
        }
    );
    let path = budget_flow(dir.path(), "", "budget = { time_ms = 1 }");
    assert!(prepare_kayo_flow(&path, None).is_err(), "host keys are section-only");
}

#[test]
fn flow_limits_reach_every_leg_and_isolate_cached_outcomes() {
    let dir = tempfile::tempdir().expect("tempdir");
    let cache = crate::lang::cache::MemoryCache::new();
    let outcomes = artifacts::Outcomes::new(Some(&cache));
    let legs = [CompareLeg::CoreEval, CompareLeg::Native];
    let run = |budget: &str, nested: &str, joint: bool| {
        let path = budget_flow(dir.path(), budget, nested);
        let mut native = NativeBatch::default();
        let (manifest, loaded, report) = run_cached(
            &path,
            Some(&legs),
            None,
            &outcomes,
            joint.then_some(&mut native),
        )
        .expect("flow");
        let rows: BTreeMap<String, String> = report
            .cases
            .iter()
            .map(|c| {
                assert_eq!(c.legs["core-eval"], c.legs["native"], "{}", c.id);
                (c.id.clone(), c.legs["native"].clone())
            })
            .collect();
        (manifest, loaded, report, rows)
    };
    let raised = "[budget]\ncall_fuel = 500000";
    for joint in [true, false] {
        let (.., rows) = run(raised, "", joint);
        assert_eq!(rows["long"], "finished:int(0)");
        assert_eq!(rows["inline"], "finished:int(1)");
        assert_eq!(rows["nested"], "finished:int(20)");
        let (.., rows) = run("", "budget = { call_depth = 16 }", joint);
        assert_eq!(rows["long"], "incomplete:call-fuel-exhausted");
        assert_eq!(rows["inline"], "incomplete:call-fuel-exhausted");
        assert_eq!(rows["nested"], "incomplete:call-depth-limit:16");
    }
    let digest = |budget: &str| {
        let (manifest, loaded, report, _) = run(budget, "", false);
        let rows = report.cases.iter().map(|c| (c.id.as_str(), c)).collect();
        baseline_corpus_digest(&loaded, None, Some(&manifest), &rows, CompareLeg::CoreEval)
    };
    assert_eq!(digest(raised), digest(raised));
    assert_ne!(digest(raised), digest("[budget]\ncall_fuel = 500001"));
}

#[test]
fn mutant_schemata_hunt_uses_vector_limits() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = budget_flow(dir.path(), "[budget]\ncall_fuel = 500000", "");
    let legs = [CompareLeg::CoreEval];
    let (_, loaded, baseline) = run_kayo_flow(&path, Some(&legs), None).expect("flow");
    assert!(baseline.is_clean(), "{}", baseline.render_text());
    let base = check_and_elaborate(&loaded.base_program).expect("base");
    let mutated = COUNT_SPEC.replacen("{ 0 }", "{ 9 }", 1);
    let edit = KayoFlowMutationInput {
        id: "m".into(),
        misunderstanding: "wrong base case".into(),
        expect_survive: false,
        overrides: BTreeMap::from([(loaded.entry_path.clone(), mutated)]),
    };
    let mut campaign =
        schemata::Campaign::prepare(&base, &loaded, std::slice::from_ref(&edit), 1, None);
    let guide = CandidateGuide::new(&loaded, None);
    campaign.hunt(&base, &loaded, &baseline, std::slice::from_ref(&edit), &guide);
    assert!(campaign.hunt_succeeded);
    assert_eq!(campaign.killers, [Some((0, 0))]);
}

/// `narrow` precedes `wide` in the corpus, but only `wide` spans both functions.
#[test]
fn spanning_cases_hunt_first_without_changing_which_mutants_die() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = "fn f(x: Int) -> Int { x + 1 } fn g(x: Int) -> Int { f(x) + 3 } fn dead() -> Int { 5 }
        test narrow { f(1) } test wide { g(2) }";
    let path = named_flow(dir.path(), src, &["narrow", "wide"]);
    let (manifest, loaded, baseline) =
        run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None).expect("flow");
    let core = check_and_elaborate(&loaded.base_program).expect("core");
    let coverage = collect_flow_spec_coverage(&core, &loaded);
    let deps = Some(&coverage.case_dep_sets);
    let guided = CandidateGuide::new(&loaded, deps);
    assert_eq!(guided.spanning, ["wide"].into());
    let unranked = CandidateGuide {
        deps,
        spanning: std::collections::BTreeSet::new(),
    };
    let edits: Vec<_> = [("f", "x + 1", "x + 9"), ("g", "+ 3", "+ 4"), ("dead", "{ 5 }", "{ 6 }")]
        .map(|(id, find, replace)| KayoFlowMutationInput {
            id: id.into(),
            misunderstanding: String::new(),
            expect_survive: id == "dead",
            overrides: BTreeMap::from([(loaded.entry_path.clone(), src.replace(find, replace))]),
        })
        .into();
    let rows: BTreeMap<_, _> = baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let order = |guide: &CandidateGuide<'_>| -> Vec<&str> {
        let mutant = elaborate_mutant(&loaded, &edits[0].overrides).expect("mutant");
        let fingerprint = MutantFingerprint::from_program(&mutant);
        curated_candidates(&edits[0], &loaded, &rows, CompareLeg::CoreEval, guide, &fingerprint)
            .into_iter()
            .map(|(_, vi, si)| loaded.vectors[si].1[vi].id.as_str())
            .collect()
    };
    assert_eq!(order(&unranked), ["narrow", "wide"]);
    assert_eq!(order(&guided), ["wide", "narrow"]);

    let grade = |guide: &CandidateGuide<'_>, hunt: bool| {
        let mut campaign = schemata::Campaign::prepare(&core, &loaded, &edits, 2, None);
        if hunt {
            campaign.hunt(&core, &loaded, &baseline, &edits, guide);
            assert!(campaign.hunt_succeeded);
        }
        grade_curated(
            &manifest,
            &loaded,
            &baseline,
            &edits,
            CompareLeg::CoreEval,
            false,
            None,
            guide,
            None,
            None,
            &campaign,
        )
        .entries
        .into_iter()
        .map(|e| (e.id, e.status, e.holds, e.killer_case))
        .collect::<Vec<_>>()
    };
    let verdicts = |rows: &[(String, String, bool, Option<String>)]| -> Vec<_> {
        rows.iter().map(|(id, status, holds, _)| (id.clone(), status.clone(), *holds)).collect()
    };
    let first = grade(&guided, true);
    assert_eq!(first, grade(&guided, true));
    assert_eq!(first, grade(&guided, false));
    assert_eq!(first[0].3.as_deref(), Some("wide"));
    assert_eq!(first[2].1, "survived");
    let baseline_order = grade(&unranked, true);
    assert_eq!(baseline_order[0].3.as_deref(), Some("narrow"));
    assert_eq!(verdicts(&first), verdicts(&baseline_order));
}

struct AutoFixture {
    _dir: tempfile::TempDir,
    loaded: LoadedFlowSpec,
    baseline: KayoFlowReport,
    core: CoreProgram,
    base: CoreDigestTable,
    coverage: FlowSpecCoverage,
    store: crate::lang::cache::MemoryCache,
}

impl AutoFixture {
    fn new(src: &str, tests: &[&str]) -> Self {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = named_flow(dir.path(), src, tests);
        let (_, loaded, baseline) =
            run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None).expect("flow");
        assert!(baseline.is_clean(), "{}", baseline.render_text());
        let core = check_and_elaborate(&loaded.base_program).expect("core");
        let coverage = collect_flow_spec_coverage(&core, &loaded);
        Self {
            _dir: dir,
            base: core.digest_table(),
            loaded,
            baseline,
            core,
            coverage,
            store: crate::lang::cache::MemoryCache::new(),
        }
    }

    fn grade(
        &self,
        mutant: &CoreProgram,
        coverage: Option<&FlowSpecCoverage>,
        reuse: bool,
    ) -> MutationKillReport {
        let mut campaign = schemata::Campaign::prepare(&self.core, &self.loaded, &[], 1, None);
        campaign.add_sealed(&self.loaded, "m", mutant.clone());
        grade_auto(
            &self.loaded,
            &self.baseline,
            coverage,
            &campaign,
            Some(&AutoWitnesses {
                cache: &self.store,
                toolchain: &ToolchainId::ephemeral(),
                base: &self.base,
                manifest: None,
                reuse,
            }),
        )
    }

    /// Key of the outcome of `mutant` on every case, the replay set of a grade without coverage.
    fn key(&self, mutant: &CoreProgram) -> Option<CacheKey> {
        let rows: BTreeMap<_, _> =
            self.baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
        let tc = ToolchainId::ephemeral();
        let witnesses = AutoWitnesses {
            cache: &self.store,
            toolchain: &tc,
            base: &self.base,
            manifest: None,
            reuse: true,
        };
        witnesses.non_kill_key(
            &self.loaded,
            &MutantFingerprint::from_program(mutant),
            baseline_corpus_digest(&self.loaded, None, None, &rows, CompareLeg::CoreEval),
            &auto_candidates(&self.loaded, &rows),
        )
    }

    fn stored(&self, mutant: &CoreProgram) -> Option<AutoNonKill> {
        load_outcome_record(&self.store, &self.key(mutant)?)
    }

    fn forge(&self, mutant: &CoreProgram, detail: &str) {
        let forged = AutoNonKill::Incomplete {
            detail: detail.into(),
        };
        store_outcome_record(&self.store, &self.key(mutant).expect("hook-free"), &forged);
    }
}

const LOOP_SPEC: &str = "partial fn spin(n: Int) -> Int { if n == 0 { 0 } else { spin(n - 1) } }
    fn pick(x: Int) -> Int { x } test a { spin(pick(1)) } test b { spin(pick(2)) }";

#[test]
fn auto_survivor_is_reused_except_under_paranoid() {
    let src = "fn f(x: Int) -> Int { x + 1 } test a { f(1) }";
    let fx = AutoFixture::new(src, &["a"]);
    let mutant = crate::lang::elaborate_spec(&src.replace("x + 1", "x + 1 + 0")).expect("mutant");
    let cold = fx.grade(&mutant, None, true);
    assert_eq!(cold.survived.len(), 1);
    assert_eq!(fx.stored(&mutant), Some(AutoNonKill::Survived));
    assert_eq!(fx.grade(&mutant, None, true), cold);

    fx.forge(&mutant, "forged");
    let warm = fx.grade(&mutant, None, true);
    assert_eq!(warm.inconclusive.values().collect::<Vec<_>>(), ["forged"], "read from CAS");
    assert_eq!(fx.grade(&mutant, None, false), cold, "paranoid ignores the record");
    assert_eq!(fx.stored(&mutant), Some(AutoNonKill::Survived), "and repairs it");
}

#[test]
fn deterministic_incomplete_auto_mutant_is_reused() {
    let fx = AutoFixture::new(LOOP_SPEC, &["a", "b"]);
    let mutant =
        crate::lang::elaborate_spec(&LOOP_SPEC.replace("n - 1", "n + 1")).expect("mutant");
    let cold = fx.grade(&mutant, None, true);
    assert_eq!(cold.inconclusive.len(), 1);
    let detail = cold.inconclusive.values().next().expect("detail");
    assert!(detail.contains("fuel-exhausted"), "{detail}");
    assert_eq!(
        fx.stored(&mutant),
        Some(AutoNonKill::Incomplete {
            detail: detail.clone()
        })
    );
    assert_eq!(fx.grade(&mutant, None, true), cold);
    fx.forge(&mutant, "forged");
    let warm = fx.grade(&mutant, None, true);
    assert_eq!(warm.inconclusive.values().collect::<Vec<_>>(), ["forged"]);
}

#[test]
fn incomplete_followed_by_a_tool_error_is_not_cached() {
    let mut fx = AutoFixture::new(LOOP_SPEC, &["a", "b"]);
    let mutant =
        crate::lang::elaborate_spec(&LOOP_SPEC.replace("n - 1", "n + 1")).expect("mutant");
    // The second vector names a test that no program declares, so replaying it is a tool error.
    fx.loaded.vectors[1].1[0].test_name = "absent".into();
    let report = fx.grade(&mutant, None, true);
    let detail = report.inconclusive.values().next().expect("inconclusive");
    assert!(detail.starts_with("incomplete on a"), "{detail}");
    assert_eq!(fx.stored(&mutant), None);
    assert_eq!(fx.store.blob_count(), 0);
}

#[test]
fn timeouts_and_tool_errors_are_not_reproducible() {
    let fx = AutoFixture::new(LOOP_SPEC, &["a"]);
    let stops = |status: &str, text: &str| {
        let mut case = fx.baseline.cases[0].clone();
        case.legs.insert("core-eval".into(), text.into());
        stops_reproducibly(status, &case)
    };
    for text in [
        "incomplete:call-fuel-exhausted",
        "incomplete:fuel-exhausted:200000",
        "incomplete:call-depth-limit:512",
        "incomplete:ddg-step-limit:500000",
    ] {
        assert!(stops("incomplete", text), "{text}");
        assert!(!stops("error", text));
        assert!(!stops("not_run", text));
    }
    for text in ["incomplete:timeout", "incomplete:oom", "incomplete:memory-limit"] {
        assert!(!stops("incomplete", text), "{text}");
    }
}

#[test]
fn cached_survivor_recomputes_reachability_from_current_coverage() {
    let src = "fn f(x: Int) -> Int { x + 1 } test a { f(1) }";
    let fx = AutoFixture::new(src, &["a"]);
    let mutant = crate::lang::elaborate_spec(&src.replace("x + 1", "x + 1 + 0")).expect("mutant");
    let blind = fx.grade(&mutant, None, true);
    assert!(blind.coverage_lies.is_empty() && blind.unreached.is_empty());
    let blobs = fx.store.blob_count();

    let covered = fx.grade(&mutant, Some(&fx.coverage), true);
    assert_eq!(covered.survived, blind.survived);
    assert_eq!(covered.coverage_lies, blind.survived);
    assert!(covered.unreached.is_empty());

    // Only a transitive dependency left: replayed, but no longer a coverage hit.
    let mut indirect = fx.coverage.clone();
    let deps = indirect.case_dep_sets.get_mut("a").expect("deps");
    for (key, digest) in std::mem::take(&mut deps.semantic_deps) {
        deps.transitive_deps.insert(key, digest);
    }
    let indirect = fx.grade(&mutant, Some(&indirect), true);
    assert_eq!(indirect.survived, blind.survived);
    assert!(indirect.coverage_lies.is_empty() && indirect.unreached.is_empty());
    assert_eq!(fx.store.blob_count(), blobs, "every grade above reused one record");

    let mut outside = fx.coverage.clone();
    let deps = outside.case_dep_sets.get_mut("a").expect("deps");
    deps.semantic_deps.clear();
    deps.transitive_deps.clear();
    let unreached = fx.grade(&mutant, Some(&outside), true);
    assert_eq!(unreached.unreached, blind.survived);
    assert!(unreached.coverage_lies.is_empty());
}

#[test]
fn paranoid_keeps_a_complete_stored_kill_matrix() {
    let src = "fn f(x: Int) -> Int { x + 1 } test a { f(1) } test b { f(2) }";
    let fx = AutoFixture::new(src, &["a", "b"]);
    let mutant = crate::lang::elaborate_spec(&src.replace("x + 1", "x + 9")).expect("mutant");
    assert_eq!(fx.grade(&mutant, None, true).killed, 1);
    let rows: BTreeMap<_, _> = fx.baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let corpus = baseline_corpus_digest(&fx.loaded, None, None, &rows, CompareLeg::CoreEval);
    let fingerprint = MutantFingerprint::from_program(&mutant);
    let tc = ToolchainId::ephemeral();
    let lookup = || {
        MutantKillWitness::lookup(
            &fx.store,
            &tc,
            fx.base.world1_digest,
            fingerprint.world1_digest,
            fingerprint.world2_digest,
            CompareLeg::CoreEval.as_str(),
            corpus,
        )
        .expect("lookup")
        .expect("witness")
    };
    let mut complete = lookup();
    complete.extra_killer_case_ids = vec!["b".into()];
    complete.kill_matrix_complete = true;
    complete.store(&fx.store, &tc).expect("complete witness");
    assert_eq!(fx.grade(&mutant, None, true).complete_kill_matrix_tags.len(), 1);
    let paranoid = fx.grade(&mutant, None, false);
    assert_eq!(paranoid.killed, 1);
    assert!(paranoid.complete_kill_matrix_tags.is_empty(), "the stored matrix is not trusted");
    assert_eq!(lookup(), complete);
}

#[cfg(feature = "wasm-hooks")]
#[test]
fn auto_non_kills_are_never_cached_with_live_hooks() {
    use kayo_hooks::{GuestPoolConfig, WasmHookRuntime};
    let src = "fn f(x: Int) -> Int { x + 1 } test a { f(1) }";
    let mut fx = AutoFixture::new(src, &["a"]);
    let wat = r#"(component
        (core module $m (func (export "read") (param i32) (result i32) i32.const 0))
        (core instance $i (instantiate $m))
        (func $read (param "addr" u16) (result u8) (canon lift (core func $i "read")))
        (instance $bus (export "read" (func $read)))
        (export "kayo:spec/bus-mem@0.1.0" (instance $bus)))"#;
    let buf = wast::parser::ParseBuffer::new(wat).expect("lex");
    let bytes = wast::parser::parse::<wast::Wat>(&buf)
        .expect("wat")
        .encode()
        .expect("encode");
    let runtime =
        WasmHookRuntime::from_wasm_bytes(&bytes, GuestPoolConfig::default()).expect("hook");
    fx.loaded.wasm_hooks.insert("BusMem".into(), Arc::new(runtime));
    let mutant = crate::lang::elaborate_spec(&src.replace("x + 1", "x + 1 + 0")).expect("mutant");
    assert_eq!(fx.grade(&mutant, None, true).survived.len(), 1);
    assert!(fx.key(&mutant).is_none());
    assert_eq!(fx.store.blob_count(), 0);
}
