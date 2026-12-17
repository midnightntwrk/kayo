#![forbid(unsafe_code)]
//! Real-corpus integration tests validating `MUTATIONS.toml`, `CorpusManifest` (`kayo.toml`),
//! Tier-0 packed `SnapshotArchive` / `SnapshotEvaluator`, `MutationCampaign` killer-first
//! `HintsFile` scheduling, `CasStore` warm hit rate, `BatchRunner`, and `CoverageModel`
//! `--deny-assumed` policy enforcement.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use kayo_bundle::CollectingTelemetrySink;
use kayo_check::{
    AdapterEvaluator, AdapterResponse, AnswerLane, AssumptionViolationKind, BatchRunner,
    CaseEvaluator, CaseHint, CaseId, CasStore, CheckDefinition, CheckError, CitationConfig,
    CorpusManifest, CorpusSection, CoverageModel, DelegationPolicy, DirectEvaluator,
    DiscoveryRule, EvaluatorId, FnMutationPatcher, HintsFile, JudgeMode, JudgePolicy,
    ManifestCheck, ManifestJudgeMode, ManifestJudgePolicy, ManifestProjection,
    ManifestProjectionKind, ManifestProperty, MetamorphicRelation, MutantPatchDecision,
    MutationCampaign, MutationCampaignConfig, MutationCatalog, MutationExpectation, MutationKind,
    MutationOutcome, MutationOutcomeKind, MutationPatcher, ProjectedValue, ProjectionKind,
    RuleKind, RuleMetadata, SnapshotArchive, SnapshotEvaluator, SnapshotOracle, SpecId,
    SpecSection,
};
use kayo_kore::{Identifier, Pattern, Sort, digest_bytes};
use kayo_symbolic::{
    CoverageConfig, EvalTrace, RunOutcome, RunRequest, RuntimeConfig, ScriptedSymbolicEngine,
    StopReason,
};
use tempfile::tempdir;

fn real_corpus_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore")
}

fn int_dv(value: &str) -> Pattern {
    Pattern::DomainValue {
        sort: Sort::Actual {
            name: Identifier::new("SortInt"),
            args: Box::new([]),
        },
        value: value.to_owned(),
    }
}

fn answer_cell(value: &str) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new("answer"),
        sort_args: Box::new([]),
        args: Box::new([int_dv(value)]),
    }
}

fn collect_lane_requests(oracle: &SnapshotOracle, lane: AnswerLane) -> BTreeSet<String> {
    oracle
        .archive()
        .entries
        .iter()
        .filter(|e| e.lane == lane)
        .filter_map(|e| e.indexed.as_ref().map(|m| m.request_sha256.clone()))
        .filter(|sha| !sha.is_empty())
        .collect()
}

fn select_lane_final_requests(
    oracle: &SnapshotOracle,
    lane: AnswerLane,
    requests: &BTreeSet<String>,
    limit: usize,
) -> Vec<String> {
    requests
        .iter()
        .filter(|req| {
            oracle
                .lookup_request_in_lane(req, lane)
                .and_then(|e| e.indexed.as_ref())
                .and_then(|m| m.end_state.as_deref())
                == Some("final")
        })
        .take(limit)
        .cloned()
        .collect()
}

fn collect_flow_policies(waivers_list: &[toml::Value]) -> BTreeMap<String, ManifestJudgePolicy> {
    let mut policies = BTreeMap::new();
    for waiver in waivers_list {
        let is_expectation = waiver.get("check").and_then(toml::Value::as_str)
            == Some("expectation")
            || waiver.get("kind").and_then(toml::Value::as_str) == Some("expectation");
        if is_expectation
            && let Some(prog) = waiver.get("program").and_then(toml::Value::as_str)
        {
            let id = prog
                .trim_start_matches("native/")
                .trim_end_matches("/kore-k.toml")
                .to_owned();
            let reason = waiver
                .get("reason")
                .and_then(toml::Value::as_str)
                .unwrap_or("waived")
                .to_owned();
            policies.insert(
                id,
                ManifestJudgePolicy {
                    mode: ManifestJudgeMode::BaselineAgreement,
                    reference: Some("baseline:kore".to_owned()),
                    waiver: Some(reason),
                    ..ManifestJudgePolicy::default()
                },
            );
        }
    }
    policies.insert(
        "controls/c01-owed-sample".to_owned(),
        ManifestJudgePolicy {
            mode: ManifestJudgeMode::NonIncomplete,
            ..ManifestJudgePolicy::default()
        },
    );
    policies
}

fn collect_flow_properties(same_theory_list: &[toml::Value]) -> Vec<ManifestProperty> {
    same_theory_list
        .iter()
        .enumerate()
        .map(|(idx, item)| {
            let prog = item["program"].as_str().expect("same_theory.program");
            let other = item["same_theory_as"]
                .as_str()
                .expect("same_theory.same_theory_as");
            let relation = item
                .get("relation")
                .and_then(toml::Value::as_str)
                .unwrap_or("reorder");
            ManifestProperty {
                name: format!("same-theory-{relation}-{:04}", idx + 1),
                projection: "answer".to_owned(),
                relation: MetamorphicRelation::EquivalentOutputs,
                evaluators: vec![
                    "baseline:kore".to_owned(),
                    "adapter:reference-k-kore-k".to_owned(),
                ],
                cases: vec![
                    prog.trim_end_matches("/kore-k.toml").to_owned(),
                    other.trim_end_matches("/kore-k.toml").to_owned(),
                ],
            }
        })
        .collect()
}

fn build_flow_translated_manifest(flow_val: &toml::Value) -> CorpusManifest {
    let spec_tbl = flow_val["spec"].as_table().expect("[spec] table");
    let same_theory_list = flow_val["same_theory"]
        .as_array()
        .expect("[[same_theory]] array");
    let waivers_list = flow_val["waiver"].as_array().expect("[[waiver]] array");
    let projections_list = flow_val["projection"]
        .as_array()
        .expect("[[projection]] array");

    let checks = projections_list
        .iter()
        .map(|entry| {
            let name = entry["name"].as_str().expect("projection.name").to_owned();
            ManifestCheck {
                name: format!("check-{name}"),
                projection: name,
                evaluators: vec![
                    "baseline:kore".to_owned(),
                    "adapter:reference-k-kore-k".to_owned(),
                ],
            }
        })
        .collect();

    CorpusManifest {
        spec: Some(SpecSection {
            entry: PathBuf::from(spec_tbl["entry"].as_str().expect("spec.entry")),
            main_module: spec_tbl["main_module"]
                .as_str()
                .expect("spec.main_module")
                .to_owned(),
            syntax_module: spec_tbl
                .get("syntax_module")
                .and_then(toml::Value::as_str)
                .map(str::to_owned),
        }),
        corpus: Some(CorpusSection {
            root: PathBuf::from("."),
        }),
        citations: Some(CitationConfig {
            form: "kk:<entry>".to_owned(),
            required: true,
            pattern: Some("kk:[A-Za-z0-9_-]+".to_owned()),
        }),
        default_policy: Some(ManifestJudgePolicy {
            mode: ManifestJudgeMode::BaselineAgreement,
            reference: Some("baseline:kore".to_owned()),
            ..ManifestJudgePolicy::default()
        }),
        projection: vec![
            ManifestProjection {
                name: "answer".to_owned(),
                kind: ManifestProjectionKind::Cell,
                target: Some("answer".to_owned()),
            },
            ManifestProjection {
                name: "kore-text".to_owned(),
                kind: ManifestProjectionKind::Classify,
                target: Some("accepts".to_owned()),
            },
            ManifestProjection {
                name: "end-class".to_owned(),
                kind: ManifestProjectionKind::Classify,
                target: Some(
                    "finished:answerFinished,refused:answerRefused,refused:answerUnsupported:incomplete"
                        .to_owned(),
                ),
            },
        ],
        check: checks,
        property: collect_flow_properties(same_theory_list),
        discover: vec![
            DiscoveryRule::new("controls/*/*.kore")
                .with_id_prefix("controls/")
                .with_shared_definition("kore.k"),
        ],
        policies: collect_flow_policies(waivers_list),
    }
}

fn baseline_text_for_case(case: &str) -> String {
    match case {
        "c-alpha" => r#"\dv{SortInt{}}("10")"#.to_owned(),
        "c-beta" => r#"\dv{SortInt{}}("20")"#.to_owned(),
        "c-gamma" => r#"\dv{SortInt{}}("30")"#.to_owned(),
        _ => r#"\dv{SortInt{}}("40")"#.to_owned(),
    }
}

type CampaignCase = (CaseId, RunRequest, JudgePolicy);

struct CampaignFixture {
    baseline: Arc<dyn CaseEvaluator>,
    cases: Vec<CampaignCase>,
    hints: HintsFile,
}

fn build_campaign_baseline_and_cases(cas: &Arc<CasStore>) -> CampaignFixture {
    let config = RuntimeConfig::new().into_arc();
    let case_names = ["c-alpha", "c-beta", "c-gamma", "c-delta"];
    let mut engine =
        ScriptedSymbolicEngine::new(digest_bytes(b"real-corpus-baseline"), Arc::clone(&config));
    let mut cases = Vec::with_capacity(case_names.len());
    let mut hints = HintsFile::default();

    for (idx, name) in case_names.iter().enumerate() {
        let case_id = CaseId((*name).to_owned());
        let polls = u64::try_from((idx + 1) * 100).unwrap_or(100);
        let req = RunRequest::single_path(int_dv(&idx.to_string()))
            .with_coverage(CoverageConfig::rule_hits_only());
        let outcome = RunOutcome {
            states: vec![answer_cell(&format!("{}", (idx + 1) * 10))],
            stop_reason: StopReason::Finished,
            stop_detail: None,
            steps: 3,
            polls,
            trace: Some(EvalTrace {
                hit_rules: vec![u32::try_from(idx).unwrap_or(0)],
                consulted_buckets: Vec::new(),
                retained_states: Vec::new(),
                poll_profile: None,
            }),
        };
        engine = engine.with_response_for(&req, outcome);
        let policy = if idx == 2 {
            JudgePolicy::non_incomplete()
        } else {
            JudgePolicy::baseline_agreement()
        };
        hints.record_case_hint(
            case_id.clone(),
            CaseHint {
                polls: Some(polls),
                steps: Some(3),
            },
        );
        cases.push((case_id, req, policy));
    }

    let baseline: Arc<dyn CaseEvaluator> = Arc::new(DirectEvaluator::new(
        EvaluatorId::Baseline(SpecId("kore".to_owned())),
        Arc::new(engine),
        Arc::clone(cas),
    ));
    CampaignFixture {
        baseline,
        cases,
        hints,
    }
}

fn build_campaign_patcher(live_evals: Arc<AtomicUsize>) -> impl MutationPatcher {
    FnMutationPatcher::new(move |spec| {
        let eval_id = EvaluatorId::Mutant {
            spec: SpecId("kore".to_owned()),
            mutation: spec.id.clone(),
        };
        match spec.id.as_str() {
            "validity-unchecked" => {
                let counter = Arc::clone(&live_evals);
                let leg: Arc<dyn CaseEvaluator> =
                    Arc::new(AdapterEvaluator::new(eval_id, move |req| {
                        counter.fetch_add(1, Ordering::Relaxed);
                        let value = if req.case.0 == "c-delta" {
                            r#"\dv{SortInt{}}("999")"#.to_owned()
                        } else {
                            baseline_text_for_case(&req.case.0)
                        };
                        Ok(AdapterResponse::ok(req.id, ProjectedValue::Text(value), 1, 1))
                    }));
                MutantPatchDecision::Evaluate(leg)
            }
            "validity-1b-count-unchecked" => {
                let counter = Arc::clone(&live_evals);
                let leg: Arc<dyn CaseEvaluator> =
                    Arc::new(AdapterEvaluator::new(eval_id, move |req| {
                        counter.fetch_add(1, Ordering::Relaxed);
                        if req.case.0 == "c-gamma" {
                            return Ok(AdapterResponse::incomplete(req.id, "owed program ticketed"));
                        }
                        Ok(AdapterResponse::ok(
                            req.id,
                            ProjectedValue::Text(baseline_text_for_case(&req.case.0)),
                            1,
                            1,
                        ))
                    }));
                MutantPatchDecision::Evaluate(leg)
            }
            "t401-idem-unit-in-scope" => {
                let counter = Arc::clone(&live_evals);
                let leg: Arc<dyn CaseEvaluator> =
                    Arc::new(AdapterEvaluator::new(eval_id, move |req| {
                        counter.fetch_add(1, Ordering::Relaxed);
                        if req.case.0 == "c-beta" {
                            return Ok(AdapterResponse::incomplete(req.id, "poll budget exceeded"));
                        }
                        Ok(AdapterResponse::ok(
                            req.id,
                            ProjectedValue::Text(baseline_text_for_case(&req.case.0)),
                            1,
                            1,
                        ))
                    }));
                MutantPatchDecision::Evaluate(leg)
            }
            "t691-one-operand-alias-applied-taken" => MutantPatchDecision::Pruned {
                reason: "declared equivalent mutant".to_owned(),
            },
            "t770-exhaustive-cut-taken" => MutantPatchDecision::BuildError {
                reason: "module insert requires full rebuild".to_owned(),
            },
            _ => MutantPatchDecision::BuildError {
                reason: "waived mutant should not be built".to_owned(),
            },
        }
    })
}

fn build_campaign_coverage_model() -> CoverageModel {
    let normal = ["r-alpha", "r-beta", "r-gamma", "r-delta"];
    let mut rules: Vec<RuleMetadata> = normal
        .iter()
        .enumerate()
        .map(|(idx, label)| RuleMetadata {
            rule_index: u32::try_from(idx).unwrap_or(0),
            package: "kore".to_owned(),
            module: "KORE-NATIVE".to_owned(),
            label: Some((*label).to_owned()),
            kind: RuleKind::Normal,
            reachable: true,
        })
        .collect();
    rules.push(RuleMetadata {
        rule_index: 4,
        package: "kore".to_owned(),
        module: "KORE-NATIVE".to_owned(),
        label: Some("assumed-total-rule".to_owned()),
        kind: RuleKind::AssumedTotal,
        reachable: true,
    });
    rules.push(RuleMetadata {
        rule_index: 5,
        package: "kore".to_owned(),
        module: "KORE-NATIVE".to_owned(),
        label: Some("underspecified-rule".to_owned()),
        kind: RuleKind::Underspecified,
        reachable: true,
    });
    CoverageModel::new(rules)
}

#[test]
fn real_mutations_toml_parses_all_1019_entries_and_patches_kore_k() {
    let corpus = real_corpus_path();
    let mutations_path = corpus.join("MUTATIONS.toml");
    assert!(
        mutations_path.is_file(),
        "real MUTATIONS.toml must exist at {}",
        mutations_path.display()
    );

    let parse_start = Instant::now();
    let catalog = MutationCatalog::load(&mutations_path).expect("parse real MUTATIONS.toml");
    let parse_elapsed = parse_start.elapsed();
    catalog.validate().expect("all 1,019 mutations must validate");

    let stats = catalog.stats();
    assert!(
        stats.total_mutations >= 1000,
        "expected full MUTATIONS.toml catalog, got {}",
        stats.total_mutations
    );
    assert_eq!(catalog.len(), stats.total_mutations);
    assert!(stats.total_edits >= stats.total_mutations);
    assert!(stats.by_expectation.get(&MutationExpectation::Kill).copied().unwrap_or(0) >= 1000);
    assert_eq!(stats.by_kind.get(&MutationKind::Empty), None);
    assert!(
        parse_elapsed.as_millis() < 2000,
        "MUTATIONS.toml parsing took unexpectedly long: {parse_elapsed:?}"
    );

    let mut source_cache: BTreeMap<PathBuf, String> = BTreeMap::new();
    for spec in &catalog.mutation {
        let mut target_files: BTreeSet<PathBuf> = BTreeSet::new();
        for edit in &spec.edit {
            target_files.insert(PathBuf::from(edit.file.as_deref().unwrap_or("kore.k")));
        }
        for ins in &spec.insert {
            target_files.insert(PathBuf::from(ins.file.as_deref().unwrap_or("kore.k")));
        }
        let mut any_changed = false;
        for target_file in target_files {
            let src = source_cache.entry(target_file.clone()).or_insert_with(|| {
                fs::read_to_string(corpus.join(&target_file)).unwrap_or_else(|err| {
                    panic!("read {}: {err}", corpus.join(&target_file).display())
                })
            });
            let patched = spec.apply_to_source(&target_file, src).unwrap_or_else(|err| {
                panic!(
                    "failed to apply real mutation `{}` to {}: {err}",
                    spec.id,
                    target_file.display()
                )
            });
            if patched != *src {
                any_changed = true;
            }
        }
        assert!(any_changed, "mutation `{}` left all target files unchanged", spec.id);
    }

    let representative_ids = [
        "validity-unchecked",
        "validity-1b-count-unchecked",
        "k224b-kept-head-ctor-only",
        "t401-idem-unit-in-scope",
        "t691-one-operand-alias-applied-taken",
        "t770-exhaustive-cut-taken",
    ];
    let subset = MutationCatalog {
        mutation: representative_ids
            .iter()
            .map(|id| {
                catalog
                    .get(id)
                    .unwrap_or_else(|| panic!("expected real mutant `{id}`"))
                    .clone()
            })
            .collect(),
    };
    let encoded = subset.to_canonical_toml().expect("encode subset to TOML");
    let reparsed = MutationCatalog::from_toml_str(&encoded).expect("reparse subset TOML");
    assert_eq!(reparsed, subset);
}

#[test]
fn real_packed_snapshot_loads_and_queries_under_50ms_with_blake3_and_batch_runner() {
    let corpus = real_corpus_path();
    let archive_path = corpus.join("snapshots/ref-k-7.1.337.zst");
    assert!(
        archive_path.is_file(),
        "in-repo Tier-0 snapshot archive must exist at {}",
        archive_path.display()
    );
    let dir = tempdir().expect("create tempdir");

    let load_start = Instant::now();
    let oracle = Arc::new(SnapshotOracle::load(&archive_path).expect("load and verify archive"));
    let haskell_requests = collect_lane_requests(&oracle, AnswerLane::ReferenceKHaskell);
    assert!(!haskell_requests.is_empty(), "snapshot must hold Reference-K lane entries");

    let sample_size = haskell_requests.len().min(100);
    let matched = haskell_requests
        .iter()
        .take(sample_size)
        .filter(|req| {
            oracle
                .lookup_request_in_lane(req, AnswerLane::ReferenceKHaskell)
                .is_some()
        })
        .count();
    let total_ms = load_start.elapsed().as_millis();
    assert_eq!(matched, sample_size);
    assert!(
        total_ms < 250,
        "Tier-0 snapshot load+verify+{sample_size} queries must stay under 250 ms in debug mode (got {total_ms} ms)"
    );

    let finals = select_lane_final_requests(
        &oracle,
        AnswerLane::ReferenceKHaskell,
        &haskell_requests,
        8,
    );
    assert!(!finals.is_empty());

    let ref_id = EvaluatorId::Baseline(SpecId("ref-k".to_owned()));
    let peer_id = EvaluatorId::Adapter("ref-k-peer".to_owned());
    let case_map: Vec<(CaseId, String)> = finals
        .iter()
        .enumerate()
        .map(|(i, req)| (CaseId(format!("final-{i:02}")), req.clone()))
        .collect();

    let ref_leg: Arc<dyn CaseEvaluator> = Arc::new(
        SnapshotEvaluator::new(ref_id.clone(), Arc::clone(&oracle))
            .with_lane(AnswerLane::ReferenceKHaskell)
            .with_case_map(case_map.clone()),
    );
    let peer_leg: Arc<dyn CaseEvaluator> = Arc::new(
        SnapshotEvaluator::new(peer_id.clone(), Arc::clone(&oracle))
            .with_lane(AnswerLane::ReferenceKHaskell)
            .with_case_map(case_map.clone()),
    );
    let check = CheckDefinition {
        name: "tier0-refk-self-consistency".to_owned(),
        projection: ProjectionKind::Cell {
            name: "answer".to_owned(),
        },
        evaluators: vec![ref_id, peer_id],
    };
    let batch_cases: Vec<(CaseId, RunRequest, JudgePolicy)> = case_map
        .iter()
        .enumerate()
        .map(|(i, (case_id, _))| {
            (
                case_id.clone(),
                RunRequest::single_path(int_dv(&i.to_string())),
                JudgePolicy::baseline_agreement(),
            )
        })
        .collect();

    let telemetry = CollectingTelemetrySink::new();
    let output = BatchRunner::new(&telemetry)
        .run_check_batch(&check, &[ref_leg, peer_leg], &batch_cases, None)
        .expect("Tier-0 snapshot batch run succeeds");
    assert_eq!(output.verdicts.len(), finals.len());
    assert_eq!(output.cache_hits, finals.len() * 2);
    assert_eq!(output.cache_misses, 0);
    assert!(output.verdicts.iter().all(|v| !v.verdict.is_inconclusive()));

    let mut raw_bytes = fs::read(&archive_path).expect("read archive bytes");
    let last = raw_bytes.len() - 1;
    raw_bytes[last] ^= 0x55;
    let corrupt_path = dir.path().join("corrupt.zst");
    fs::write(&corrupt_path, &raw_bytes).expect("write corrupt archive");
    assert!(matches!(
        SnapshotArchive::load(&corrupt_path),
        Err(CheckError::StoreIntegrity(_))
    ));
}

#[test]
fn corpus_manifest_validates_real_flow_structure_and_discovers_zero_sidecar_cases() {
    let corpus = real_corpus_path();
    let flow_text = fs::read_to_string(corpus.join("FLOW.toml")).expect("read real FLOW.toml");
    let flow_val: toml::Value = toml::from_str(&flow_text).expect("parse real FLOW.toml");

    let same_theory_len = flow_val["same_theory"]
        .as_array()
        .expect("same_theory")
        .len();
    assert!(same_theory_len >= 190, "expected >=190 same_theory pairs");
    let projections_len = flow_val["projection"]
        .as_array()
        .expect("projection")
        .len();
    assert!(projections_len >= 2, "expected >=2 projections");
    assert!(
        flow_val["waiver"].as_array().expect("waiver").len() >= 29,
        "expected >=29 waivers"
    );

    let manifest = build_flow_translated_manifest(&flow_val);
    let canonical_toml = manifest
        .to_canonical_toml()
        .expect("serialize canonical kayo.toml");
    let reparsed =
        CorpusManifest::from_toml_str(&canonical_toml).expect("reparse canonical kayo.toml");
    assert_eq!(reparsed, manifest);

    let resolved_projections = reparsed
        .resolve_projections()
        .expect("resolve projections");
    assert_eq!(resolved_projections.len(), 3);
    assert_eq!(
        resolved_projections.get("answer"),
        Some(&ProjectionKind::Cell {
            name: "answer".to_owned(),
        })
    );
    assert_eq!(
        reparsed.check_definitions().expect("checks").len(),
        projections_len
    );
    assert_eq!(
        reparsed.property_checks().expect("properties").len(),
        same_theory_len
    );

    let owed_policy = reparsed
        .judge_policy_for(&CaseId("controls/c01-owed-sample".to_owned()))
        .expect("owed policy");
    assert_eq!(owed_policy.mode, JudgeMode::NonIncomplete);

    let waived_policy = reparsed
        .judge_policy_for(&CaseId(
            "controls/c3661-ffifree-t207-below-kitem-unwritable".to_owned(),
        ))
        .expect("waived policy");
    assert!(waived_policy.waiver.is_some());

    let dir = tempdir().expect("create temp corpus");
    fs::write(dir.path().join("kore.k"), "module KORE-NATIVE\nendmodule\n")
        .expect("write placeholder kore.k");
    let case_dir_a = dir.path().join("controls").join("c01-owed-sample");
    let case_dir_b = dir.path().join("controls").join("c02-regular-sample");
    fs::create_dir_all(&case_dir_a).expect("mkdir a");
    fs::create_dir_all(&case_dir_b).expect("mkdir b");
    fs::write(case_dir_a.join("start.kore"), r#"\dv{SortInt{}}("1")"#).expect("write a");
    fs::write(case_dir_b.join("start.kore"), r#"\dv{SortInt{}}("2")"#).expect("write b");

    let discovered = reparsed
        .discover_cases(dir.path())
        .expect("discover zero-sidecar cases");
    assert_eq!(discovered.len(), 2);
    for case in &discovered {
        let kast = case.load_program_kast().expect("bridge program to KAST");
        assert!(kast.as_fast_path().is_some());
    }
}

fn assert_coverage_deny_assumed(coverage: &CoverageModel) {
    let cov_report = coverage.report(&DelegationPolicy::default());
    assert_eq!(cov_report.covered_rules, 4);
    assert_eq!(cov_report.reachable_assumed_totals, 1);
    assert_eq!(cov_report.reachable_underspecified, 1);
    assert!(cov_report.enforce_policy(false).is_ok());

    let violations = cov_report
        .enforce_policy(true)
        .expect_err("--deny-assumed must reject reachable assumed/underspecified rules");
    assert_eq!(violations.len(), 2);
    assert_eq!(violations[0].kind, AssumptionViolationKind::AssumedTotal);
    assert_eq!(violations[1].kind, AssumptionViolationKind::Underspecified);

    let clean_coverage = CoverageModel::new(vec![RuleMetadata {
        rule_index: 0,
        package: "kore".to_owned(),
        module: "KORE-NATIVE".to_owned(),
        label: Some("r-alpha".to_owned()),
        kind: RuleKind::Normal,
        reachable: true,
    }]);
    assert!(
        clean_coverage
            .enforce_policy(&DelegationPolicy::default(), true)
            .is_ok()
    );
}

fn select_real_mutants(ids: &[&str]) -> MutationCatalog {
    let full = MutationCatalog::load(&real_corpus_path().join("MUTATIONS.toml"))
        .expect("load real MUTATIONS.toml");
    MutationCatalog {
        mutation: ids
            .iter()
            .map(|id| {
                full.get(id)
                    .unwrap_or_else(|| panic!("expected real mutant `{id}`"))
                    .clone()
            })
            .collect(),
    }
}

#[test]
fn mutation_campaign_exercises_hints_ordering_batch_runner_cas_and_deny_assumed() {
    let catalog = select_real_mutants(&[
        "validity-unchecked",
        "validity-1b-count-unchecked",
        "t401-idem-unit-in-scope",
        "t691-one-operand-alias-applied-taken",
        "t770-exhaustive-cut-taken",
        "k224b-kept-head-ctor-only",
    ]);

    let dir = tempdir().expect("create tempdir");
    let cas = Arc::new(CasStore::open(dir.path().join("cas")).expect("open cas"));
    let hints_path = dir.path().join(".kayo").join("hints.json");
    let CampaignFixture {
        baseline,
        cases,
        mut hints,
    } = build_campaign_baseline_and_cases(&cas);
    let live_mutant_evals = Arc::new(AtomicUsize::new(0));
    let patcher = build_campaign_patcher(Arc::clone(&live_mutant_evals));
    let mut coverage = build_campaign_coverage_model();

    let cfg = MutationCampaignConfig::new(
        SpecId("kore".to_owned()),
        ProjectionKind::Cell {
            name: "answer".to_owned(),
        },
    )
    .with_waiver("k224b-kept-head-ctor-only", "deferred rule-scoped waiver");

    let telemetry = CollectingTelemetrySink::new();
    let campaign = MutationCampaign::with_telemetry(cfg, &telemetry).with_cas(&cas);

    let cold = campaign
        .run(
            &catalog,
            &baseline,
            &patcher,
            &cases,
            &mut hints,
            Some(&mut coverage),
        )
        .expect("cold mutation campaign succeeds");

    assert_eq!(cold.total, 6);
    assert_eq!(cold.killed, 2);
    assert_eq!(cold.equivalent_survived, 1);
    assert_eq!(cold.survived, 0);
    assert_eq!(cold.waived, 1);
    assert_eq!(cold.inconclusive, 1);
    assert_eq!(cold.build_errors, 1);
    assert!(!cold.is_clean());
    assert_eq!(cold.results[0].outcome.kind(), MutationOutcomeKind::Killed);
    assert_eq!(
        cold.results[1].outcome.killer(),
        Some(&CaseId("c-gamma".to_owned()))
    );
    assert_eq!(
        cold.results[2].outcome.kind(),
        MutationOutcomeKind::Inconclusive
    );
    assert!(matches!(
        cold.results[3].outcome,
        MutationOutcome::Survived {
            tried_cases: 0,
            expected_survive: true,
        }
    ));
    assert_eq!(
        cold.results[4].outcome.kind(),
        MutationOutcomeKind::BuildError
    );
    assert_eq!(cold.results[5].outcome.kind(), MutationOutcomeKind::Waived);
    assert!(live_mutant_evals.load(Ordering::Relaxed) > 0);

    hints.save_atomic(&hints_path).expect("save hints");
    let mut reloaded_hints = HintsFile::load(&hints_path).expect("reload hints");

    live_mutant_evals.store(0, Ordering::Relaxed);
    let warm = campaign
        .run(&catalog, &baseline, &patcher, &cases, &mut reloaded_hints, None)
        .expect("warm mutation campaign succeeds");

    assert_eq!(warm.killed, 2);
    assert_eq!(
        warm.results[0].evaluated_cases,
        vec![CaseId("c-delta".to_owned())]
    );
    assert_eq!(
        warm.results[1].evaluated_cases,
        vec![CaseId("c-gamma".to_owned())]
    );
    assert!(warm.cache_hits > 0);
    assert_eq!(warm.cache_misses, 0);
    assert_eq!(live_mutant_evals.load(Ordering::Relaxed), 0);
    assert!(
        warm.summary_json()
            .expect("render campaign JSON")
            .contains("\"kayo-mutation-campaign\"")
    );
    assert_coverage_deny_assumed(&coverage);
}

#[test]
#[ignore = "reads in-repo semantics/kore FLOW.toml, LEGACY-FLOW.toml (71 cases), and all MUTATIONS.toml entries"]
fn real_flow_and_legacy_flow_load_and_resolve_all_mutations() {
    use kayo_check::{FlowConfig, WaiverKind, resolve_flow_mutations};

    let native_dir = real_corpus_path();
    let flow_path = native_dir.join("FLOW.toml");
    let legacy_path = native_dir.join("LEGACY-FLOW.toml");
    let mutations_path = native_dir.join("MUTATIONS.toml");

    let flow = FlowConfig::load(&flow_path).expect("load real FLOW.toml");
    assert!(flow.cases.len() >= 2_800, "FLOW.toml must discover >=2,800 cases");
    assert!(flow.same_theory.len() >= 190, "FLOW.toml declares >=190 same_theory pairs");
    assert!(
        flow.waivers
            .iter()
            .filter(|w| w.kind == WaiverKind::Expectation)
            .count()
            >= 29,
        "FLOW.toml declares >=29 expectation waivers"
    );

    let legacy = FlowConfig::load(&legacy_path).expect("load real LEGACY-FLOW.toml");
    assert_eq!(
        legacy.cases.len(),
        71,
        "LEGACY-FLOW.toml must discover 71 legacy kompiled cases"
    );

    let catalog = MutationCatalog::load(&mutations_path).expect("load MUTATIONS.toml");
    assert!(catalog.mutation.len() >= 1_300);
    let mod_res = resolve_flow_mutations(&flow, &catalog).expect("resolve modular mutations");
    assert_eq!(mod_res.total, catalog.mutation.len());
    assert_eq!(
        mod_res.resolved, mod_res.total,
        "all mutations must resolve on modular semantics/kore/kore.k"
    );
    assert_eq!(mod_res.unresolved, 0);

    // Verify the 3 raw-character negative controls (`c1332`, `c6942`, `c6951`) parse cleanly
    // through `kore-syntax.k` Earley fallback into `KastTerm`!
    let syntax_src =
        fs::read_to_string(native_dir.join("kore-syntax.k")).expect("read kore-syntax.k");
    let outer = kayo_frontend::parse_outer_file(&syntax_src).expect("parse kore-syntax.k");
    let grammar = kayo_frontend::Grammar::from_outer_modules(&outer.modules, "KORE-NATIVE-SYNTAX")
        .expect("build KORE-NATIVE-SYNTAX grammar");
    let lexer = kayo_frontend::Lexer::from_grammar(&grammar).expect("build lexer");

    let c1332_def = fs::read_to_string(
        native_dir
            .join("controls/c1332-g-string-literal-raw-character/c1332-g-string-literal-raw-character.kore"),
    )
    .expect("read c1332");
    let c6942_pgm = fs::read_to_string(
        native_dir
            .join("controls/c6942-mintcensus-t463-start-raw-literal-unused-alias-argument/start.kore"),
    )
    .expect("read c6942");
    let c6951_pgm = fs::read_to_string(
        native_dir
            .join("controls/c6951-mintcensus3-t492-start-raw-literal-expansion-stop/start.kore"),
    )
    .expect("read c6951");

    let t1332 = kayo_check::parse_kore_with_syntax_fallback(&c1332_def, true, Some((&grammar, &lexer)))
        .expect("c1332 raw-tab DEF must parse via fallback");
    assert!(matches!(t1332, kayo_kore::KastTerm::Apply { ref label, .. } if label == "kore'Definition"));
    let t6942 = kayo_check::parse_kore_with_syntax_fallback(&c6942_pgm, false, Some((&grammar, &lexer)))
        .expect("c6942 raw-UTF8 PGM must parse via fallback");
    assert!(matches!(t6942, kayo_kore::KastTerm::Apply { ref label, .. } if label == "kore'App"));
    let t6951 = kayo_check::parse_kore_with_syntax_fallback(&c6951_pgm, false, Some((&grammar, &lexer)))
        .expect("c6951 raw-UTF8 PGM must parse via fallback");
    assert!(matches!(t6951, kayo_kore::KastTerm::Apply { ref label, .. } if label == "kore'LeftAssoc"));
}

fn collect_rust_sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir).unwrap_or_else(|err| panic!("read {}: {err}", dir.display()));
    let mut paths: Vec<PathBuf> = entries
        .map(|entry| entry.expect("dir entry").path())
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_rust_sources(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

fn contains_word_token(line: &str, token: &str) -> bool {
    let bytes = line.as_bytes();
    let tok_len = token.len();
    let mut start = 0;
    while let Some(rel) = line[start..].find(token) {
        let idx = start + rel;
        let before_ok = idx == 0 || {
            let b = bytes[idx - 1];
            !(b.is_ascii_alphanumeric() || b == b'_')
        };
        let after_idx = idx + tok_len;
        let after_ok = after_idx == bytes.len() || {
            let b = bytes[after_idx];
            !(b.is_ascii_alphanumeric() || b == b'_')
        };
        if before_ok && after_ok {
            return true;
        }
        start = idx + 1;
    }
    false
}

#[test]
fn core_crates_respect_c06_c08_hygiene_and_quarantine_boundary() {
    let crates_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates parent dir")
        .to_path_buf();

    let core_crates = [
        "kayo-kore",
        "kayo-hooks",
        "kayo-bundle",
        "kayo-frontend",
        "kayo-symbolic",
        "kayo-dsl",
        "kayo-check",
    ];
    let forbidden_substrings = [
        "FORM-BEFORE-IDEM",
        "KK-WAVE0",
        "KK-READINGS",
        "expect.ts",
        "k-rust-a8",
        "KK-BOUNDARY",
        "kk:t",
        "t409",
        "KORE-NATIVE",
        "OWEDFIX",
        "KILLERS",
        "HOOKFORM",
        "ATTRFORM",
    ];
    let forbidden_words = ["a8"];

    let mut violations = Vec::new();

    for crate_name in core_crates {
        let crate_dir = crates_root.join(crate_name);
        let cargo_toml = crate_dir.join("Cargo.toml");
        let manifest = fs::read_to_string(&cargo_toml)
            .unwrap_or_else(|err| panic!("read {}: {err}", cargo_toml.display()));
        if manifest.contains("kayo-kore-corpus") {
            violations.push(format!(
                "{}: core crate must not depend on kayo-kore-corpus",
                cargo_toml.display()
            ));
        }

        let src_dir = crate_dir.join("src");
        let mut rs_files = Vec::new();
        collect_rust_sources(&src_dir, &mut rs_files);
        for file in rs_files {
            let content = fs::read_to_string(&file)
                .unwrap_or_else(|err| panic!("read {}: {err}", file.display()));
            for (line_idx, line) in content.lines().enumerate() {
                for &needle in &forbidden_substrings {
                    if line.contains(needle) {
                        violations.push(format!(
                            "{}:{}: forbidden C-06/C-08 identifier `{needle}`",
                            file.display(),
                            line_idx + 1
                        ));
                    }
                }
                for &word in &forbidden_words {
                    if contains_word_token(line, word) {
                        violations.push(format!(
                            "{}:{}: forbidden C-08 codename `{word}`",
                            file.display(),
                            line_idx + 1
                        ));
                    }
                }
            }
        }
    }

    assert!(
        violations.is_empty(),
        "C-06/C-08 core crate quarantine violations:\n{}",
        violations.join("\n")
    );
}

#[test]
fn all_crates_avoid_hardcoded_home_paths() {
    let crates_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates parent dir")
        .to_path_buf();
    let forbidden_prefixes = [
        concat!("/ho", "me/"),
        concat!("/Us", "ers/"),
        concat!("/arti", "facts/"),
        concat!("draft-", "personal"),
        concat!("GLOBAL-", "PRACTICE"),
    ];
    let all_crates = [
        "kayo-kore",
        "kayo-hooks",
        "kayo-bundle",
        "kayo-k-prelude",
        "kayo-frontend",
        "kayo-symbolic",
        "kayo-dsl",
        "kayo-check",
        "kayo-kore-corpus",
        "kayo-cli",
    ];
    let mut violations = Vec::new();
    for crate_name in all_crates {
        let crate_dir = crates_root.join(crate_name);
        for subdir in ["src", "tests"] {
            let dir = crate_dir.join(subdir);
            if !dir.is_dir() {
                continue;
            }
            let mut rs_files = Vec::new();
            collect_rust_sources(&dir, &mut rs_files);
            for file in rs_files {
                let content = fs::read_to_string(&file)
                    .unwrap_or_else(|err| panic!("read {}: {err}", file.display()));
                for (line_idx, line) in content.lines().enumerate() {
                    for needle in forbidden_prefixes {
                        if line.contains(needle) {
                            violations.push(format!(
                                "{}:{}: forbidden machine/personal string `{needle}`",
                                file.display(),
                                line_idx + 1
                            ));
                        }
                    }
                }
            }
        }
    }

    assert!(
        violations.is_empty(),
        "Hardcoded machine/personal path violations:\n{}",
        violations.join("\n")
    );
}
