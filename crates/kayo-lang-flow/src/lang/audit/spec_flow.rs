#![forbid(unsafe_code)]
//! Corpus-mode and spec-driven external-driver audit pipelines, flow properties, and obligations.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::finalize::finalize_audit_report;
use super::grammar_fuzz::{GrammarFuzzSummary, GrammarFuzzVerdict};
use super::law_antecedents::{LawAntecedentEval, evaluate_law_antecedent_obligations};
use super::proofs::{collect_core_proofs, proof_package, run_single_core_proof};
use super::properties::Assertions;
use super::review::{
    CaseReviewInfo, ReviewLedger, reconcile_case, reconcile_case_with_outcome,
    review_observed_outcome,
};
use super::{
    AuditOptions, AuditReport, CaseAuditEntry, CaseKind, CuratedMutationRow, CuratedMutationSummary,
    FlowAuditMetadata, FlowPropertyResult, FlowPropertySpec, LegCell, LegCellStatus, LegRunStatus, ManifestPlanInputs,
    ObligationRow, ObligationSpec, ProofAuditSummary, PropertyRelation, RuleCoverageRow,
    SpecCoverageReport, SubjectRow, format_projection_label,
};
use crate::lang::LangError;
use crate::lang::cache::{
    LeanLiveProbeKey, OutcomeBatchKey, SelfTestOutcomeKey, TransformProbeKey,
};
use crate::lang::check::check_and_elaborate;
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, KORE_LEAN_TIMEOUT_SECS, LegVerdict, NotRunReason, RefusalPhase, compare_core_all_tests,
    evaluate_batch_with_timeout, evaluate_core_leg, judge_leg, kore_lean_timeout,
    lang_error_to_outcome, load_kayo_cases, unavailable_reason,
};
use crate::lang::flow::artifacts::Outcomes;
use crate::lang::flow::{
    KayoFlowCaseReport, KayoFlowManifest, LoadedFlowSpec, collect_with_native,
    find_sibling_mutations_toml, grade_auto, grade_curated, load_mutations_toml, prepare_kayo_flow,
    judge_oracle, resolve_spec_root_dir, run_prepared,
    CandidateGuide, ProjectedOutcome,
    schemata::{Campaign, CuratedEntries},
};
use crate::lang::grammar_lr::cached_lalr1_table;
use crate::lang::hillclimb::{MutationKillReport, mutate_program};
use crate::lang::load_and_elaborate_with_overrides;
use crate::lang::project::KayoManifest;
use crate::lang::prove::z3_available;
use crate::lang::transform::{Evaluation, EvaluationCache, SourceTransform, check_source_transforms};
use kayo_verify::{
    Determination, Evidence, NotRunCause, ObligationLedger, Requirement, SealedLedger,
    ToolErrorKind,
};

/// Observed outcome of `fc`: the outcome of the leg that rendered `text`, or `text` itself when it
/// came from the oracle.
fn observed_outcome(
    fc: &KayoFlowCaseReport,
    text: &str,
    oracle_phase: Option<RefusalPhase>,
) -> ProjectedOutcome {
    let from_leg = || {
        CompareLeg::CANONICAL.into_iter().find_map(|leg| {
            let name = leg.as_str();
            fc.outcome(name).filter(|_| fc.legs[name] == text)
        })
    };
    if fc.oracle.is_none()
        && let Some(outcome) = from_leg()
    {
        return outcome.clone();
    }
    ProjectedOutcome::from_text(text).or_phase(oracle_phase)
}

fn record_refusal(
    outcome: &ProjectedOutcome,
    case: &str,
    static_codes: &mut BTreeMap<String, Vec<String>>,
    runtime_codes: &mut BTreeMap<String, Vec<String>>,
) {
    if let ProjectedOutcome::Refused { code, phase } = outcome {
        let codes = if *phase == Some(RefusalPhase::Static) {
            static_codes
        } else {
            runtime_codes
        };
        codes
            .entry(code.clone())
            .or_default()
            .push(case.to_owned());
    }
}

fn lean_live_digest(core: &crate::lang::core_ir::CoreProgram) -> blake3::Hash {
    crate::lang::flow::resolved_batch_digest(core, core.tests.first().as_slice())
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "runs all corpus audit passes in one clean pipeline"
)]
pub(super) fn run_kayo_corpus_audit(
    target: &Path,
    ledger_path: &Path,
    clock: &mut super::PhaseClock,
    ledger: &ReviewLedger,
    flow_meta: &FlowAuditMetadata,
    curated: Option<CuratedMutationSummary>,
    repo_root: Option<&Path>,
    git_head: Option<String>,
    opts: &AuditOptions,
    cache: Option<&dyn crate::lang::cache::ArtifactCache>,
) -> Result<AuditReport, LangError> {
    let prune_scope = super::prune::PruneScope::whole_corpus(opts)?;
    let proof_dir = super::proofs::package_dir(target, None);
    let mut assertions = Assertions::new(opts.paranoid, proof_dir.clone());
    let entry = if target.join("kayo.toml").is_file() {
        KayoManifest::load(target)?.entry_path()
    } else {
        target.to_path_buf()
    };
    let raw_cases = load_kayo_cases(&entry)?;
    let mut no_tests = !raw_cases.is_empty();
    let mut mutations = MutationKillReport::default();
    clock.record(|t| &mut t.flow_ms);
    let mut proofs = ProofAuditSummary {
        z3_available: z3_available(),
        ..ProofAuditSummary::default()
    };
    clock.record(|t| &mut t.proofs_ms);
    let mut plan = opts.resolve_plan(
        None,
        flow_meta,
        ManifestPlanInputs {
            supports_fuzz: false,
            ..ManifestPlanInputs::default()
        },
    );
    let selected = plan.subject_legs.value.clone();
    let mut legs = selected.clone();
    if !legs.contains(&CompareLeg::CoreEval) {
        legs.push(CompareLeg::CoreEval);
    }

    clock.record(|t| &mut t.flow_ms);
    proofs.lean_proof_package = proof_package(target, None);
    clock.record(|t| &mut t.proofs_ms);
    let disabled = plan.subject_not_run_reason();

    // Dynamic rule/step & grammar-production execution coverage + observed refusal codes
    let mut rule_rows = Vec::new();
    let mut grammar_prod_rows = Vec::new();
    let mut static_refusals = super::compiler_cases::check(target, &flow_meta.audit.compiler_cases)?;
    let mut runtime_refusals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut fired_rule_names: BTreeSet<String> = BTreeSet::new();

    // Every corpus file that `compiler_cases` does not pin is a hard obligation declared before
    // any case runs; a file that never produces a graded row seals as `ToolError(Unrecorded)`.
    let pinned_files =
        super::compiler_cases::pinned_files(target, &flow_meta.audit.compiler_cases);
    let is_pinned = |path: &Path| {
        pinned_files.contains(&super::compiler_cases::canonical_or_joined(path))
    };
    let mut case_ledger: ObligationLedger<Determination> = ObligationLedger::new();
    let mut ledger_misuse = Vec::new();
    for (id, abs_path, _) in &raw_cases {
        if !is_pinned(abs_path.as_path()) && !case_ledger.declare(id.clone()) {
            ledger_misuse.push(format!("Corpus case id `{id}` is declared more than once"));
        }
    }

    let mut case_entries = Vec::with_capacity(raw_cases.len());
    let mut single_core: Option<crate::lang::core_ir::CoreProgram> = None;
    let mut corpus_rich = crate::lang::coverage::RichCaseCoverage::default();
    let mut corpus_per_case_rich: BTreeMap<String, crate::lang::coverage::RichCaseCoverage> =
        BTreeMap::new();
    for (id, abs_path, src) in &raw_cases {
        let entries_start = case_entries.len();
        let mut load_failure: Option<ToolErrorKind> = None;
        let loaded = crate::lang::load_program_with_imports(abs_path);
        let killed_start = mutations.killed_tags.len();
        let survived_start = mutations.survived.len();
        let checked = loaded.and_then(|prog| {
            let core = check_and_elaborate(&prog)?;
            if plan.mutations.value && !core.tests.is_empty() {
                clock.record(|t| &mut t.flow_ms);
                mutate_program(id, &prog, &core, opts.mutation_cap, &mut mutations);
                clock.record(|t| &mut t.auto_mutations_ms);
            }
            Ok(core)
        });
        let mut native = BTreeMap::new();
        let (program, outcomes) = match checked {
            Ok(core) => {
                if raw_cases.len() == 1 {
                    single_core = Some(core.clone());
                }
                no_tests &= core.tests.is_empty();
                let tests: Vec<_> = core.tests.iter().collect();
                let joint = if legs.contains(&CompareLeg::Native) {
                    crate::lang::flow::joint_native_batch(
                        &core,
                        &tests,
                        &BTreeMap::new(),
                        &vec![crate::lang::core_eval::NormativeLimits::DEFAULT; tests.len()],
                        |idx| tests[idx].name.clone(),
                        &mut native,
                    )
                } else {
                    None
                };
                let remaining: Vec<_> = legs
                    .iter()
                    .copied()
                    .filter(|&leg| joint.is_none() || leg != CompareLeg::Native)
                    .collect();
                let mut outcomes = if core.tests.is_empty() {
                    Vec::new()
                } else if core.tests.len() > 1 {
                    compare_core_all_tests(&core, &remaining)
                } else {
                    vec![(
                        id.clone(),
                        remaining
                            .iter()
                            .map(|&leg| (leg, evaluate_core_leg(leg, &core)))
                            .collect(),
                    )]
                };
                if let Some(rows) = joint {
                    for ((_, result), out) in outcomes.iter_mut().zip(rows) {
                        result.insert(CompareLeg::Native, out);
                    }
                }
                clock.record(|t| &mut t.flow_ms);
                if plan.z3_proofs.value {
                    let lean_ok = !outcomes.is_empty()
                        && outcomes.iter().all(|(_, row)| {
                            row.get(&CompareLeg::Lean).is_some_and(|v| {
                                matches!(
                                    judge_leg(CompareLeg::Lean, &row[&CompareLeg::CoreEval], v),
                                    LegVerdict::Agree
                                )
                            })
                        });
                    collect_core_proofs(
                        id,
                        &core,
                        lean_ok,
                        flow_meta.audit.grammar_class,
                        &flow_meta.audit.grammar_class_overrides,
                        cache,
                        &mut proofs,
                    );
                } else {
                    if (!core.laws.is_empty()
                        || core.hooks.iter().any(|h| !h.laws.is_empty())
                        || core.grammars.iter().any(|g| g.scanner_machine().is_some()))
                        && !plan
                            .unmet_manifest_requirements
                            .iter()
                            .any(|m| m == super::plan::UNMET_PROOFS)
                    {
                        plan.unmet_manifest_requirements
                            .push(super::plan::UNMET_PROOFS.to_owned());
                    }
                    super::proofs::collect_grammar_proofs(
                        id,
                        &core,
                        flow_meta.audit.grammar_class,
                        &flow_meta.audit.grammar_class_overrides,
                        &mut proofs,
                    );
                }
                assertions.inspect(id, &core, &flow_meta.audit, &proofs, &[]);
                clock.record(|t| &mut t.proofs_ms);
                (Some(core), outcomes)
            }
            Err(e) => {
                if is_pinned(abs_path.as_path()) {
                    if let CanonicalOutcome::Refused { code, .. } = lang_error_to_outcome(e) {
                        static_refusals.entry(code).or_default().push(id.clone());
                    }
                    continue;
                }
                if matches!(e, LangError::Refusal { .. })
                    && entry.extension().is_none_or(|ext| ext != "toml")
                {
                    if let CanonicalOutcome::Refused { code, .. } = lang_error_to_outcome(e) {
                        static_refusals.entry(code).or_default().push(id.clone());
                    }
                    if case_ledger.is_declared(id) {
                        let _ = case_ledger
                            .record(id, Evidence::NotRun(NotRunCause::UnsupportedByLeg));
                    }
                    continue;
                }
                load_failure = load_error_kind(&e);
                let refusal = lang_error_to_outcome(e);
                no_tests = false;
                let row = legs
                    .iter()
                    .map(|&leg| {
                        let value = unavailable_reason(leg).map_or_else(
                            || refusal.clone(),
                            |reason| CanonicalOutcome::NotRun { reason },
                        );
                        (leg, value)
                    })
                    .collect();
                (None, vec![(id.clone(), row)])
            }
        };
        let prefix = format!("{id}::");
        let tags = |entries: &[String]| {
            entries
                .iter()
                .filter_map(|tag| tag.strip_prefix(&prefix).map(str::to_owned))
                .collect::<Vec<_>>()
        };
        let mut killed = tags(&mutations.killed_tags[killed_start..]);
        let mut survived = tags(&mutations.survived[survived_start..]);
        clock.record(|t| &mut t.flow_ms);
        let case_ids: Vec<_> = outcomes
            .iter()
            .map(|(name, _)| {
                if name == id {
                    id.clone()
                } else {
                    format!("{id}::{name}")
                }
            })
            .collect();
        let mut witnesses = program
            .as_ref()
            .map_or_else(Vec::new, |core| {
                let keys: Vec<_> = case_ids
                    .iter()
                    .map(|cid| format!("corpus-cov::{}::{cid}", abs_path.to_string_lossy()))
                    .collect();
                let cases: Vec<_> = core
                    .tests
                    .iter()
                    .zip(&keys)
                    .map(|(t, key)| {
                        let limits = crate::lang::core_eval::NormativeLimits::DEFAULT;
                        (t.name.as_str(), key.as_str(), t, limits)
                    })
                    .collect();
                crate::lang::flow::collect_case_witnesses(
                    core,
                    &cases,
                    &BTreeMap::new(),
                    cache,
                    None,
                    native,
                )
            })
            .into_iter();
        clock.record(|t| &mut t.coverage_ms);
        for (id, (_, row)) in case_ids.iter().zip(outcomes) {
            let reference = &row[&CompareLeg::CoreEval];
            let verdicts = selected
                .iter()
                .map(|&leg| {
                    (
                        leg.as_str().to_owned(),
                        judge_leg(leg, reference, &row[&leg]),
                    )
                })
                .collect();
            clock.record(|t| &mut t.flow_ms);
            // Measure dynamic rule/step, grammar-production, and depth-2 rich coverage (CAS-cached).
            let mut case_rule_hits = BTreeMap::new();
            let mut case_rich_cov: Option<crate::lang::coverage::RichCaseCoverage> = None;
            if let (Some(core), Some(Some((rich_cov, _)))) = (&program, witnesses.next()) {
                let scope = super::root_scope::RootScope::new(core);
                for m in &core.machines {
                    if !scope.owns_machine(&m.name) {
                        continue;
                    }
                    for r in &m.rules {
                        if m.name.contains("__") || r.name.contains("__") {
                            continue;
                        }
                        let fq = format!("{}::{}", m.name, r.name);
                        let count = rich_cov.rule_fired.get(&fq).copied().unwrap_or(0) as usize;
                        if count > 0 {
                            fired_rule_names.insert(fq.clone());
                        }
                        rule_rows.push(RuleCoverageRow {
                            scope: id.clone(),
                            rule: fq,
                            hits: count,
                        });
                    }
                }
                for g in core.grammars.iter().filter(|g| scope.owns_grammar(&g.name)) {
                    let tbl = cached_lalr1_table(g);
                    for (_, key) in tbl.user_production_keys(&g.name) {
                        let count =
                            rich_cov.grammar_label_hits.get(&key).copied().unwrap_or(0) as usize;
                        if count > 0 {
                            fired_rule_names.insert(key.clone());
                        }
                        grammar_prod_rows.push(RuleCoverageRow {
                            scope: id.clone(),
                            rule: key,
                            hits: count,
                        });
                    }
                }
                case_rule_hits = rich_cov
                    .rule_fired
                    .iter()
                    .map(|(k, &v)| (k.clone(), v as usize))
                    .collect();
                case_rich_cov = Some(rich_cov);
            }

            clock.record(|t| &mut t.coverage_ms);
            let rev_info = reconcile_case(id, abs_path, src, ledger, repo_root);
            let (group_key, group_label) = classify_case_group(id, abs_path, flow_meta);
            let desc = extract_first_comment(src);
            let (outcome_kind, outcome_summary) = describe_canonical_outcome(reference);
            let leg_map = leg_cells(&verdicts, &selected, &disabled, |name, verdict| {
                if name == "tooling" {
                    return None;
                }
                Some(match verdict {
                    LegVerdict::Disagree { actual, .. } => describe_canonical_outcome(actual).1,
                    _ => outcome_summary.clone(),
                })
            });
            let parity_ok = !leg_map.values().any(LegCell::failed);
            let case = CaseAuditEntry {
                id: id.clone(),
                path: rel_display(abs_path, repo_root),
                group_key,
                group_label,
                description: desc,
                outcome_kind,
                outcome_summary,
                legs: leg_map,
                parity_ok,
                mutants_killed: std::mem::take(&mut killed),
                mutants_survived: std::mem::take(&mut survived),
                rule_hits: case_rule_hits,
                review: rev_info,
                source: src.clone(),
            };
            if case.is_credit_eligible() {
                if let CanonicalOutcome::Refused { code, phase } = reference {
                    let codes = match phase {
                        RefusalPhase::Static => &mut static_refusals,
                        RefusalPhase::Runtime => &mut runtime_refusals,
                    };
                    codes.entry(code.clone()).or_default().push(id.clone());
                }
                if let Some(rc) = case_rich_cov {
                    for oid in rc.hit_obligation_ids() {
                        fired_rule_names.insert(oid);
                    }
                    corpus_rich.merge(&rc);
                    corpus_per_case_rich.insert(id.clone(), rc);
                }
            }
            case_entries.push(case);
        }
        if case_ledger.is_declared(id) {
            let evidence = case_evidence(load_failure, &case_entries[entries_start..]);
            if let Err(err) = case_ledger.record(id, evidence) {
                ledger_misuse.push(format!("Corpus case ledger: {err}"));
            }
        }
    }

    let projection_label = format_projection_label(flow_meta, "CanonicalOutput");
    let subjects = subject_rows(
        &case_entries,
        &selected,
        &disabled,
        &projection_label,
        None,
        &static_refusals,
    );
    clock.record(|t| &mut t.flow_ms);
    let obligations = evaluate_obligations(
        &flow_meta.obligation,
        &case_entries,
        &static_refusals,
        &runtime_refusals,
        &fired_rule_names,
    );
    let leg_names: Vec<String> = selected.iter().map(|l| l.as_str().to_owned()).collect();
    let obligation_leg_matrix = super::patterns::build_obligation_leg_matrix(
        &obligations,
        &corpus_per_case_rich,
        &case_entries,
        &leg_names,
    );
    let active_legs: Vec<String> = leg_names
        .iter()
        .filter(|leg| {
            case_entries.iter().any(|c| {
                c.group_key != "spec-self-tests"
                    && c.legs.get(leg.as_str()).is_some_and(|cell| {
                        matches!(
                            cell.status,
                            LegCellStatus::Agree | LegCellStatus::StaticRefusalAgree
                        )
                    })
            })
        })
        .cloned()
        .collect();
    let obligation_leg_blind_spots =
        super::patterns::find_obligation_leg_blind_spots(&obligation_leg_matrix, &active_legs);
    let corpus_minimization = super::patterns::compute_corpus_minimization(
        &case_entries,
        &corpus_per_case_rich,
        &obligations,
        &flow_meta.property,
        &static_refusals,
        &runtime_refusals,
        &BTreeMap::new(),
    );
    let prune = prune_scope.map(|scope| {
        let summary = corpus_minimization.clone();
        Box::new(scope.report(summary, &case_entries, &BTreeSet::new(), &plan))
    });
    let coverage = SpecCoverageReport {
        rules: rule_rows,
        grammar_productions: grammar_prod_rows,
        obligations,
        static_refusal_codes: static_refusals,
        runtime_refusal_codes: runtime_refusals,
        rich: if corpus_per_case_rich.is_empty() {
            None
        } else {
            Some(Box::new(corpus_rich))
        },
        waivers: Vec::new(),
        obligation_leg_matrix,
        obligation_leg_blind_spots,
        corpus_minimization: if corpus_minimization.total_covered_obligations > 0 {
            Some(corpus_minimization)
        } else {
            None
        },
        uncovered_semantic: Vec::new(),
        proved_dead_branches: Vec::new(),
    };

    let target_rel = rel_display(target, repo_root);
    let title = flow_meta
        .audit
        .title
        .clone()
        .unwrap_or_else(|| target_rel.clone());

    clock.record(|t| &mut t.coverage_ms);
    let properties = evaluate_flow_properties(&flow_meta.property, &case_entries, &projection_label);

    clock.record(|t| &mut t.flow_ms);
    let properties_checked = assertions.finish(
        &flow_meta.audit,
        &mut proofs,
        ledger,
        proof_dir.as_deref(),
        cache,
    );
    clock.record(|t| &mut t.proofs_ms);
    let mut report = finalize_audit_report(
        title,
        target_rel,
        rel_display(ledger_path, repo_root),
        projection_label,
        "kayo-corpus".to_owned(),
        git_head,
        flow_meta,
        &plan,
        subjects,
        no_tests,
        case_entries.len(),
        case_entries,
        coverage,
        mutations,
        curated,
        properties,
        Vec::new(),
        properties_checked,
        proofs,
    );
    report.prune = prune;
    apply_corpus_ledger(&mut report, &case_ledger.seal(), ledger_misuse);
    if let Some(core) = &single_core {
        let target_display = report.target.clone();
        let outcomes_holder = Outcomes::new(cache);
        super::connected::attach_refinement_adequacy(
            core,
            &target_display,
            flow_meta,
            plan.mutations.value,
            plan.z3_proofs.value && z3_available(),
            &BTreeSet::new(),
            &mut report,
        );
        super::connected::attach_crash_dst(core, &target_display, &mut report);
        super::connected::attach_campaign_freshness(
            core,
            "corpus",
            target,
            &target_display,
            flow_meta,
            cache,
            outcomes_holder.toolchain(),
            &mut report,
        );
        report.gaps.sort_by_key(|g| g.severity);
    }
    Ok(report)
}

/// Classifies a corpus load failure: a checker refusal is a graded outcome (`None`), every other
/// error is a tool error of the matching kind.
fn load_error_kind(err: &LangError) -> Option<ToolErrorKind> {
    match err {
        LangError::Refusal { .. } => None,
        LangError::Parse { .. } => Some(ToolErrorKind::Parse(err.to_string())),
        LangError::Io { .. } => Some(ToolErrorKind::Io(err.to_string())),
        LangError::Backend { .. } => Some(ToolErrorKind::Crash(err.to_string())),
    }
}

/// Evidence for one declared corpus case from its load failure and the rows it produced.
///
/// A load failure is a tool error even though its row is reported; a loaded file without tests
/// is outside every leg's domain; otherwise the case holds only when every row holds.
fn case_evidence(
    load_failure: Option<ToolErrorKind>,
    rows: &[CaseAuditEntry],
) -> Evidence<Determination> {
    if let Some(kind) = load_failure {
        return Evidence::ToolError(kind);
    }
    if rows.is_empty() {
        return Evidence::NotRun(NotRunCause::UnsupportedByLeg);
    }
    Evidence::Ran(Determination::meet_all(rows.iter().map(|row| {
        if row.parity_ok {
            Determination::Holds
        } else if row.determination_kind() == CaseKind::Incomplete {
            Determination::Inconclusive
        } else {
            Determination::DoesNotHold
        }
    })))
}

/// Turns every declared corpus case without a graded row, and every ledger misuse, into a
/// soundness and gate failure. A `Ran` case is already graded by the case tally.
fn apply_corpus_ledger(
    report: &mut AuditReport,
    sealed: &SealedLedger<Determination>,
    misuse: Vec<String>,
) {
    let failures = corpus_ledger_failures(sealed, misuse);
    if failures.is_empty() {
        return;
    }
    report.soundness_ok = false;
    report.gate_ok = false;
    report.soundness_failures.extend(failures.iter().cloned());
    report.gate_failures.extend(failures);
}

fn corpus_ledger_failures(sealed: &SealedLedger<Determination>, misuse: Vec<String>) -> Vec<String> {
    let mut failures = misuse;
    for (id, entry) in sealed.iter() {
        if entry.requirement != Requirement::Hard || entry.evidence.verdict().satisfies_gate() {
            continue;
        }
        match &entry.evidence {
            Evidence::ToolError(kind) => {
                failures.push(format!("Corpus case `{id}` has no graded result: {kind}"));
            }
            Evidence::NotRun(cause) => {
                failures.push(format!("Corpus case `{id}` was not run: {cause}"));
            }
            Evidence::Ran(_) => {}
        }
    }
    failures
}

struct PreparedDriver<'a> {
    cache: Outcomes<'a>,
    manifest: KayoFlowManifest,
    loaded: LoadedFlowSpec,
    base_core: crate::lang::core_ir::CoreProgram,
}

#[expect(
    clippy::too_many_arguments,
    clippy::large_stack_frames,
    reason = "audits spec-driven .kayo FLOW.toml flows (spec vs corpus vs oracle)"
)]
pub(super) fn run_external_driver_audit(
    target: &Path,
    ledger_path: &Path,
    clock: &mut super::PhaseClock,
    ledger: &ReviewLedger,
    curated: Option<CuratedMutationSummary>,
    repo_root: Option<&Path>,
    git_head: Option<String>,
    opts: &AuditOptions,
    objects: &super::ObjectOptions<'_>,
) -> Result<AuditReport, LangError> {
    let _lease = objects
        .cache
        .map(|c| c.acquire_lease("hillclimb"))
        .transpose()
        .map_err(|e| LangError::Backend {
            backend: "artifact-cache",
            detail: e.to_string(),
        })?;
    let (manifest, loaded) = prepare_kayo_flow(target, None)?;
    let base_core = check_and_elaborate(&loaded.base_program)?;
    let prepared = PreparedDriver {
        cache: Outcomes::new(objects.cache),
        manifest,
        loaded,
        base_core,
    };
    std::thread::scope(|scope| {
        audit_prepared_driver(
            scope,
            &prepared,
            target,
            ledger_path,
            clock,
            ledger,
            curated,
            repo_root,
            git_head,
            opts,
            objects,
        )
    })
}

fn audits_lean_concurrently(
    dir: &Path,
    lean_proofs: super::LeanProofsRequirement,
    prove: bool,
) -> bool {
    prove
        && lean_proofs == super::LeanProofsRequirement::Verified
        && dir.join("lake-manifest.json").is_file()
}

fn curated_kills(curated: Option<&CuratedMutationSummary>) -> Vec<(&str, &str)> {
    let mut out = Vec::new();
    for e in curated.into_iter().flat_map(|c| &c.entries) {
        if !e.holds || !matches!(e.status.as_str(), "killed" | "static_refused") {
            continue;
        }
        if !e.killer_cases.is_empty() {
            for k in &e.killer_cases {
                out.push((e.id.as_str(), k.as_str()));
            }
        } else if let Some(k) = e.killer_case.as_deref() {
            out.push((e.id.as_str(), k));
        }
    }
    out
}

fn auto_kills(mutations: &MutationKillReport) -> Vec<(&str, &str)> {
    let mut out = Vec::new();
    for (tag, killer) in mutations.killed_tags.iter().zip(&mutations.killed_by) {
        if let Some(all) = mutations.killed_by_all.get(tag)
            && !all.is_empty()
        {
            for k in all {
                out.push((tag.as_str(), k.as_str()));
            }
        } else if let Some(k) = killer.as_deref() {
            out.push((tag.as_str(), k));
        }
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "audits spec-driven .kayo FLOW.toml flows (spec vs corpus vs oracle)"
)]
fn audit_prepared_driver<'scope>(
    scope: &'scope std::thread::Scope<'scope, '_>,
    prepared: &'scope PreparedDriver<'_>,
    target: &'scope Path,
    ledger_path: &Path,
    clock: &mut super::PhaseClock,
    ledger: &'scope ReviewLedger,
    mut curated: Option<CuratedMutationSummary>,
    repo_root: Option<&'scope Path>,
    git_head: Option<String>,
    opts: &'scope AuditOptions,
    objects: &super::ObjectOptions<'scope>,
) -> Result<AuditReport, LangError> {
    let PreparedDriver {
        cache,
        manifest,
        loaded,
        base_core,
    } = prepared;
    let flow_meta: &FlowAuditMetadata = &manifest.meta;
    let prune_scope = super::prune::PruneScope::resolve(manifest, opts)?;
    let started = std::time::Instant::now();
    let spec_legs = manifest.spec_legs();
    let oracle_legs = Some(manifest.object_legs())
        .filter(|legs| manifest.spec.driver == "source" && !legs.is_empty());
    let root_scope_plan = super::root_scope::RootScope::new(base_core);
    let extra_needs_proofs = (manifest.spec.driver == "source"
        && (manifest.proves_objects()
            || manifest
                .cases
                .iter()
                .any(crate::lang::flow::KayoFlowCaseEntry::pins_proofs)))
        || !base_core.laws.is_empty()
        || base_core.hooks.iter().any(|h| !h.laws.is_empty())
        || base_core
            .grammars
            .iter()
            .any(|g| root_scope_plan.owns_grammar(&g.name) && g.scanner_machine().is_some());
    let plan = opts.resolve_plan(
        objects.legs.as_deref(),
        flow_meta,
        ManifestPlanInputs {
            spec_legs: Some(&spec_legs),
            oracle_legs: oracle_legs.as_deref(),
            needs_proofs: extra_needs_proofs,
            supports_fuzz: true,
        },
    );
    let eff = plan.subject_legs.value.clone();
    let disabled = plan.subject_not_run_reason();
    let run_mutations = plan.mutations.value;
    let lean_cache = objects.cache;
    let live = super::proofs::package_dir(target, manifest.spec.lean_proofs_dir.as_deref())
        .filter(|dir| {
            audits_lean_concurrently(dir, flow_meta.audit.lean_proofs, plan.z3_proofs.value)
        })
        .map(|dir| {
            scope.spawn(move || {
                let start = std::time::Instant::now();
                let result =
                    super::properties::live_audit(
                        &dir,
                        base_core,
                        opts.paranoid,
                        &flow_meta.audit.lean_kore_equiv_roots,
                        lean_cache,
                    );
                (result, start.elapsed())
            })
        });
    let self_test_legs = self_test_legs_for_plan(opts, &eff);
    let self_test_disabled = disabled.clone();
    let mut run_self = Some(move || {
        let _timer = crate::lang::Profile::start("flow.self");
        spec_self_tests(
            prepared,
            &self_test_legs,
            &self_test_disabled,
            ledger,
            repo_root,
        )
    });
    let self_tests = loaded
        .wasm_hooks
        .is_empty()
        .then(|| scope.spawn(run_self.take().expect("self-test closure")));
    let mut native = crate::lang::flow::NativeBatch::default();
    let timer = crate::lang::Profile::start("flow.spec");
    let flow_report = run_prepared(
        target,
        manifest,
        loaded,
        base_core,
        Some(&eff),
        false,
        cache,
        Some(&mut native),
        started,
    )?;
    drop(timer);
    loaded.seed_base_core(base_core);
    let toolchain = crate::lang::cache::detect_external_tools();
    let entries = objects.cache.filter(|_| run_mutations).map(|cache| {
        let baseline_by_id: BTreeMap<&str, &crate::lang::flow::KayoFlowCaseReport> = flow_report
            .cases
            .iter()
            .map(|c| (c.id.as_str(), c))
            .collect();
        CuratedEntries {
            cache,
            toolchain: &toolchain,
            baseline: &flow_report,
            baseline_world1: base_core.digest_table_cached().map_or_else(
                || base_core.digest_table().world1_digest,
                |t| t.world1_digest,
            ),
            corpus_digest: crate::lang::flow::baseline_corpus_digest(
                loaded,
                Some(base_core),
                Some(manifest),
                &baseline_by_id,
                CompareLeg::CoreEval,
            ),
            leg: CompareLeg::CoreEval,
            reuse: !opts.paranoid,
        }
    });
    let oracle_name = format!("oracle:{}", flow_report.oracle);
    let spec_label = loaded
        .entry_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(&flow_report.driver)
        .to_owned();

    let base_dir = target.parent().unwrap_or_else(|| Path::new("."));
    let mut case_entries: Vec<CaseAuditEntry> = Vec::with_capacity(flow_report.cases.len());
    let mut static_refusals =
        super::compiler_cases::check(target, &flow_meta.audit.compiler_cases)?;
    let mut runtime_refusals: BTreeMap<String, Vec<String>> = BTreeMap::new();

    let mut observed_outcomes: BTreeMap<String, ProjectedOutcome> = BTreeMap::new();
    let mut outside_coverage = BTreeSet::new();
    let mut unread_sources = BTreeSet::new();
    let mut sources = Vec::new();
    let check_sources = manifest.spec.driver == "source"
        && (flow_meta.audit.codec_policy != super::CodecPolicyRequirement::Any
            || !flow_meta.audit.codec_policy_overrides.is_empty());
    let vectors = loaded
        .vectors
        .iter()
        .flat_map(|(entry, vectors)| vectors.iter().map(move |v| (entry, v)));
    for (fc, (entry, vector)) in flow_report.cases.iter().zip(vectors) {
        let projection = manifest.projection_for(vector);
        let secondary = projection.is_some_and(|p| manifest.projection.first() != Some(p));
        let selected = manifest.legs_for_projection(projection, &eff)?;
        let mut members = BTreeMap::new();
        let (abs_path, src) = if manifest.spec.driver == "source" {
            let input = entry.review_input(base_dir)?;
            members = input.members;
            (input.root, input.text)
        } else {
            loaded.entry_review_source(manifest, entry)?
        };
        let observed_preview = review_observed_outcome(fc.oracle.as_deref(), &fc.legs);
        let rev_info = if entry.scope.review {
            reconcile_case_with_outcome(
                &fc.id,
                &abs_path,
                &src,
                observed_preview,
                ledger,
                repo_root,
            )
        } else {
            CaseReviewInfo::not_tracked()
        };
        let (group_key, group_label) = classify_case_group(&fc.id, &abs_path, flow_meta);
        let pin = if fc.xpass {
            Some(CaseKind::XPass)
        } else if fc.waived {
            Some(CaseKind::Waived)
        } else if fc.gap {
            Some(CaseKind::Gap)
        } else {
            None
        };
        let parity_ok = fc.holds || fc.waived || fc.gap || fc.skipped;
        let mut leg_map = leg_cells(&fc.leg_verdicts, &selected, &disabled, |name, _| {
            fc.legs.get(name).cloned()
        });
        let oracle = fc.oracle.as_deref().map_or(LegVerdict::NotApplicable, |oracle| {
            judge_oracle(vector, vector.pinned_expect.as_deref(), oracle)
        });
        leg_map.insert(
            oracle_name.clone(),
            LegCell::from_verdict(&oracle, fc.oracle.clone()),
        );
        if secondary && let Some(p) = projection {
            let extra = leg_map
                .into_iter()
                .filter(|(_, c)| {
                    !matches!(c.status, LegCellStatus::NotRun | LegCellStatus::NotApplicable)
                })
                .map(|(k, c)| (format!("{}:{k}", p.name), c));
            if fc.id != entry.id
                && let Some(case) = case_entries.last_mut()
            {
                case.legs.extend(extra);
                case.parity_ok &= parity_ok;
                merge_projection_pin(case, pin, fc);
                continue;
            }
            leg_map = leg_cells(&BTreeMap::new(), &[], &disabled, |_, _| None);
            leg_map.insert(
                oracle_name.clone(),
                LegCell::from_verdict(&LegVerdict::NotApplicable, None),
            );
            for cell in leg_map.values_mut() {
                *cell = LegCell::from_verdict(&LegVerdict::NotApplicable, None);
            }
            leg_map.extend(extra);
        }
        let observed =
            observed_preview.map(|text| observed_outcome(fc, text, vector.oracle_phase));
        if !entry.scope.coverage {
            outside_coverage.insert(fc.id.clone());
            if !entry.scope.review {
                unread_sources.insert(fc.id.clone());
            }
        }
        let outcome_kind = if let Some(label) = pin.and_then(CaseKind::pin_label) {
            label.to_owned()
        } else if !parity_ok {
            "error".to_owned()
        } else if matches!(observed, Some(ProjectedOutcome::Refused { .. })) {
            "refused".to_owned()
        } else {
            "finished".to_owned()
        };
        if check_sources
            && vector
                .pinned_expect
                .as_deref()
                .map(ProjectedOutcome::from_text)
                .or_else(|| observed.clone())
                .is_some_and(|outcome| !matches!(outcome, ProjectedOutcome::Refused { .. }))
        {
            if entry.modules() {
                for (path, text) in members {
                    let member = path.strip_prefix(base_dir).unwrap_or(&path);
                    sources.push((format!("{}::{}", fc.id, member.display()), text));
                }
            } else {
                sources.push((fc.id.clone(), src.clone()));
            }
        }
        observed_outcomes.extend(observed.map(|outcome| (fc.id.clone(), outcome)));
        case_entries.push(CaseAuditEntry {
            id: fc.id.clone(),
            path: rel_display(&abs_path, repo_root),
            group_key,
            group_label,
            description: extract_first_comment(&src),
            outcome_kind,
            outcome_summary: describe_flow_case(fc),
            legs: leg_map,
            parity_ok,
            mutants_killed: Vec::new(),
            mutants_survived: Vec::new(),
            rule_hits: BTreeMap::new(),
            review: rev_info,
            source: src,
        });
    }

    clock.record(|t| &mut t.flow_ms);
    // Evaluate host-tool formatting projections (`[[projection]] kind = "fmt"`) in `fmt_audit.rs`
    // (supports BOTH `kayo-lang` and any user-defined `grammar` DSL with combined grammar+policy CAS).
    let (fmt_fired_rules, fmt_completeness) = super::fmt_audit::evaluate_fmt_projections(
        target,
        manifest,
        flow_meta,
        base_core,
        &mut case_entries,
        &observed_outcomes,
        objects.cache,
    )?;

    clock.record(|t| &mut t.fmt_ms);
    let (catalog, mut_inputs, mut campaign) = std::thread::scope(|jobs| {
        let proposals = std::thread::Builder::new()
            .stack_size(128 * 1024 * 1024)
            .spawn_scoped(jobs, || {
                let timer = crate::lang::Profile::start("mutation.prepare");
                let catalog = run_mutations
                    .then(|| find_sibling_mutations_toml(target))
                    .flatten();
                let edits = catalog
                    .as_ref()
                    .map(|path| load_mutations_toml(path, &resolve_spec_root_dir(target, manifest)))
                    .transpose()?
                    .unwrap_or_default();
                let mut campaign = Campaign::prepare(
                    base_core,
                    loaded,
                    &edits,
                    manifest.worker_jobs().unwrap_or(1),
                    entries,
                );
                if run_mutations {
                    campaign.add_auto(loaded, opts.mutation_cap);
                }
                drop(timer);
                campaign.propose(base_core, loaded, &flow_report, &edits, &native);
                Ok::<_, LangError>((catalog, edits, campaign))
            })
            .expect("spawn native proposals");
        let timer = crate::lang::Profile::start("flow.objects");
        super::object::compare(
            manifest,
            &mut case_entries,
            objects,
            cache,
            &plan.object_legs.value,
            plan.z3_proofs.value,
        )?;
        drop(timer);
        clock.record(|t| &mut t.flow_ms);
        proposals.join().expect("native proposals")
    })?;
    clock.record(|t| &mut t.curated_mutations_ms);
    let mut corpus_static_refusals = static_refusals.clone();
    for case in &case_entries {
        let Some(outcome) = observed_outcomes.get(&case.id) else {
            continue;
        };
        if !case.is_credit_eligible() {
            continue;
        }
        record_refusal(
            outcome,
            &case.id,
            &mut corpus_static_refusals,
            &mut BTreeMap::new(),
        );
        if !outside_coverage.contains(&case.id) {
            record_refusal(
                outcome,
                &case.id,
                &mut static_refusals,
                &mut runtime_refusals,
            );
        }
    }
    let corpus_len = case_entries.len();
    // Dynamic rule, function, depth-2 & grammar-production coverage of `[spec]` accumulated
    // ONLY from `Holds` corpus vectors (Invariant I-4; preserves intentional `expect = "refused:*"`!).
    let mut rule_rows = Vec::new();
    let mut grammar_prod_rows = Vec::new();
    let fmt_fired_rules_only = fmt_fired_rules.clone();
    let mut fired_rules = fmt_fired_rules;
    let failing_base_ids: BTreeSet<&str> = case_entries
        .iter()
        .filter(|c| !c.is_credit_eligible())
        .map(|c| c.id.as_str())
        .collect();
    let vector_entry_ids: BTreeMap<&str, &str> = loaded
        .vectors
        .iter()
        .flat_map(|(entry, vs)| vs.iter().map(move |v| (v.id.as_str(), entry.id.as_str())))
        .collect();
    let holds_case_ids: BTreeSet<String> = flow_report
        .cases
        .iter()
        .filter(|fc| {
            let base = vector_entry_ids
                .get(fc.id.as_str())
                .copied()
                .unwrap_or(fc.id.as_str());
            fc.holds
                && !failing_base_ids.contains(base)
                && !failing_base_ids.contains(fc.id.as_str())
        })
        .map(|fc| fc.id.clone())
        .collect();
    let cov_toolchain = crate::lang::cache::ToolchainId::current();
    let spec_cov = collect_with_native(
        base_core,
        loaded,
        Some(&holds_case_ids),
        objects.cache,
        Some(&cov_toolchain),
        native.coverage,
    );
    for oid in spec_cov.rich.hit_obligation_ids() {
        fired_rules.insert(oid);
    }
    let root_scope = super::root_scope::RootScope::new(base_core);
    for m in &base_core.machines {
        for r in &m.rules {
            if m.name.contains("__") || r.name.contains("__") {
                continue;
            }
            let fq = format!("{}::{}", m.name, r.name);
            let h = spec_cov.rules.get(&fq).copied().unwrap_or(0);
            if h > 0 {
                fired_rules.insert(fq.clone());
            }
            if root_scope.owns_machine(&m.name) {
                rule_rows.push(RuleCoverageRow {
                    scope: spec_label.clone(),
                    rule: fq,
                    hits: h,
                });
            }
        }
    }
    for f in &base_core.fns {
        if f.origin == crate::lang::core_ir::FnOrigin::Synthesized {
            continue;
        }
        let fq = format!("fn::{}", f.name);
        let h = spec_cov.fns.get(&f.name).copied().unwrap_or(0);
        if h > 0 {
            fired_rules.insert(fq.clone());
            fired_rules.insert(f.name.clone());
        }
        if root_scope.owns_fn(&f.name) {
            rule_rows.push(RuleCoverageRow {
                scope: spec_label.clone(),
                rule: fq,
                hits: h,
            });
        }
    }
    for g in &base_core.grammars {
        let tbl = cached_lalr1_table(g);
        for (_, key) in tbl.user_production_keys(&g.name) {
            let h = spec_cov.grammar_prods.get(&key).copied().unwrap_or(0);
            if h > 0 {
                fired_rules.insert(key.clone());
            }
            if root_scope.owns_grammar(&g.name) {
                grammar_prod_rows.push(RuleCoverageRow {
                    scope: spec_label.clone(),
                    rule: key,
                    hits: h,
                });
            }
        }
    }

    clock.record(|t| &mut t.coverage_ms);
    let need_hunt = run_mutations
        && !campaign.hunted
        && entries.is_none_or(|e| {
            // Without stored witnesses, only a new hunt can propose complete kill matrices.
            !e.reuse
                || campaign.needs_matrix_hunt(e.cache, e.toolchain, e.baseline_world1, e.corpus_digest)
        });
    let guide = CandidateGuide::new(loaded, Some(&spec_cov.case_dep_sets));
    if need_hunt {
        campaign.hunt(base_core, loaded, &flow_report, &mut_inputs, &guide);
    }
    let timer = crate::lang::Profile::start("mutation.curated");
    if let Some(mut_path) = catalog {
        let cur = curated.as_mut().ok_or_else(|| LangError::Backend {
            backend: "mutations",
            detail: format!("{} has no mutations", mut_path.display()),
        })?;
        let base_table = base_core.digest_table();
        let mrep = grade_curated(
            manifest,
            loaded,
            &flow_report,
            &mut_inputs,
            CompareLeg::CoreEval,
            false,
            Some(&base_table),
            &guide,
            objects.cache,
            Some(&toolchain),
            &campaign,
        );
        {
            cur.total = mrep.total;
            cur.killed = mrep.killed;
            cur.survived = mrep
                .entries
                .iter()
                .filter(|e| e.status == "survived" && !e.holds)
                .map(|e| e.id.clone())
                .collect();
            cur.entries = mrep
                .entries
                .iter()
                .map(|e| CuratedMutationRow {
                    id: e.id.clone(),
                    description: e.misunderstanding.clone(),
                    status: e.status.clone(),
                    holds: e.holds,
                    killer_case: e.killer_case.clone(),
                    killer_cases: e.killer_cases.clone(),
                    kill_matrix_complete: e.kill_matrix_complete,
                    soundness_fault: (e.status == super::SOUNDNESS_FAULT)
                        .then(|| e.detail.clone().unwrap_or_default()),
                })
                .collect();
            cur.executed = true;
        }
    }

    drop(timer);
    clock.record(|t| &mut t.curated_mutations_ms);
    // Automatic surface-AST + Core-IR mutations of `[spec]` checked against the corpus
    // with `CaseDepSet`-guided `unreached` pruning & "Coverage Lies" detection.
    let timer = crate::lang::Profile::start("mutation.auto");
    let witnesses = objects
        .cache
        .zip(base_core.digest_table_cached())
        .map(|(cache, base)| crate::lang::flow::AutoWitnesses {
            cache,
            toolchain: &cov_toolchain,
            base,
            manifest: Some(manifest),
            reuse: !opts.paranoid,
        });
    let mutations = grade_auto(
        loaded,
        &flow_report,
        Some(&spec_cov),
        &campaign,
        witnesses.as_ref(),
    );
    // Commit the schemata hunt receipt ONLY AFTER both `grade_curated` and `grade_auto` have
    // finished persisting their `MutantKillWitness` entries to CAS.
    if let Some(e) = entries {
        campaign.record_hunt_receipt(e.cache, e.toolchain, e.baseline_world1, e.corpus_digest);
    }
    drop(campaign);
    drop(timer);
    clock.record(|t| &mut t.auto_mutations_ms);
    // Live Lean 4 verification of `[spec]`'s emitted theorems when `Lean` leg is requested
    let timer = crate::lang::Profile::start("proof.live");
    let lean_live_ok = if plan.lean_live.value
        && (!base_core.mappings.is_empty() || !base_core.machines.is_empty())
    {
        let outcomes_cache = crate::lang::flow::artifacts::Outcomes::new(objects.cache);
        let out = outcomes_cache
            .batch(
                OutcomeBatchKey::LeanLive(LeanLiveProbeKey {
                    base_digest: &base_core.semantic_digest,
                    resolved_digest: lean_live_digest(base_core),
                    hooks_digest: &crate::lang::cache::compute_hooks_digest(&loaded.wasm_hooks),
                }),
                1,
                || {
                    vec![crate::lang::compare::evaluate_core_leg_with_hooks(
                        CompareLeg::Lean,
                        base_core,
                        &loaded.wasm_hooks,
                    )]
                },
            )
            .ok()
            .and_then(|mut xs| xs.pop())
            .unwrap_or(CanonicalOutcome::Error {
                message: "lean-live cache error".to_owned(),
            });
        matches!(out, CanonicalOutcome::Finished { .. })
    } else {
        false
    };

    drop(timer);
    let mut proofs = if plan.z3_proofs.value {
        run_single_core_proof(
            &spec_label,
            base_core,
            lean_live_ok,
            flow_meta.audit.grammar_class,
            &flow_meta.audit.grammar_class_overrides,
            objects.cache,
        )
    } else {
        let mut summary = ProofAuditSummary {
            z3_available: z3_available(),
            ..ProofAuditSummary::default()
        };
        // Populate emitted Lean theorem names (zero Lean/Z3 execution; `zero_sorry = false`)
        // alongside grammar proofs so `--no-prove` does not falsely reject valid Lean-theorem
        // `[[waiver]]` entries as unknown typos.
        super::proofs::collect_lean_and_grammar_proofs(
            &spec_label,
            base_core,
            false,
            flow_meta.audit.grammar_class,
            &flow_meta.audit.grammar_class_overrides,
            &mut summary,
        );
        summary
    };

    clock.record(|t| &mut t.proofs_ms);
    let default_proj = match flow_report.driver.as_str() {
        "source" => "SourceOutcome",
        _ => "CanonicalOutput",
    };
    let projection_label = format_projection_label(flow_meta, default_proj);
    clock.record(|t| &mut t.flow_ms);
    proofs.lean_proof_package = proof_package(target, manifest.spec.lean_proofs_dir.as_deref());
    clock.record(|t| &mut t.proofs_ms);
    let mut subjects = subject_rows(
        &case_entries,
        &eff,
        &disabled,
        &projection_label,
        Some(&oracle_name),
        &corpus_static_refusals,
    );
    let extras: BTreeSet<_> = case_entries
        .iter()
        .flat_map(|c| c.legs.keys())
        .filter(|name| name.contains(':') && !name.starts_with("oracle:"))
        .collect();
    for name in extras {
        let (projection, leg) = name.split_once(':').expect("qualified subject");
        let mut row = SubjectRow {
            name: name.clone(),
            kind: projection.into(),
            projection: projection.into(),
            leg: Some(leg.into()),
            run_status: LegRunStatus::Ran,
            ..SubjectRow::default()
        };
        for case in &case_entries {
            let Some(cell) = case.legs.get(name) else {
                row.outside_domain += 1;
                continue;
            };
            if cell.status == LegCellStatus::NotApplicable {
                row.outside_domain += 1;
            } else if cell.status == LegCellStatus::StaticRefusalAgree {
                row.static_refusal_domain += 1;
                row.static_refusal_holds += 1;
            } else {
                row.runtime_domain += 1;
                match cell.status {
                    LegCellStatus::Agree => row.runtime_holds += 1,
                    LegCellStatus::Gap => row.gaps += 1,
                    LegCellStatus::Incomplete | LegCellStatus::NotRun => row.inconclusive += 1,
                    _ => row.does_not_hold += 1,
                }
            }
        }
        subjects.push(row);
    }
    case_entries.extend(self_tests.map_or_else(
        || (run_self.take().expect("self-test closure"))(),
        |job| job.join().expect("self-test worker"),
    )?);
    let spec_root = crate::lang::flow::resolve_spec_root_dir(target, manifest);

    clock.record(|t| &mut t.flow_ms);
    let corpus_cases = coverage_cases(&case_entries[..corpus_len], &outside_coverage);
    let corpus_cases = &*corpus_cases;
    let fmt_pattern_hits =
        collect_fmt_pattern_hits(target, flow_meta, base_core, corpus_cases, &spec_root)?;

    clock.record(|t| &mut t.fmt_ms);
    // Statically validate harness-bound World-2 `[[obligation]] query` declarations against driver.
    for spec in &flow_meta.obligation {
        if let Some(qname) = spec.query.as_deref()
            && let Err(msg) = super::patterns::validate_obligation_query_for_driver(
                base_core,
                qname,
                &flow_report.driver,
            )
        {
            return Err(LangError::Io {
                context: format!(
                    "invalid [[obligation]] `{}` in {}",
                    spec.id,
                    target.display()
                ),
                detail: msg,
            });
        }
    }

    let mut obligations = evaluate_obligations_extended(
        &flow_meta.obligation,
        corpus_cases,
        &static_refusals,
        &runtime_refusals,
        &fired_rules,
        &spec_cov.per_case_rich,
        &fmt_pattern_hits,
        base_core,
        &loaded.wasm_hooks,
    );
    // Also emit standalone `[[fmt_pattern]]` rows not already bound by an explicit `[[obligation]]`.
    for pat in &flow_meta.fmt_pattern {
        if flow_meta
            .obligation
            .iter()
            .any(|o| o.fmt_pattern.as_deref() == Some(pat.id.as_str()))
        {
            continue;
        }
        let hits = fmt_pattern_hits.get(&pat.id).cloned().unwrap_or_default();
        let min_req = pat.min_hits.unwrap_or(1).max(1);
        let reached = hits.len() >= min_req;
        obligations.push(ObligationRow {
            id: pat.id.clone(),
            category: "Formatter Patterns".to_owned(),
            description: pat.description.clone(),
            reached,
            matched: hits
                .iter()
                .map(|cid| format!("fmt_pattern:{}@{cid}", pat.id))
                .collect(),
            missing: if reached {
                Vec::new()
            } else {
                vec![format!(
                    "fmt_pattern:{} ({}/{min_req} hits)",
                    pat.id,
                    hits.len()
                )]
            },
            soundness_faults: Vec::new(),
            witness_cases: hits,
            pin_all_witnesses: min_req > 1,
            found_by: None,
            rationale: None,
        });
    }

    // Finalize Lean/Z3 proof assertions BEFORE waiver reconciliation so verified Lean theorems
    // (`zero_sorry = true`, `status = "proved"`) are visible to `compute_waiver_standing`.
    let dir = super::proofs::package_dir(target, manifest.spec.lean_proofs_dir.as_deref());
    let mut assertions = Assertions::new(opts.paranoid, dir.clone());
    let timer = crate::lang::Profile::start("proof.assert");
    if let Some(job) = live {
        let (result, elapsed) = job.join().expect("Lean audit worker");
        clock.record_proof_worker(elapsed);
        assertions.live = Some(result);
    }
    assertions.inspect(&spec_label, base_core, &flow_meta.audit, &proofs, &sources);
    let properties_checked = assertions.finish(
        &flow_meta.audit,
        &mut proofs,
        ledger,
        dir.as_deref(),
        objects.cache,
    );
    drop(timer);
    clock.record(|t| &mut t.proofs_ms);

    // Reconcile unified `[[waiver]]` entries against BOTH the active World-1 `[coverage]` universe
    // AND active formatter completeness / 2D obligations (so `fmt_2d::*`, `fmt-lr:*`,
    // `fmt-hazard:*`, `fmt-trivia:*`, `fmt-construct:*`, `fmt-slot:*`, `fmt-pair:*` share the
    // exact same auto-lapse, 4-bucket accounting, and typo detection).
    let cov_schema = crate::lang::coverage::CoverageSchema::from_program(base_core);
    let mut active_universe = cov_schema.obligations_for_config(&flow_meta.coverage);
    root_scope.retain_root_obligations(&cov_schema, &mut active_universe);
    let mut rich_hits = spec_cov.rich.hit_obligation_ids();
    let z3_checked =
        plan.z3_proofs.value && proofs.z3_available && proofs.checked_specs.contains(&spec_label);
    let law_eval = if flow_meta.coverage.non_vacuous == crate::lang::coverage::FnBranchMode::Off {
        LawAntecedentEval::default()
    } else {
        evaluate_law_antecedent_obligations(base_core, &spec_cov.rich, &proofs.laws, z3_checked)
    };
    active_universe.extend(
        law_eval
            .active_obligations()
            .filter(|id| root_scope.owns_law_obligation(id))
            .cloned(),
    );
    rich_hits.extend(
        law_eval
            .active_hits()
            .filter(|id| root_scope.owns_law_obligation(id))
            .cloned(),
    );
    let mut waiver_universe = active_universe.clone();
    let mut waiver_hits = rich_hits.clone();
    // `active_universe` (and therefore `waiver_universe`) already includes all structurally
    // eligible `law_antecedent::<L>` IDs whenever `non_vacuous != Off` so valid waivers are never
    // rejected as typos and unverified laws remain visible in `total` / `waived` / `uncovered`
    // (never silently dropped into a false 100% Pass). Only Z3-verified `active_hits()` enter
    // `rich_hits` / `waiver_hits`, preventing an unwaivable Catch-22 auto-lapse when Z3 returns
    // `unknown` or did not run while the antecedent's function is called dynamically.
    if let Some(fc) = &fmt_completeness {
        let (fmt_u, fmt_h) =
            super::fmt_audit::fmt_obligation_universe_and_hits(fc, &fmt_fired_rules_only);
        waiver_universe.extend(fmt_u);
        waiver_hits.extend(fmt_h);
    }
    let (mut waived_obligation_ids, mut waiver_rows, waiver_gate_failures) =
        super::patterns::reconcile_waivers_with_fmt_mode(
            base_core,
            &flow_meta.waiver,
            &waiver_universe,
            &waiver_hits,
            &proofs.laws,
            &proofs.lean_theorems,
            corpus_cases,
            &loaded.wasm_hooks,
            fmt_completeness.as_ref().map(|fc| fc.mode.as_str()),
        );
    let unverified_law_antecedents: Vec<String> = law_eval
        .unverified_for_strict(&waived_obligation_ids)
        .into_iter()
        .filter(|id| root_scope.owns_law_obligation(id))
        .collect();

    clock.record(|t| &mut t.coverage_ms);
    let timer = crate::lang::Profile::start("proof.windows");
    // Trustless Z3 `Unsat` pruning for uncovered depth-2 rule windows (cached by machine digest +
    // rule pair + z3 version; places proved-unreachable windows into `waived`, NEVER shrinks `total`).
    if flow_meta
        .coverage
        .rule_windows
        .effective_depth(flow_meta.coverage.depth)
        >= 2
        && plan.z3_proofs.value
        && z3_available()
    {
        prune_unreachable_rule_windows(
            base_core,
            objects.cache,
            &active_universe,
            &rich_hits,
            &mut waived_obligation_ids,
            &mut waiver_rows,
        );
    }

    drop(timer);
    clock.record(|t| &mut t.proofs_ms);
    let leg_names: Vec<String> = eff.iter().map(|l| l.as_str().to_owned()).collect();
    let obligation_leg_matrix = super::patterns::build_obligation_leg_matrix(
        &obligations,
        &spec_cov.per_case_rich,
        &case_entries,
        &leg_names,
    );
    let active_legs: Vec<String> = leg_names
        .iter()
        .filter(|leg| {
            case_entries.iter().any(|c| {
                c.group_key != "spec-self-tests"
                    && c.legs.get(leg.as_str()).is_some_and(|cell| {
                        matches!(
                            cell.status,
                            LegCellStatus::Agree | LegCellStatus::StaticRefusalAgree
                        )
                    })
            })
        })
        .cloned()
        .collect();
    let declared_obl_ids: BTreeSet<&str> = obligations.iter().map(|o| o.id.as_str()).collect();
    let active_matrix_rows: Vec<super::patterns::ObligationLegRow> = obligation_leg_matrix
        .iter()
        .filter(|r| {
            declared_obl_ids.contains(r.obligation_id.as_str())
                || active_universe.contains(&r.obligation_id)
        })
        .cloned()
        .collect();
    let obligation_leg_blind_spots =
        super::patterns::find_obligation_leg_blind_spots(&active_matrix_rows, &active_legs);

    super::patterns::backfill_mutants_killed(
        &mut case_entries,
        curated_kills(curated.as_ref())
            .into_iter()
            .chain(auto_kills(&mutations)),
    );
    let object_proofs = super::object::pinned_proofs(manifest);
    let minimize = |outside: &BTreeSet<String>| {
        super::patterns::compute_corpus_minimization(
            &coverage_cases(&case_entries, outside),
            &spec_cov.per_case_rich,
            &obligations,
            &flow_meta.property,
            &static_refusals,
            &runtime_refusals,
            &object_proofs,
        )
    };
    let corpus_minimization = minimize(&outside_coverage);
    let prune = prune_scope.map(|scope| {
        let excluded = scope.excluded(&case_entries, &outside_coverage);
        let summary = if excluded == outside_coverage {
            corpus_minimization.clone()
        } else {
            minimize(&excluded)
        };
        Box::new(scope.report(summary, &case_entries, &outside_coverage, &plan))
    });
    let coverage = SpecCoverageReport {
        rules: rule_rows,
        grammar_productions: grammar_prod_rows,
        obligations,
        static_refusal_codes: static_refusals,
        runtime_refusal_codes: runtime_refusals,
        rich: Some(Box::new(spec_cov.rich.clone())),
        waivers: waiver_rows,
        obligation_leg_matrix,
        obligation_leg_blind_spots,
        corpus_minimization: if corpus_minimization.total_covered_obligations > 0 {
            Some(corpus_minimization)
        } else {
            None
        },
        uncovered_semantic: Vec::new(),
        proved_dead_branches: Vec::new(),
    };

    clock.record(|t| &mut t.coverage_ms);
    let target_rel = rel_display(target, repo_root);
    let title = flow_meta
        .audit
        .title
        .clone()
        .unwrap_or_else(|| target_rel.clone());

    let properties =
        evaluate_flow_properties(&flow_meta.property, &case_entries, &projection_label);

    clock.record(|t| &mut t.flow_ms);
    let mut report = finalize_audit_report(
        title,
        target_rel,
        rel_display(ledger_path, repo_root),
        projection_label,
        "spec-flow".to_owned(),
        git_head,
        flow_meta,
        &plan,
        subjects,
        false,
        corpus_len,
        case_entries,
        coverage,
        mutations,
        curated,
        properties,
        flow_report.checks,
        properties_checked,
        proofs,
    );
    report.prune = prune;
    report.cache_hits = cache.hits.load(std::sync::atomic::Ordering::Relaxed);
    report.cache_misses = cache.misses.load(std::sync::atomic::Ordering::Relaxed);

    let axes = AxisContext {
        target,
        repo_root,
        flow_meta,
        manifest,
        loaded,
        base_core,
        cov_schema: &cov_schema,
        plan: &plan,
        outcomes: cache,
        spec_root: &spec_root,
        case_dep_sets: spec_cov.case_dep_sets.len(),
        active_universe: &active_universe,
        rich_hits: &rich_hits,
        waived: &waived_obligation_ids,
    };
    clock.record(|t| &mut t.flow_ms);
    SemanticCoverageAxis {
        proved_law_antecedents: law_eval
            .proved
            .into_iter()
            .filter(|id| root_scope.owns_law_obligation(id))
            .collect(),
        unverified_law_antecedents,
    }
    .attach(&axes, &mut report)?;
    GrammarObligationBnfEnricher.attach(&axes, &mut report)?;
    LegBlindSpotAxis.attach(&axes, &mut report)?;
    WaiverGateAxis {
        failures: waiver_gate_failures,
    }
    .attach(&axes, &mut report)?;
    clock.record(|t| &mut t.coverage_ms);
    GrammarToolingAxis.attach(&axes, &mut report)?;
    GrammarGenParityAxis.attach(&axes, &mut report)?;
    clock.record(|t| &mut t.fuzz_ms);
    TransformAxis.attach(&axes, &mut report)?;
    clock.record(|t| &mut t.flow_ms);
    FmtCompletenessAxis {
        completeness: fmt_completeness,
    }
    .attach(&axes, &mut report)?;
    clock.record(|t| &mut t.fmt_ms);
    let target_display = report.target.clone();
    super::connected::attach_refinement_adequacy(
        base_core,
        &target_display,
        flow_meta,
        plan.mutations.value,
        plan.z3_proofs.value && z3_available(),
        &waived_obligation_ids,
        &mut report,
    );
    super::connected::attach_crash_dst(base_core, &target_display, &mut report);
    super::connected::attach_campaign_freshness(
        base_core,
        &manifest.spec.driver,
        target,
        &target_display,
        flow_meta,
        cache.cache,
        cache.toolchain(),
        &mut report,
    );
    clock.record(|t| &mut t.flow_ms);
    let curated_survived: Vec<String> = report
        .curated_mutations
        .as_ref()
        .filter(|c| c.executed)
        .map(|c| c.survived.clone())
        .unwrap_or_default();
    let survivor_ranking = super::mutant_dominators::rank_surviving_mutants(
        &curated_survived,
        if plan.mutations.value {
            &report.mutations.survived
        } else {
            &[]
        },
        &report.mutations.coverage_lies,
        &report.mutations.unreached,
    );
    super::mutant_dominators::sort_gaps_with_dominators(&mut report.gaps, &survivor_ranking);
    for case in &mut report.cases {
        let passes = matches!(
            case.determination_kind(),
            CaseKind::Holds | CaseKind::Skipped
        );
        if passes && unread_sources.contains(&case.id) {
            case.source = String::new();
        }
    }
    Ok(report)
}

/// The cases that may witness an obligation: those not `outside` `[coverage].domain`.
fn coverage_cases<'a>(
    cases: &'a [CaseAuditEntry],
    outside: &BTreeSet<String>,
) -> Cow<'a, [CaseAuditEntry]> {
    if outside.is_empty() {
        return Cow::Borrowed(cases);
    }
    Cow::Owned(
        cases
            .iter()
            .filter(|case| !outside.contains(&case.id))
            .cloned()
            .collect(),
    )
}

/// Statically validates and evaluates host-side `[[fmt_pattern]]` obligations over parsed
/// `SyntaxArena`s, parsing each corpus (and optional `[spec]`) file once per grammar.
fn collect_fmt_pattern_hits(
    target: &Path,
    flow_meta: &FlowAuditMetadata,
    base_core: &crate::lang::core_ir::CoreProgram,
    case_entries: &[CaseAuditEntry],
    spec_root: &Path,
) -> Result<BTreeMap<String, Vec<String>>, LangError> {
    for pat in &flow_meta.fmt_pattern {
        if let Err(msg) = super::patterns::validate_fmt_pattern_for_program(base_core, pat) {
            return Err(LangError::Io {
                context: format!(
                    "invalid [[fmt_pattern]] `{}` in {}",
                    pat.id,
                    target.display()
                ),
                detail: msg,
            });
        }
    }
    let mut fmt_pattern_hits: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if flow_meta.fmt_pattern.is_empty() {
        return Ok(fmt_pattern_hits);
    }
    let any_include_spec = flow_meta.fmt_pattern.iter().any(|p| p.include_spec);
    let spec_sources = if any_include_spec {
        spec_kayo_sources(spec_root)?
    } else {
        Vec::new()
    };
    // Keyed by grammar (`None` is kayo-lang); each entry is `(case_id, is_spec, parsed_cst)`.
    let mut parsed_cache: BTreeMap<
        Option<String>,
        Vec<(String, bool, crate::lang::cst::GrammarCstResult)>,
    > = BTreeMap::new();

    for pat in &flow_meta.fmt_pattern {
        let gkey = pat.grammar.clone();
        let target_grammar = pat
            .grammar
            .as_deref()
            .and_then(|gn| base_core.grammars.iter().find(|g| g.name == gn));
        let entries = parsed_cache.entry(gkey).or_insert_with(|| {
            let mut parsed = Vec::new();
            for c in case_entries {
                if !c.is_credit_eligible() || c.source.trim().is_empty() {
                    continue;
                }
                let cst = if let Some(g) = target_grammar {
                    crate::lang::cst::parse_grammar_cst_resilient(g, &c.source)
                } else {
                    crate::lang::fmt::parse_kayo_cst(&c.source)
                };
                if cst.is_ok() {
                    parsed.push((c.id.clone(), false, cst));
                }
            }
            if any_include_spec {
                for (label, src) in &spec_sources {
                    let cst = if let Some(g) = target_grammar {
                        crate::lang::cst::parse_grammar_cst_resilient(g, src)
                    } else {
                        crate::lang::fmt::parse_kayo_cst(src)
                    };
                    if cst.is_ok() {
                        parsed.push((label.clone(), true, cst));
                    }
                }
            }
            parsed
        });

        let policy_arc;
        let policy: &crate::lang::fmt::generic::CompiledFormatPolicy =
            if let Some(g) = target_grammar {
                policy_arc = crate::lang::fmt::generic::cached_format_policy_for(g);
                &policy_arc
            } else {
                crate::lang::fmt::kayo_lang_policy()
            };

        let mut matched_cases: Vec<String> = entries
            .iter()
            .filter(|(_, is_spec, cst)| {
                (!*is_spec || pat.include_spec)
                    && super::patterns::match_fmt_pattern_in_cst(cst, policy, pat)
            })
            .map(|(cid, _, _)| cid.clone())
            .collect();
        matched_cases.sort();
        matched_cases.dedup();
        fmt_pattern_hits.insert(pat.id.clone(), matched_cases);
    }
    Ok(fmt_pattern_hits)
}

/// Trustless Z3 `Unsat` pruning of uncovered depth-2 rule windows.
///
/// Proved-unreachable windows move into `waived` and never shrink `total`;
/// results are cached by machine digest, rule pair, and Z3 identity.
fn prune_unreachable_rule_windows(
    base_core: &crate::lang::core_ir::CoreProgram,
    cache: Option<&dyn crate::lang::cache::ArtifactCache>,
    active_universe: &BTreeSet<String>,
    rich_hits: &BTreeSet<String>,
    waived_obligation_ids: &mut BTreeSet<String>,
    waiver_rows: &mut Vec<super::patterns::WaiverAuditRow>,
) {
    let base_table = base_core.digest_table();
    let z3_tc = crate::lang::cache::detect_external_tools();
    for obl in active_universe {
        if rich_hits.contains(obl) || waived_obligation_ids.contains(obl) {
            continue;
        }
        if let Some(rest) = obl.strip_prefix("rule_win::")
            && let Some((machine, pair)) = rest.split_once("::")
            && let Some((r1, r2)) = pair.split_once("->")
        {
            let (status, detail) = crate::lang::prove::check_rule_window_reachability_cached(
                base_core,
                &base_table,
                machine,
                r1,
                r2,
                cache,
                &z3_tc,
            );
            if status == crate::lang::prove::RuleWindowProofStatus::Unreachable {
                waived_obligation_ids.insert(obl.clone());
                waiver_rows.push(super::patterns::WaiverAuditRow {
                    id: obl.clone(),
                    scope: super::patterns::WaiverScope::Item,
                    standing: super::patterns::WaiverStanding::Proved,
                    matched_obligations: 1,
                    auto_lapsed: false,
                    stale_digest: false,
                    current_digest: None,
                    soundness_faults: Vec::new(),
                    detail: format!("Z3-proved unreachable: {detail}"),
                });
            }
        }
    }
}

/// Non-empty `.kayo` files directly under `spec_root`, sorted by path and labelled `spec:<name>`.
fn spec_kayo_sources(spec_root: &Path) -> Result<Vec<(String, String)>, LangError> {
    Ok(read_spec_kayo_files(spec_root)?
        .into_iter()
        .filter(|(_, src)| !src.trim().is_empty())
        .map(|(file, src)| {
            let label = format!(
                "spec:{}",
                file.file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("spec.kayo")
            );
            (label, src)
        })
        .collect())
}

/// Every `.kayo` file directly under `spec_root` with its contents, sorted by path. Any
/// directory, entry, or read error is returned instead of shrinking the set.
fn read_spec_kayo_files(spec_root: &Path) -> Result<Vec<(std::path::PathBuf, String)>, LangError> {
    let io_err = |path: &Path, err: std::io::Error| LangError::Io {
        context: format!("reading [spec] source `{}`", path.display()),
        detail: err.to_string(),
    };
    let mut files = Vec::new();
    for entry in std::fs::read_dir(spec_root).map_err(|e| io_err(spec_root, e))? {
        let path = entry.map_err(|e| io_err(spec_root, e))?.path();
        if path.extension().and_then(|e| e.to_str()) == Some("kayo") {
            files.push(path);
        }
    }
    files.sort();
    files
        .into_iter()
        .map(|file| {
            let src = std::fs::read_to_string(&file).map_err(|e| io_err(&file, e))?;
            Ok((file, src))
        })
        .collect()
}

/// Inputs shared by the report-level axes of a spec-driven audit.
struct AxisContext<'a, 'o> {
    target: &'a Path,
    repo_root: Option<&'a Path>,
    flow_meta: &'a FlowAuditMetadata,
    manifest: &'a KayoFlowManifest,
    loaded: &'a LoadedFlowSpec,
    base_core: &'a crate::lang::core_ir::CoreProgram,
    cov_schema: &'a crate::lang::coverage::CoverageSchema,
    plan: &'a super::EffectiveExecutionPlan,
    outcomes: &'a Outcomes<'o>,
    spec_root: &'a Path,
    case_dep_sets: usize,
    active_universe: &'a BTreeSet<String>,
    rich_hits: &'a BTreeSet<String>,
    waived: &'a BTreeSet<String>,
}

impl AxisContext<'_, '_> {
    fn uncovered(&self, id: &str) -> bool {
        !self.rich_hits.contains(id) && !self.waived.contains(id)
    }

    fn gap(
        &self,
        severity: super::GapSeverity,
        axis: &str,
        id: String,
        summary: String,
        action: String,
    ) -> super::GapItem {
        super::GapItem {
            severity,
            axis: axis.to_owned(),
            id,
            file: Some(rel_display(self.target, self.repo_root)),
            summary,
            action,
        }
    }

    fn soundness_failure(
        &self,
        report: &mut AuditReport,
        axis: &str,
        id: &str,
        failure: &str,
        action: &str,
    ) {
        report.soundness_ok = false;
        report.gate_ok = false;
        report.soundness_failures.push(failure.to_owned());
        report.gate_failures.push(failure.to_owned());
        report.gaps.push(self.gap(
            super::GapSeverity::Soundness,
            axis,
            id.to_owned(),
            failure.to_owned(),
            action.to_owned(),
        ));
    }
}

/// One report-level axis of a spec-driven audit.
///
/// Axes run after [`finalize_audit_report`] in a fixed order,
/// each adding its scorecard row, `--next` gaps, and gate or soundness failures.
/// Every axis consults the [`super::EffectiveExecutionPlan`] in [`AxisContext`]
/// exactly where the monolithic pipeline did.
trait AuditAxis {
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError>;
}

fn guard_mcdc_atom_hint(
    schema: &crate::lang::coverage::CoverageSchema,
    mcdc_id: &str,
) -> String {
    let Some(rest) = mcdc_id.strip_prefix("mcdc::") else {
        return String::new();
    };
    let Some((gkey, atom_part)) = rest.rsplit_once("::atom_") else {
        return String::new();
    };
    let Ok(idx) = atom_part.parse::<usize>() else {
        return String::new();
    };
    let Some(&gid) = schema.guard_index.get(gkey) else {
        return String::new();
    };
    let Some(entry) = schema.guards.get(gid as usize) else {
        return String::new();
    };
    match entry.atoms.get(idx) {
        Some(expr) => format!(" (`{expr}`)"),
        None => String::new(),
    }
}

/// 4-bucket depth-1/depth-2 semantic coverage (waived obligations never shrink `total`).
struct SemanticCoverageAxis {
    /// Eligible `law_antecedent::<L>` obligations that Z3 proved non-vacuous; only these emit
    /// dynamic corpus-witness `"was never witnessed as true"` gaps when uncovered.
    proved_law_antecedents: BTreeSet<String>,
    /// Structurally eligible, unwaived `law_antecedent::<L>` obligations that Z3 did not verify
    /// (`!proved && !refuted`); emits proof gaps when `non_vacuous != Off` and fails closed in
    /// strict mode.
    unverified_law_antecedents: Vec<String>,
}

impl AuditAxis for SemanticCoverageAxis {
    #[expect(
        clippy::too_many_lines,
        clippy::large_stack_frames,
        reason = "attaches depth-1/depth-2 coverage row, strict fn-branch gates, and clustered syntax-path gaps"
    )]
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError> {
        let coverage = &ctx.flow_meta.coverage;
        if coverage.non_vacuous != crate::lang::coverage::FnBranchMode::Off
            && !self.unverified_law_antecedents.is_empty()
        {
            if coverage.non_vacuous == crate::lang::coverage::FnBranchMode::Strict {
                report.gate_ok = false;
                report.gate_failures.push(format!(
                    "Strict non_vacuous coverage could not verify {} implication-law antecedent obligation(s) because Z3 did not verify them (e.g. `{}`)",
                    self.unverified_law_antecedents.len(),
                    self.unverified_law_antecedents[0]
                ));
            }
            let cap = if coverage.non_vacuous == crate::lang::coverage::FnBranchMode::Strict {
                20
            } else {
                10
            };
            for uid in self.unverified_law_antecedents.iter().take(cap) {
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Proof,
                    "non-vacuity",
                    uid.clone(),
                    format!("Implication law antecedent `{uid}` could not be verified by Z3 (disabled, unavailable, or inconclusive)"),
                    format!(
                        "Run with Z3 proofs enabled so `{uid}` is verified non-vacuous, or add an explicit `[[waiver]]` for `{uid}`"
                    ),
                ));
            }
        }
        let show_semantic_cov = coverage.depth >= 2
            || coverage.rule_windows.effective_depth(coverage.depth) >= 2
            || coverage.call_edges.effective_depth(coverage.depth) >= 2
            || coverage.effect_edges.effective_depth(coverage.depth) >= 2
            || coverage.bits_pairs.effective_depth(coverage.depth) >= 2
            || coverage.syntax_paths.effective_depth(coverage.depth) >= 2
            || coverage.grammar_slots.effective_depth(coverage.depth) >= 2
            || coverage.grammar_negatives.effective_depth(coverage.depth) >= 2
            || coverage.lexer_boundaries.effective_depth(coverage.depth) >= 2
            || coverage.fn_branches != crate::lang::coverage::FnBranchMode::Off
            || coverage.guard_mcdc != crate::lang::coverage::FnBranchMode::Off
            || coverage.non_vacuous != crate::lang::coverage::FnBranchMode::Off
            || !ctx.flow_meta.waiver.is_empty();
        if !show_semantic_cov || ctx.active_universe.is_empty() {
            return Ok(());
        }
        let total = ctx.active_universe.len();
        let candidate_dead: BTreeSet<String> = ctx
            .active_universe
            .iter()
            .filter(|id| {
                (id.starts_with("fn_arm::") || id.starts_with("fn_if::")) && ctx.uncovered(id)
            })
            .cloned()
            .collect();
        let proved_dead: BTreeSet<String> =
            if ctx.plan.z3_proofs.value && z3_available() && !candidate_dead.is_empty() {
                kayo_lang_verify::lang::funnel_v2::verify_dead_branches_with_z3(
                    ctx.base_core,
                    &candidate_dead,
                )
                .into_iter()
                .map(|p| p.branch().to_owned())
                .collect()
            } else {
                BTreeSet::new()
            };
        let passed = ctx
            .active_universe
            .iter()
            .filter(|id| ctx.rich_hits.contains(*id) || proved_dead.contains(*id))
            .count();
        let waived = ctx
            .active_universe
            .iter()
            .filter(|id| {
                !ctx.rich_hits.contains(*id)
                    && !proved_dead.contains(*id)
                    && ctx.waived.contains(*id)
            })
            .count();
        let mut uncovered_semantic: Vec<String> = ctx
            .active_universe
            .iter()
            .filter(|id| ctx.uncovered(id) && !proved_dead.contains(*id))
            .cloned()
            .collect();
        uncovered_semantic.sort();
        report.coverage.uncovered_semantic = uncovered_semantic;
        report.coverage.proved_dead_branches = proved_dead.iter().cloned().collect();
        let uncovered = total.saturating_sub(passed + waived);
        report.axes.push(super::AxisScore::build(
            "coverage",
            "semantic-depth-coverage",
            format!("Semantic Coverage (depth={})", coverage.depth),
            false,
            passed,
            0,
            waived,
            uncovered,
            "coverage",
        ));

        let uncovered_branches: Vec<&String> = ctx
            .active_universe
            .iter()
            .filter(|id| {
                (id.starts_with("fn_arm::") || id.starts_with("fn_if::"))
                    && ctx.uncovered(id)
                    && !proved_dead.contains(*id)
            })
            .collect();
        if coverage.fn_branches == crate::lang::coverage::FnBranchMode::Strict
            && !uncovered_branches.is_empty()
        {
            report.gate_ok = false;
            report.gate_failures.push(format!(
                "Strict fn_branches coverage has {} uncovered branch(es) (e.g. `{}`)",
                uncovered_branches.len(),
                uncovered_branches[0]
            ));
            for bid in uncovered_branches.iter().take(20) {
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Coverage,
                    "semantic-depth-coverage",
                    (*bid).clone(),
                    format!("Strict function branch `{bid}` has 0 corpus hits"),
                    format!(
                        "Add a Holds corpus case exercising `{bid}` or declare an explicit `[[waiver]]`"
                    ),
                ));
            }
        }

        // Scoped Guard MC/DC (`requires` / `where` compound boolean predicates).
        if coverage.guard_mcdc != crate::lang::coverage::FnBranchMode::Off {
            let uncovered_mcdc: Vec<&String> = ctx
                .active_universe
                .iter()
                .filter(|id| id.starts_with("mcdc::") && ctx.uncovered(id))
                .collect();
            if coverage.guard_mcdc == crate::lang::coverage::FnBranchMode::Strict
                && !uncovered_mcdc.is_empty()
            {
                report.gate_ok = false;
                report.gate_failures.push(format!(
                    "Strict guard_mcdc coverage has {} uncovered guard atom(s) (e.g. `{}`)",
                    uncovered_mcdc.len(),
                    uncovered_mcdc[0]
                ));
            }
            let cap = if coverage.guard_mcdc == crate::lang::coverage::FnBranchMode::Strict {
                20
            } else {
                10
            };
            for mid in uncovered_mcdc.iter().take(cap) {
                let atom_hint = guard_mcdc_atom_hint(ctx.cov_schema, mid);
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Coverage,
                    "guard-mcdc",
                    (*mid).clone(),
                    format!("Guard MC/DC atom `{mid}`{atom_hint} lacks an independent true/false flip pair"),
                    format!(
                        "Add Holds corpus cases where `{mid}` independently flips the guard outcome (or waive)"
                    ),
                ));
            }
        }

        // Guard & implication-law non-vacuity (`cover!` / `sometimes`).
        if coverage.non_vacuous != crate::lang::coverage::FnBranchMode::Off {
            let uncovered_nv: Vec<&String> = ctx
                .active_universe
                .iter()
                .filter(|id| {
                    (id.starts_with("non_vacuous::")
                        || (id.starts_with("law_antecedent::")
                            && self.proved_law_antecedents.contains(*id)))
                        && ctx.uncovered(id)
                })
                .collect();
            if coverage.non_vacuous == crate::lang::coverage::FnBranchMode::Strict
                && !uncovered_nv.is_empty()
            {
                report.gate_ok = false;
                report.gate_failures.push(format!(
                    "Strict non_vacuous coverage has {} unexercised guard/law antecedent(s) (e.g. `{}`)",
                    uncovered_nv.len(),
                    uncovered_nv[0]
                ));
            }
            let cap = if coverage.non_vacuous == crate::lang::coverage::FnBranchMode::Strict {
                20
            } else {
                10
            };
            for nvid in uncovered_nv.iter().take(cap) {
                let kind = if nvid.starts_with("law_antecedent::") {
                    "Implication law antecedent"
                } else {
                    "Guard precondition"
                };
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Coverage,
                    "non-vacuity",
                    (*nvid).clone(),
                    format!("{kind} `{nvid}` was never witnessed as true in any Holds corpus case"),
                    format!(
                        "Add a Holds corpus case satisfying `{nvid}` to prove it is non-vacuous (or waive)"
                    ),
                ));
            }
        }

        let non_syntax_depth2 = coverage.depth >= 2
            || coverage.rule_windows.effective_depth(coverage.depth) >= 2
            || coverage.call_edges.effective_depth(coverage.depth) >= 2
            || coverage.effect_edges.effective_depth(coverage.depth) >= 2
            || coverage.bits_pairs.effective_depth(coverage.depth) >= 2;
        if non_syntax_depth2 {
            let uncovered_non_syntax: Vec<&String> = ctx
                .active_universe
                .iter()
                .filter(|id| {
                    (id.starts_with("rule_win::")
                        || id.starts_with("call_edge::")
                        || id.starts_with("effect_edge::")
                        || id.starts_with("bits::"))
                        && ctx.uncovered(id)
                })
                .collect();
            for oid in uncovered_non_syntax.iter().take(10) {
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Coverage,
                    "semantic-depth-coverage",
                    (*oid).clone(),
                    format!("Depth-2 obligation `{oid}` has 0 corpus hits"),
                    format!(
                        "Add a Holds corpus case exercising `{oid}` or add a justified `[[waiver]]`"
                    ),
                ));
            }
        }

        if coverage.syntax_paths.effective_depth(coverage.depth) >= 2 {
            let mut prec_labels: BTreeSet<String> = BTreeSet::new();
            for g in &ctx.base_core.grammars {
                for r in g.all_rules() {
                    if r.level > 0 {
                        match &r.rhs {
                            crate::lang::core_ir::GrammarRhs::Ctor {
                                enum_name, variant, ..
                            }
                            | crate::lang::core_ir::GrammarRhs::UnitCtor {
                                enum_name, variant,
                            } => {
                                prec_labels.insert(format!("{}::{enum_name}::{variant}", g.name));
                            }
                            crate::lang::core_ir::GrammarRhs::BracketVar(_) => {}
                        }
                    }
                }
            }

            let mut syntax_clusters: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
            for id in ctx
                .active_universe
                .iter()
                .filter(|id| id.starts_with("syntax_path::") && ctx.uncovered(id))
            {
                let Some((parent_key, child_key, c_short)) = parse_syntax_path_id(id) else {
                    continue;
                };
                let is_prec = prec_labels.contains(parent_key) && prec_labels.contains(child_key);
                syntax_clusters
                    .entry(parent_key.to_owned())
                    .or_default()
                    .push((c_short.to_owned(), is_prec));
            }
            let mut ranked_clusters: Vec<_> = syntax_clusters
                .into_iter()
                .map(|(parent_key, mut children)| {
                    children.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
                    let prec_count = children.iter().filter(|(_, p)| *p).count();
                    let total = children.len();
                    (prec_count, total, parent_key, children)
                })
                .collect();
            ranked_clusters.sort_by(|a, b| {
                b.0.cmp(&a.0)
                    .then_with(|| b.1.cmp(&a.1))
                    .then_with(|| a.2.cmp(&b.2))
            });
            for (prec_count, _, parent_key, children) in ranked_clusters.into_iter().take(8) {
                let preview: Vec<String> = children
                    .iter()
                    .take(5)
                    .map(|(c, p)| {
                        if *p {
                            format!("{c} [prec-interaction]")
                        } else {
                            c.clone()
                        }
                    })
                    .collect();
                let more = children.len().saturating_sub(preview.len());
                let suffix = if more > 0 {
                    format!(" (+{more} more)")
                } else {
                    String::new()
                };
                let prec_note = if prec_count > 0 {
                    format!(" ({prec_count} precedence-interaction pair(s))")
                } else {
                    String::new()
                };
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Coverage,
                    "semantic-depth-coverage",
                    format!("syntax_path::{parent_key}"),
                    format!(
                        "Parent `{parent_key}` has {} uncovered depth-2 child nesting(s){prec_note}: {}{suffix}",
                        children.len(),
                        preview.join(", ")
                    ),
                    format!(
                        "Add a corpus case nesting one of [{}] directly under `{parent_key}` (or waive)",
                        preview.join(", ")
                    ),
                ));
            }
        }
        if coverage.grammar_slots.effective_depth(coverage.depth) >= 2 {
            let mut prec_labels: BTreeSet<String> = BTreeSet::new();
            for g in &ctx.base_core.grammars {
                for r in g.all_rules() {
                    if r.level > 0 {
                        match &r.rhs {
                            crate::lang::core_ir::GrammarRhs::Ctor {
                                enum_name, variant, ..
                            }
                            | crate::lang::core_ir::GrammarRhs::UnitCtor {
                                enum_name, variant,
                            } => {
                                prec_labels.insert(format!("{}::{enum_name}::{variant}", g.name));
                            }
                            crate::lang::core_ir::GrammarRhs::BracketVar(_) => {}
                        }
                    }
                }
            }
            let mut slot_clusters: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
            for id in ctx
                .active_universe
                .iter()
                .filter(|id| id.starts_with("syntax_slot::") && ctx.uncovered(id))
            {
                let Some(rest) = id.strip_prefix("syntax_slot::") else {
                    continue;
                };
                let Some((parent_slot, child_key)) = rest.split_once("->") else {
                    continue;
                };
                let parent_key = parent_slot.split('#').next().unwrap_or(parent_slot);
                let c_short = child_key
                    .split_once("::")
                    .map_or(child_key, |(_, tail)| tail);
                let is_prec = prec_labels.contains(parent_key) && prec_labels.contains(child_key);
                slot_clusters
                    .entry(parent_slot.to_owned())
                    .or_default()
                    .push((c_short.to_owned(), is_prec));
            }
            let mut ranked: Vec<_> = slot_clusters
                .into_iter()
                .map(|(ps, mut children)| {
                    children.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
                    let prec_count = children.iter().filter(|(_, p)| *p).count();
                    let total = children.len();
                    (prec_count, total, ps, children)
                })
                .collect();
            ranked.sort_by(|a, b| {
                b.0.cmp(&a.0)
                    .then_with(|| b.1.cmp(&a.1))
                    .then_with(|| a.2.cmp(&b.2))
            });
            for (prec_count, _, ps, children) in ranked.into_iter().take(8) {
                let preview: Vec<String> = children
                    .iter()
                    .take(5)
                    .map(|(c, p)| {
                        if *p {
                            format!("{c} [prec-interaction]")
                        } else {
                            c.clone()
                        }
                    })
                    .collect();
                let more = children.len().saturating_sub(preview.len());
                let suffix = if more > 0 {
                    format!(" (+{more} more)")
                } else {
                    String::new()
                };
                let prec_note = if prec_count > 0 {
                    format!(" ({prec_count} precedence-interaction slot pair(s))")
                } else {
                    String::new()
                };
                let (g_or_head, nt_opt, _) =
                    crate::lang::coverage::ObligationId::split_grammar_prod(
                        ps.rsplit_once('#').map_or(ps.as_str(), |(p, _)| p),
                    );
                let waiver_target = nt_opt.map_or_else(
                    || g_or_head.to_owned(),
                    |nt| format!("{g_or_head}::{nt}"),
                );
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Coverage,
                    "grammar-slots",
                    format!("syntax_slot::{ps}"),
                    format!(
                        "Slot `{ps}` has {} uncovered child nesting(s){prec_note}: {}{suffix}",
                        children.len(),
                        preview.join(", ")
                    ),
                    format!(
                        "Add a corpus case placing one of [{}] in slot `{ps}` (or add a hub waiver with scope = \"hub\", family = \"grammar_slots\", target = \"{waiver_target}\")",
                        preview.join(", ")
                    ),
                ));
            }
        }

        if coverage.grammar_negatives.effective_depth(coverage.depth) >= 2 {
            let uncovered_negs: Vec<&String> = ctx
                .active_universe
                .iter()
                .filter(|id| {
                    (id.starts_with("lr_non_assoc::")
                        || id.starts_with("lr_error::")
                        || id.starts_with("lex_prefix::"))
                        && ctx.uncovered(id)
                })
                .collect();
            for nid in uncovered_negs.iter().take(12) {
                let (summary, action) = if nid.starts_with("lr_non_assoc::") {
                    (
                        format!("Non-associative rejection `{nid}` has 0 negative corpus hits"),
                        format!("Add a negative corpus case triggering non-associativity refusal `{nid}`"),
                    )
                } else if nid.starts_with("lex_prefix::") {
                    (
                        format!("Incomplete token/comment DFA prefix `{nid}` has 0 negative corpus hits"),
                        format!("Add a negative corpus case with an incomplete/unterminated token prefix for `{nid}`"),
                    )
                } else {
                    (
                        format!("LR(1) syntax-error class `{nid}` has 0 negative corpus hits"),
                        format!("Add a negative corpus case triggering an unexpected lookahead in `{nid}`"),
                    )
                };
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Coverage,
                    "grammar-negatives",
                    (*nid).clone(),
                    summary,
                    action,
                ));
            }
        }

        if coverage.lexer_boundaries.effective_depth(coverage.depth) >= 2 {
            let uncovered_bnds: Vec<&String> = ctx
                .active_universe
                .iter()
                .filter(|id| id.starts_with("tok_boundary::") && ctx.uncovered(id))
                .collect();
            for bid in uncovered_bnds.iter().take(10) {
                report.gaps.push(ctx.gap(
                    super::GapSeverity::Coverage,
                    "lexer-boundaries",
                    (*bid).clone(),
                    format!("Lexer DFA boundary `{bid}` has 0 corpus hits"),
                    format!("Add a corpus case exercising lexer boundary `{bid}` (or waive)"),
                ));
            }
        }
        Ok(())
    }
}

/// Enriches uncovered `grammar-obligations`, `grammar-slots`, and `grammar-negatives` gaps with
/// anti-anchored structural BNF / token regex class shapes (never copy-pasteable dummy witnesses).
struct GrammarObligationBnfEnricher;

impl AuditAxis for GrammarObligationBnfEnricher {
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError> {
        use crate::lang::coverage::ObligationId;

        for gap in &mut report.gaps {
            if gap.axis == "grammar-obligations"
                && let Some((gname, label)) = parse_grammar_obligation_id(&gap.id)
                && let Some(g) = ctx.base_core.grammars.iter().find(|g| g.name == gname)
                && let Some(bnf) =
                    crate::lang::grammar_gen::render_production_bnf_for_grammar(g, label)
            {
                gap.action = format!(
                    "Add a corpus case exercising `{label}` (BNF: `{bnf}`) in `{gname}`"
                );
            } else if gap.axis == "grammar-slots"
                && let Some(rest) = gap.id.strip_prefix("syntax_slot::")
                && let Some((parent, slot_s)) = rest.rsplit_once('#')
                && let Some((gname, label)) = parent.split_once("::")
                && let Some(g) = ctx.base_core.grammars.iter().find(|g| g.name == gname)
                && let Some(bnf) =
                    crate::lang::grammar_gen::render_production_bnf_for_grammar(g, label)
            {
                gap.action = format!("{} (slot #{slot_s} in BNF: `{bnf}`)", gap.action);
            } else if gap.axis == "grammar-negatives" {
                match ObligationId::parse(&gap.id) {
                    Some(ObligationId::LexPrefix { grammar, token }) => {
                        if let Some(g) = ctx.base_core.grammars.iter().find(|g| g.name == grammar) {
                            if let Some(cidx_s) = token.strip_prefix("comment_")
                                && let Ok(cidx) = cidx_s.parse::<usize>()
                                && let Some(&(tok_idx, _, _)) =
                                    crate::lang::cst_runtime::grammar_skip_comment_specs(g)
                                        .iter()
                                        .find(|&&(_, idx, _)| idx == cidx)
                                && let Some(tok) = g.tokens.get(tok_idx)
                            {
                                gap.action = format!(
                                    "Add a negative corpus case with an incomplete prefix of skipped comment `{}` (`{token}`, regex shape: `{}`) in `{grammar}`",
                                    tok.name, tok.pattern
                                );
                            } else if let Some(tok) = g.tokens.iter().find(|t| t.name == token) {
                                gap.action = format!(
                                    "Add a negative corpus case with an incomplete prefix of token `{token}` (regex shape: `{}`) in `{grammar}`",
                                    tok.pattern
                                );
                            }
                        }
                    }
                    Some(ObligationId::LrError { grammar, nonterm }) => {
                        if let Some(g) = ctx.base_core.grammars.iter().find(|g| g.name == grammar)
                            && let Some(nt) = g.nonterms.iter().find(|n| n.name == nonterm)
                        {
                            gap.action = format!(
                                "Add a negative corpus case failing inside nonterminal `{nonterm}` ({} production(s)) in `{grammar}`",
                                nt.rules.len()
                            );
                        }
                    }
                    Some(ObligationId::LrNonAssoc { grammar, op }) => {
                        if let Some(g) = ctx.base_core.grammars.iter().find(|g| g.name == grammar)
                            && let Some(bnf) =
                                crate::lang::grammar_gen::render_production_bnf_for_grammar(g, op)
                        {
                            gap.action = format!("{} (operator BNF: `{bnf}`)", gap.action);
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }
}

/// `Obligation × Leg` differential blind spots surfaced in `--next`.
struct LegBlindSpotAxis;

impl AuditAxis for LegBlindSpotAxis {
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError> {
        for spot in report.coverage.obligation_leg_blind_spots.iter().take(10) {
            report.gaps.push(ctx.gap(
                super::GapSeverity::Coverage,
                "differential-coverage",
                format!("leg-blindspot:{}", spot.obligation_id),
                format!(
                    "Obligation `{}` covered on core-eval (e.g. {}) has 0 Agree hits on leg(s): {}",
                    spot.obligation_id,
                    spot.witness_cases.join(", "),
                    spot.uncovered_legs.join(", "),
                ),
                format!(
                    "Investigate why leg(s) [{}] do not Agree on `{}` witness case(s)",
                    spot.uncovered_legs.join(", "),
                    spot.obligation_id,
                ),
            ));
        }
        Ok(())
    }
}

/// Stale or auto-lapsed `[[waiver]]` entries, which fail the gate.
struct WaiverGateAxis {
    failures: Vec<String>,
}

impl AuditAxis for WaiverGateAxis {
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError> {
        for wf in self.failures {
            report.gate_ok = false;
            report.gate_failures.push(wf.clone());
            report.gaps.push(ctx.gap(
                super::GapSeverity::Hygiene,
                "waivers",
                "waiver-audit".to_owned(),
                wf,
                "Update or remove the stale/auto-lapsed `[[waiver]]` in hillclimb.toml".to_owned(),
            ));
        }
        Ok(())
    }
}

/// Verifies `ToolingLayer` artifacts (`.tmLanguage.json`, `grammar.js`, `highlights.scm`) against
/// synthesized Purdom tokens whenever a spec declares grammars.
struct GrammarToolingAxis;

impl AuditAxis for GrammarToolingAxis {
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError> {
        use kayo_lang_verify::lang::backend::Backend as _;
        let scope = super::root_scope::RootScope::new(ctx.base_core);
        let root_grammars: Vec<_> = ctx
            .base_core
            .grammars
            .iter()
            .filter(|g| scope.owns_grammar(&g.name))
            .collect();
        if root_grammars.is_empty() {
            return Ok(());
        }
        let mut tooling_pass = 0usize;
        let mut tooling_fail = 0usize;
        let mut tooling_errs: Vec<String> = Vec::new();
        match kayo_lang_verify::lang::backend::tooling::ToolingBackend.emit(ctx.base_core) {
            Ok(tooling_out) => {
                for g in &root_grammars {
                    match kayo_lang_verify::lang::backend::tooling::verify_tooling_with_purdom(
                        g,
                        &tooling_out,
                    ) {
                        Ok(()) => tooling_pass += 1,
                        Err(err) => {
                            tooling_fail += 1;
                            tooling_errs.push(format!("{}: {err}", g.name));
                        }
                    }
                }
            }
            Err(err) => {
                tooling_fail = root_grammars.len();
                tooling_errs.push(format!("ToolingBackend::emit failed: {err}"));
            }
        }
        report.axes.push(super::AxisScore::build(
            "checks",
            "grammar-tooling",
            "Grammar Tooling [TextMate / Tree-sitter]".to_owned(),
            true,
            tooling_pass,
            tooling_fail,
            0,
            0,
            "gaps",
        ));
        for fail in &tooling_errs {
            ctx.soundness_failure(
                report,
                "grammar-tooling",
                "grammar-tooling-purdom",
                fail,
                "Fix TextMate / Tree-sitter emission or token highlighting rules",
            );
        }
        Ok(())
    }
}

/// Grammar-driven cross-leg parity axis (Tier-1 intrinsic `parse_str`/`unparse`/`highlight(lex)`
/// + Tier-2 `driver = "source"` `eval_fn` for non-kayo-dsl specs like `kayo-lang-ir`).
struct GrammarGenParityAxis;

impl AuditAxis for GrammarGenParityAxis {
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError> {
        let legs = &ctx.plan.fuzz_legs.value;
        let scope = super::root_scope::RootScope::new(ctx.base_core);
        if !ctx
            .base_core
            .grammars
            .iter()
            .any(|g| scope.owns_grammar(&g.name))
            || legs.is_empty()
        {
            return Ok(());
        }
        let tier2_eval = (ctx.manifest.spec.driver == "source"
            && !ctx.manifest.compares_with_kayo_dsl())
            .then(|| ctx.manifest.primary_source_eval());
        let gf_summary = super::grammar_fuzz::run_grammar_cross_leg_parity(
            ctx.base_core,
            tier2_eval,
            legs,
            &ctx.loaded.wasm_hooks,
            ctx.outcomes,
        )?;
        report.axes.push(grammar_parity_axis(&gf_summary));
        if gf_summary.total_probes > 0 {
            for fail in &gf_summary.failures {
                ctx.soundness_failure(
                    report,
                    "grammar-gen-parity",
                    "grammar-cross-leg-parity",
                    fail,
                    "Fix CoreEval vs Native grammar parser/highlighter/eval divergence on the minimal counterexample above",
                );
            }
            report.cache_hits = ctx.outcomes.hits.load(std::sync::atomic::Ordering::Relaxed);
            report.cache_misses = ctx
                .outcomes
                .misses
                .load(std::sync::atomic::Ordering::Relaxed);
        }
        if let Some(summary) = grammar_parity_not_graded(&gf_summary) {
            report.gaps.push(ctx.gap(
                super::GapSeverity::Coverage,
                "grammar-gen-parity",
                "grammar-parity-not-graded".to_owned(),
                summary,
                "Enable a leg that can run the grammar probes, or cover the grammar with corpus cases"
                    .to_owned(),
            ));
        }
        report.grammar_fuzz = Some(Box::new(gf_summary));
        Ok(())
    }
}

/// Scores a grammar parity run. Skipped probes are uncovered, and so is a run without a probe.
fn grammar_parity_axis(summary: &GrammarFuzzSummary) -> super::AxisScore {
    let mut detail = vec![if summary.grammars_checked.is_empty() {
        "no grammar probed".to_owned()
    } else {
        summary.grammars_checked.join(", ")
    }];
    if summary.verdict() == GrammarFuzzVerdict::Inconclusive {
        detail.push("inconclusive".to_owned());
    }
    if let Some(rate) = summary.finished_rate() {
        detail.push(format!("finished {:.1}%", rate * 100.0));
    }
    if summary.skipped_probes > 0 {
        detail.push(format!("{} skipped", summary.skipped_probes));
    }
    super::AxisScore::build(
        "checks",
        "grammar-gen-parity",
        format!("Grammar Cross-Leg Parity ({})", detail.join("; ")),
        false,
        summary.passed,
        summary.failed,
        0,
        summary.skipped_probes + usize::from(summary.total_probes == 0),
        "gaps",
    )
}

/// Describes the probes, grammars, and legs that a grammar parity run did not grade.
fn grammar_parity_not_graded(summary: &GrammarFuzzSummary) -> Option<String> {
    if summary.total_probes > 0 && summary.skipped_probes == 0 && summary.skipped.is_empty() {
        return None;
    }
    let mut text = format!(
        "Grammar parity compared {} of {} probe(s), {} skipped",
        summary.compared(),
        summary.total_probes,
        summary.skipped_probes
    );
    for reason in &summary.skipped {
        text.push_str("; ");
        text.push_str(reason);
    }
    Some(text)
}

/// Digest and blast-radius invariants over the sealed Core-IR and the valid corpus sources.
struct TransformAxis;

impl AuditAxis for TransformAxis {
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError> {
        let valid_corpus_sources: Vec<(String, String)> = report
            .cases
            .iter()
            .filter(|c| {
                Path::new(&c.path)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
                    && !c.source.trim().is_empty()
                    && !c.source.starts_with("// entry ")
                    && !c.id.contains("::")
                    && c.is_credit_eligible()
                    && crate::lang::fmt::parse_kayo_cst(&c.source).is_ok()
            })
            .map(|c| (c.id.clone(), c.source.clone()))
            .collect();
        let check_aot_kayo_tables = ctx
            .manifest
            .projection
            .iter()
            .any(|p| p.kind == "fmt" && p.grammar.is_none());
        let transform_summary = audit_core_transforms(
            ctx.base_core,
            ctx.case_dep_sets,
            &ctx.loaded.entry_path,
            ctx.spec_root,
            ctx.flow_meta.audit.require_fmt,
            check_aot_kayo_tables,
            &valid_corpus_sources,
            Some(ctx.outcomes),
        );
        report.cache_hits = ctx.outcomes.hits.load(std::sync::atomic::Ordering::Relaxed);
        report.cache_misses = ctx
            .outcomes
            .misses
            .load(std::sync::atomic::Ordering::Relaxed);
        let tf_failed = transform_summary.failures.len();
        report.axes.push(super::AxisScore::build(
            "checks",
            "transforms",
            "Digest & Blast-Radius Invariants",
            false,
            transform_summary.checks_passed,
            tf_failed,
            0,
            0,
            "gaps",
        ));
        for fail in &transform_summary.failures {
            ctx.soundness_failure(
                report,
                "transforms",
                "digest-invariance",
                fail,
                "Fix canonical Core-IR hashing or blast-radius isolation regression",
            );
        }
        report.transforms = Some(transform_summary);
        Ok(())
    }
}

/// Formatter and lint completeness (`FMT-2`), 2D formatter cells, LR(1) conflicts,
/// and the metamorphic formatter operators.
/// Waived formatter items move to `waived` and never shrink `total`.
struct FmtCompletenessAxis {
    completeness: Option<super::FmtCompletenessSummary>,
}

impl AuditAxis for FmtCompletenessAxis {
    fn attach(self, ctx: &AxisContext<'_, '_>, report: &mut AuditReport) -> Result<(), LangError> {
        if let Some(fc) = self.completeness {
            fmt_completeness_row(ctx, report, &fc);
            fmt_2d_row(ctx, report, &fc);
            fmt_lr_row(ctx, report, &fc);
            fmt_metamorphic_row(ctx, report, &fc);
            report.fmt_completeness = Some(Box::new(fc));
        } else if ctx.flow_meta.audit.require_fmt_completeness {
            report.gate_ok = false;
            report.gate_failures.push(
                "require_fmt_completeness = true requires at least one `[[projection]] kind = \"fmt\"`".to_owned(),
            );
            report.gaps.push(ctx.gap(
                super::GapSeverity::Coverage,
                "fmt-completeness",
                "fmt-completeness::missing-projection".to_owned(),
                "Manifest sets `require_fmt_completeness = true` but declares no `[[projection]] kind = \"fmt\"`".to_owned(),
                "Declare a `[[projection]] kind = \"fmt\"` (with optional `grammar = \"<G>\"`) or disable `require_fmt_completeness`".to_owned(),
            ));
        }
        Ok(())
    }
}

fn fmt_completeness_row(
    ctx: &AxisContext<'_, '_>,
    report: &mut AuditReport,
    fc: &super::FmtCompletenessSummary,
) {
    let waived = ctx.waived;
    let total_checks = fc.constructs_total
        + fc.slots_total
        + fc.pairs_total
        + fc.lint_checks_total
        + fc.mutants_total;
    let passed_checks = fc.constructs_hit
        + fc.slots_hit
        + fc.pairs_hit
        + fc.lint_checks_passed
        + fc.mutants_killed;
    let waived_comp = fc
        .missing_constructs
        .iter()
        .filter(|c| waived.contains(&format!("fmt-construct:{c}")))
        .count()
        + fc.missing_slots
            .iter()
            .filter(|s| waived.contains(&format!("fmt-slot:{s}")))
            .count()
        + fc.missing_pairs
            .iter()
            .filter(|p| waived.contains(&format!("fmt-pair:{p}")))
            .count();
    let uncovered_checks = total_checks.saturating_sub(passed_checks + waived_comp);
    report.axes.push(super::AxisScore::build(
        "coverage",
        "fmt-completeness",
        format!("Formatter & Lint Completeness ({})", fc.mode),
        false,
        passed_checks,
        0,
        waived_comp,
        uncovered_checks,
        "coverage",
    ));
    if !ctx.flow_meta.audit.require_fmt_completeness {
        return;
    }
    fmt_completeness_gaps(ctx, report, fc);
    if uncovered_checks > 0 {
        report.gate_ok = false;
        report.gate_failures.push(format!(
            "Formatter & lint completeness ({passed_checks}/{total_checks}, {waived_comp} waived) has {uncovered_checks} gap(s) (constructs {}/{}, slots {}/{}, pairs {}/{}, lints {}/{}, mutants {}/{})",
            fc.constructs_hit,
            fc.constructs_total,
            fc.slots_hit,
            fc.slots_total,
            fc.pairs_hit,
            fc.pairs_total,
            fc.lint_checks_passed,
            fc.lint_checks_total,
            fc.mutants_killed,
            fc.mutants_total,
        ));
    }
}

fn fmt_completeness_gaps(
    ctx: &AxisContext<'_, '_>,
    report: &mut AuditReport,
    fc: &super::FmtCompletenessSummary,
) {
    let coverage = super::GapSeverity::Coverage;
    for c in &fc.missing_constructs {
        let id = format!("fmt-construct:{c}");
        if ctx.waived.contains(&id) {
            continue;
        }
        report.gaps.push(ctx.gap(
            coverage,
            "fmt-completeness",
            id,
            format!("CST construct `{c}` has 0 dirty-to-clean `fmt` corpus hits"),
            format!("Add a messy->canonical pair exercising `{c}` in `corpus/fmt/`"),
        ));
    }
    for s in &fc.missing_slots {
        let id = format!("fmt-slot:{s}");
        if ctx.waived.contains(&id) {
            continue;
        }
        report.gaps.push(ctx.gap(
            coverage,
            "fmt-completeness",
            id,
            format!("Formatting slot/directive `{s}` has 0 `fmt` corpus hits"),
            format!("Add a `corpus/fmt/` case exercising `{s}`"),
        ));
    }
    for p in &fc.missing_pairs {
        let id = format!("fmt-pair:{p}");
        if ctx.waived.contains(&id) {
            continue;
        }
        report.gaps.push(ctx.gap(
            coverage,
            "fmt-completeness",
            id,
            format!("Token-boundary spacing class `{p}` has 0 dirty-to-clean `fmt` hits"),
            format!("Add a messy->canonical `corpus/fmt/` pair exercising `{p}`"),
        ));
    }
    for l in &fc.missing_lint_checks {
        report.gaps.push(ctx.gap(
            coverage,
            "fmt-completeness",
            format!("fmt-lint:{l}"),
            format!("Lint completeness check `{l}` is uncovered"),
            format!("Add a `corpus/fmt/` case covering `{l}`"),
        ));
    }
    for m in &fc.survived_mutants {
        report.gaps.push(ctx.gap(
            coverage,
            "fmt-completeness",
            m.clone(),
            format!("Formatter mutant `{m}` survived `corpus/fmt/`"),
            format!("Pin a dirty->canonical `corpus/fmt/` pair that kills `{m}`"),
        ));
    }
}

/// 2D formatter completeness (trivia shapes, directive × trivia, formable merge hazards),
/// hard-gated when `require_fmt_completeness = true` (`FMT-28b`).
fn fmt_2d_row(
    ctx: &AxisContext<'_, '_>,
    report: &mut AuditReport,
    fc: &super::FmtCompletenessSummary,
) {
    let waived = ctx.waived;
    let total_2d = fc.trivia_shapes_total + fc.directive_trivia_total + fc.merge_hazards_total;
    let passed_2d = fc.trivia_shapes_hit + fc.directive_trivia_hit + fc.merge_hazards_hit;
    let waived_2d = fc
        .missing_trivia_shapes
        .iter()
        .filter(|sh| waived.contains(&format!("fmt-trivia:{sh}")))
        .count()
        + fc.missing_directive_trivia
            .iter()
            .filter(|dt| waived.contains(*dt))
            .count()
        + fc.missing_merge_hazards
            .iter()
            .filter(|mh| waived.contains(&format!("fmt-hazard:{mh}")))
            .count();
    let uncovered_2d = total_2d.saturating_sub(passed_2d + waived_2d);
    let gate_2d = ctx.flow_meta.audit.require_fmt_completeness;
    if total_2d == 0 {
        return;
    }
    report.axes.push(super::AxisScore::build(
        "coverage",
        "fmt-2d",
        format!("Formatter 2D ({})", fc.mode),
        gate_2d,
        passed_2d,
        if gate_2d { uncovered_2d } else { 0 },
        waived_2d,
        if gate_2d { 0 } else { uncovered_2d },
        "coverage",
    ));
    let sev = if gate_2d {
        super::GapSeverity::Soundness
    } else {
        super::GapSeverity::Coverage
    };
    for sh in &fc.missing_trivia_shapes {
        let id = format!("fmt-trivia:{sh}");
        if waived.contains(&id) {
            continue;
        }
        report.gaps.push(ctx.gap(
            sev,
            "fmt-2d",
            id,
            format!("Trivia shape `{sh}` has 0 formatter corpus hits"),
            format!("Add a corpus case exercising trivia shape `{sh}`"),
        ));
    }
    for dt in &fc.missing_directive_trivia {
        if waived.contains(dt) {
            continue;
        }
        report.gaps.push(ctx.gap(
            sev,
            "fmt-2d",
            dt.clone(),
            format!("2D formatter cell `{dt}` has 0 corpus hits"),
            format!("Add a corpus case exercising `{dt}`"),
        ));
    }
    for mh in &fc.missing_merge_hazards {
        let id = format!("fmt-hazard:{mh}");
        if waived.contains(&id) {
            continue;
        }
        report.gaps.push(ctx.gap(
            sev,
            "fmt-2d",
            id,
            format!("Token merge hazard `{mh}` has 0 formatter corpus hits"),
            format!("Add a corpus case exercising multi-char hazard `{mh}`"),
        ));
    }
    if gate_2d && uncovered_2d > 0 {
        report.gate_ok = false;
        report.gate_failures.push(format!(
            "formatter 2D completeness failed (`require_fmt_completeness = true`): \
             {uncovered_2d} uncovered cell(s) across trivia shapes, directive x trivia, and merge hazards"
        ));
    }
}

/// Advisory grammar LR(1) conflict coverage, separate from the gated `fmt-2d` axis,
/// with minimal LALR(1) token skeletons guiding corpus expansion.
fn fmt_lr_row(
    ctx: &AxisContext<'_, '_>,
    report: &mut AuditReport,
    fc: &super::FmtCompletenessSummary,
) {
    if fc.lr_conflicts_total == 0 {
        return;
    }
    let waived_lr = fc
        .missing_lr_conflicts
        .iter()
        .filter(|lr| ctx.waived.contains(&format!("fmt-lr:{lr}")))
        .count();
    let uncovered_lr = fc
        .lr_conflicts_total
        .saturating_sub(fc.lr_conflicts_hit + waived_lr);
    report.axes.push(super::AxisScore::build(
        "coverage",
        "fmt-lr",
        format!("Grammar LR(1) Conflicts ({})", fc.mode),
        false,
        fc.lr_conflicts_hit,
        0,
        waived_lr,
        uncovered_lr,
        "coverage",
    ));
    for lr in &fc.missing_lr_conflicts {
        let id = format!("fmt-lr:{lr}");
        if ctx.waived.contains(&id) {
            continue;
        }
        let action = fc.lr_conflict_skeletons.get(lr).map_or_else(
            || format!("Add a corpus case exercising precedence/associativity `{lr}`"),
            |skel| {
                format!(
                    "Add a corpus case exercising `{lr}` (minimal LR(1) token skeleton: `{skel}`)"
                )
            },
        );
        report.gaps.push(ctx.gap(
            super::GapSeverity::Coverage,
            "fmt-lr",
            id,
            format!("Resolved LR(1) conflict `{lr}` has 0 corpus hits"),
            action,
        ));
    }
}

/// Strict soundness of the universal metamorphic formatter operators.
fn fmt_metamorphic_row(
    ctx: &AxisContext<'_, '_>,
    report: &mut AuditReport,
    fc: &super::FmtCompletenessSummary,
) {
    if fc.metamorphic_total == 0 {
        return;
    }
    let meta_failed = fc.metamorphic_failures.len();
    let meta_inconclusive = fc
        .metamorphic_total
        .saturating_sub(fc.metamorphic_passed + meta_failed);
    report.axes.push(super::AxisScore::build(
        "checks",
        "fmt-metamorphic",
        format!("Universal Metamorphic Formatter Operators ({})", fc.mode),
        false,
        fc.metamorphic_passed,
        meta_failed,
        0,
        meta_inconclusive,
        "coverage",
    ));
    for fail in &fc.metamorphic_failures {
        ctx.soundness_failure(
            report,
            "fmt-metamorphic",
            "fmt-metamorphic",
            fail,
            "Fix universal metamorphic formatter invariant regression",
        );
    }
}

/// Runs [`check_source_transforms`] on the entry module of the specification at `entry_path`,
/// reusing a verified CAS result keyed by `(base_core.semantic_digest, blake3(entry_src))` when
/// `outcomes` provides an active cache.
///
/// Self-tests are removed, so only digests are compared: evaluating them again for each transform
/// takes over 10 s on `kore-in-kayo`.
fn check_entry_transforms_cached(
    base_core: Option<&crate::lang::core_ir::CoreProgram>,
    entry_path: &Path,
    outcomes: Option<&Outcomes<'_>>,
) -> Result<Vec<String>, LangError> {
    let manifest = if entry_path.is_dir() {
        entry_path.join("kayo.toml")
    } else {
        entry_path.to_path_buf()
    };
    let entry = if manifest.file_name().is_some_and(|n| n == "kayo.toml") && manifest.is_file() {
        KayoManifest::load(&manifest)?.entry_path()
    } else if entry_path.is_dir() {
        entry_path.join("main.kayo")
    } else {
        entry_path.to_path_buf()
    };
    let src = std::fs::read_to_string(&entry).map_err(|e| LangError::Io {
        context: entry.display().to_string(),
        detail: e.to_string(),
    })?;
    let cache_slot = base_core.zip(outcomes).and_then(|(core, o)| {
        let cache = o.cache?;
        let tc = crate::lang::cache::ToolDeps::NONE.project(o.toolchain().clone());
        if cache.is_persistent() && !tc.is_persistable() {
            return None;
        }
        let src_hash = blake3::hash(src.as_bytes());
        let key = crate::lang::cache::CacheKey::from_parts(
            "entry-transforms",
            1,
            tc,
            &[core.semantic_digest.as_bytes(), src_hash.as_bytes()],
        );
        Some((cache, o, key))
    });
    if let Some((cache, o, ref key)) = cache_slot
        && let Some(cached) = crate::lang::cache::load_outcome_record::<Vec<String>>(cache, key)
    {
        o.hits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return Ok(cached);
    }
    let broken = check_source_transforms(
        &src,
        &mut EvaluationCache::default(),
        |src| {
            let overrides = BTreeMap::from([(entry.clone(), src.to_owned())]);
            load_and_elaborate_with_overrides(&entry, &overrides)?.1.with_tests(Vec::new())
        },
        |_, _| Evaluation {
            outcome: (),
            coverage: (),
        },
    )?;
    if let Some((cache, o, ref key)) = cache_slot {
        o.misses.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        crate::lang::cache::store_outcome_record(cache, key, &broken);
    }
    Ok(broken)
}

#[cfg(test)]
fn check_entry_transforms(entry_path: &Path) -> Result<Vec<String>, LangError> {
    check_entry_transforms_cached(None, entry_path, None)
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "runs all native Core-IR, sensitivity, Spec-EMI, metamorphic cache, comment, fmt, perturbation, and differential CST checks"
)]
fn audit_core_transforms(
    base_core: &crate::lang::core_ir::CoreProgram,
    case_depsets_recorded: usize,
    entry_path: &Path,
    spec_root: &Path,
    require_fmt_fixed_point: bool,
    check_aot_kayo_tables: bool,
    valid_corpus_sources: &[(String, String)],
    outcomes: Option<&Outcomes<'_>>,
) -> super::TransformAuditSummary {
    let base_table = base_core.digest_table();
    let mut failures = Vec::new();
    let mut passed = 0_usize;
    let mut total = 1 + SourceTransform::ALL.len();

    // 1. World-1 digest matches sealed CoreDigestTable.
    if base_core.semantic_digest == base_table.world1_digest.to_string() {
        passed += 1;
    } else {
        failures.push(
            "world1-digest-mismatch: CoreProgram::semantic_digest disagrees with CoreDigestTable"
                .to_owned(),
        );
    }

    // 2. The shared source transforms keep World-1 digests.
    match check_entry_transforms_cached(Some(base_core), entry_path, outcomes) {
        Ok(broken) => {
            passed += SourceTransform::ALL
                .iter()
                .filter(|t| !broken.iter().any(|f| f.starts_with(&format!("{t:?}:"))))
                .count();
            failures.extend(broken.into_iter().map(|f| format!("source-transform: {f}")));
        }
        Err(err) => failures.push(format!("source-transform: {err}")),
    }

    // 3..4. Source-level whitespace & `kayo fmt` invariance checks over `[spec]` files.
    let spec_kayo_files = match read_spec_kayo_files(spec_root) {
        Ok(files) => files,
        Err(err) => {
            total += 1;
            failures.push(format!("spec-source-read: {err}"));
            Vec::new()
        }
    };
    if !spec_kayo_files.is_empty() {
        // 3. Every `[spec]` file satisfies all 5 CST `kayo fmt` invariants (and canonical fixed
        // point when `[hillclimb] require_fmt = true`).
        total += 1;
        let mut fmt_spec_ok = true;
        for (file, src) in &spec_kayo_files {
            match crate::lang::fmt::format_source_with_lints(src) {
                Ok(det) if !require_fmt_fixed_point || det.unchanged => {}
                Ok(_) => {
                    fmt_spec_ok = false;
                    failures.push(format!(
                        "spec-fmt-fixed-point: `{}` is not formatted canonically (run `kayo fmt`)",
                        file.display()
                    ));
                }
                Err(err) => {
                    fmt_spec_ok = false;
                    failures.push(format!(
                        "spec-fmt-invariant: `{}` failed CST formatter oracle: {err}",
                        file.display()
                    ));
                }
            }
        }
        if fmt_spec_ok {
            passed += 1;
        }

        // 4. Full-corpus seeded whitespace + blank-line + comment-injection perturbation check:
        // perturbing indentation, horizontal spacing, and blank lines across ALL `[spec]` files
        // AND ALL valid `.kayo` corpus cases preserves `canon_surface` AND converges to the exact
        // same `blake3(fmt(src))` (`FMT-2` Axis 5).
        total += 1;
        let mut ws_meta_ok = true;
        for (file, src) in &spec_kayo_files {
            let perturbed = perturb_safe_whitespace(src);
            match (
                crate::lang::fmt::format_source(src),
                crate::lang::fmt::format_source(&perturbed),
                crate::lang::hash::canon_surface_source(src),
                crate::lang::hash::canon_surface_source(&perturbed),
            ) {
                (Ok(fa), Ok(fb), Ok(ha), Ok(hb)) if fa == fb && ha == hb => {}
                (Ok(fa), Ok(fb), _, _) if fa != fb => {
                    ws_meta_ok = false;
                    failures.push(format!(
                        "whitespace-convergence: perturbed spec `{}` did not converge to identical formatted bytes",
                        file.display()
                    ));
                }
                _ => {
                    ws_meta_ok = false;
                    failures.push(format!(
                        "whitespace-invariance: perturbed spec `{}` drifted in canon_surface or parse",
                        file.display()
                    ));
                }
            }
            let commented = format!("// kayo-perturb-comment\n{src}");
            if let (Ok(ha), Ok(hc), Ok(fc)) = (
                crate::lang::hash::canon_surface_source(src),
                crate::lang::hash::canon_surface_source(&commented),
                crate::lang::fmt::format_source(&commented),
            ) {
                if ha != hc || !fc.contains("// kayo-perturb-comment") {
                    ws_meta_ok = false;
                    failures.push(format!(
                        "comment-perturbation: `{}` drifted under leading comment injection",
                        file.display()
                    ));
                }
            } else {
                ws_meta_ok = false;
                failures.push(format!(
                    "comment-perturbation: `{}` failed parse/fmt under comment injection",
                    file.display()
                ));
            }
        }
        for (cid, src) in valid_corpus_sources {
            if src.contains("kayo-fmt: off") || src.contains("kayo-fmt:off") {
                continue;
            }
            let perturbed = perturb_safe_whitespace(src);
            match (
                crate::lang::fmt::format_source(src),
                crate::lang::fmt::format_source(&perturbed),
                crate::lang::hash::canon_surface_source(src),
                crate::lang::hash::canon_surface_source(&perturbed),
            ) {
                (Ok(fa), Ok(fb), Ok(ha), Ok(hb)) if fa == fb && ha == hb => {}
                (Ok(fa), Ok(fb), _, _) if fa != fb => {
                    ws_meta_ok = false;
                    failures.push(format!(
                        "whitespace-convergence: perturbed corpus `{cid}` did not converge to identical formatted bytes"
                    ));
                    break;
                }
                _ => {
                    ws_meta_ok = false;
                    failures.push(format!(
                        "whitespace-invariance: perturbed corpus `{cid}` drifted in canon_surface or parse"
                    ));
                    break;
                }
            }
            // Multi-line steerable perturbation: force one comma-separated steerable list
            // multi-line and assert full 5-oracle + `canon_surface` invariance!
            if let Some(ml) = perturb_steerable_multiline(src) {
                match (
                    crate::lang::fmt::format_source(&ml),
                    crate::lang::hash::canon_surface_source(src),
                    crate::lang::hash::canon_surface_source(&ml),
                ) {
                    (Ok(_), Ok(ha), Ok(hb)) if ha == hb => {}
                    (Err(err), _, _) => {
                        ws_meta_ok = false;
                        failures.push(format!(
                            "steerable-multiline-perturbation: `{cid}` failed formatter oracle: {err}"
                        ));
                        break;
                    }
                    _ => {
                        ws_meta_ok = false;
                        failures.push(format!(
                            "steerable-multiline-perturbation: `{cid}` drifted in canon_surface"
                        ));
                        break;
                    }
                }
            }
        }
        if ws_meta_ok {
            passed += 1;
        }

        // 7b. Dynamic CRLF invariance + cleanup (`sort_imports`, `expand_smashed_lines`,
        // `format_range`) invariants (`FMT-16`, zero checked-in CRLF files in git).
        total += 1;
        let mut cleanup_crlf_ok = true;
        for (file, src) in &spec_kayo_files {
            let crlf = crate::lang::fmt::synthesize_crlf(src);
            match (
                crate::lang::fmt::format_source(src),
                crate::lang::fmt::format_source(&crlf),
            ) {
                (Ok(lf_out), Ok(crlf_out)) if lf_out == crlf_out && !crlf_out.contains('\r') => {}
                _ => {
                    cleanup_crlf_ok = false;
                    failures.push(format!(
                        "crlf-invariance: `{}` diverged between LF and synthesized CRLF",
                        file.display()
                    ));
                }
            }
        }
        let sort_probe = "// Header\n\nimport zeta::{b, a};\nimport alpha::{c}; // eof";
        if let Ok((sorted, true)) = crate::lang::fmt::sort_imports(sort_probe) {
            if !sorted.starts_with("// Header\n\nimport alpha::{c}; // eof\nimport zeta::{a, b};\n") {
                cleanup_crlf_ok = false;
                failures.push("sort-imports-invariant: header or EOF comment drifted".to_owned());
            }
        } else {
            cleanup_crlf_ok = false;
            failures.push("sort-imports-invariant: probe failed".to_owned());
        }
        let smashed_probe = "fn f() -> S {\n    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n}\n";
        if let Ok((expanded, 1)) = crate::lang::fmt::expand_smashed_lines(smashed_probe) {
            if !expanded.contains("alpha_field_one: 1000000000,\n") {
                cleanup_crlf_ok = false;
                failures.push("expand-smashed-invariant: probe did not expand".to_owned());
            }
        } else {
            cleanup_crlf_ok = false;
            failures.push("expand-smashed-invariant: probe failed".to_owned());
        }
        let range_probe = "// kayo-fmt: off\nfn a(x:U8)->U8{x+1}\n// kayo-fmt: on\n\nfn b(y:U8)->U8{y+2}\n";
        let a_pos = range_probe.find("fn a").unwrap_or(0);
        let b_pos = range_probe.find("fn b").unwrap_or(0);
        if crate::lang::fmt::format_range(range_probe, a_pos, a_pos + 10)
            .ok()
            .flatten()
            .is_some()
            || crate::lang::fmt::format_range(range_probe, b_pos, range_probe.len())
                .ok()
                .flatten()
                .is_none()
        {
            cleanup_crlf_ok = false;
            failures.push("format-range-invariant: fmt_off or decl-snap check failed".to_owned());
        }
        if cleanup_crlf_ok {
            passed += 1;
        }

        // 8b (`FMT-21`): Embedded AOT static `kayo_lang_tables.bin` freshness + byte-for-byte
        // parity against live format grammar when the manifest enables the built-in `fmt` oracle.
        if check_aot_kayo_tables
            && let Some(fmt_g) = base_core.grammars.iter().find(|g| g.format.is_some())
        {
            total += 1;
            let mut cst_parity_ok = true;
            let live_digest = crate::lang::fmt::kayo_tables::grammar_tables_digest(fmt_g);
            if live_digest != crate::lang::fmt::kayo_lang_tables_digest() {
                cst_parity_ok = false;
                failures.push(
                    "aot-tables-freshness: kayo_lang_tables.bin is stale relative to syntax.kayo"
                        .to_owned(),
                );
            }
            let mut parity_sources: Vec<(String, String)> = Vec::new();
            for (file, src) in &spec_kayo_files {
                parity_sources.push((file.display().to_string(), src.clone()));
            }
            for (cid, src) in valid_corpus_sources {
                parity_sources.push((cid.clone(), src.clone()));
            }
            for (label, sample) in &parity_sources {
                if !cst_parity_ok {
                    break;
                }
                let gen_cst = crate::lang::cst::parse_grammar_cst_with_options(fmt_g, sample, false);
                if !gen_cst.is_ok() || gen_cst.arena.full_text() != *sample {
                    cst_parity_ok = false;
                    failures.push(format!(
                        "syntax-kayo-lossless-cst: `{label}` failed lossless parse under syntax.kayo"
                    ));
                    break;
                }
                match (
                    crate::lang::fmt::format_source(sample),
                    crate::lang::fmt::generic::format_grammar_source(fmt_g, sample),
                ) {
                    (Ok(aot_fmt), Ok(live_fmt)) if aot_fmt == live_fmt => {}
                    (Ok(aot_fmt), Ok(live_fmt)) => {
                        cst_parity_ok = false;
                        failures.push(format!(
                            "aot-vs-live-fmt-parity: `{label}` diverged (AOT len {} vs live len {})",
                            aot_fmt.len(),
                            live_fmt.len()
                        ));
                        break;
                    }
                    _ => {
                        cst_parity_ok = false;
                        failures.push(format!(
                            "aot-vs-live-fmt-parity: `{label}` errored in formatter"
                        ));
                        break;
                    }
                }
            }
            if cst_parity_ok {
                passed += 1;
            }
        }
    }

    // 5. Digest-Sensitivity across World-1 (fn, const, grammar production & token) and World-2
    //    (query & test): mutating any dependency MUST change its digest and invalidate CaseDepSet.
    total += 1;
    let mut sensitivity_ok = true;
    if let Some(first_fn) = base_core.fns.first() {
        let mut mut_fn = base_core.clone().into_data();
        mut_fn.fns[0].body = crate::lang::core_ir::Expr::Str(
            "__digest_sensitivity_probe__".to_owned(),
            crate::lang::core_ir::CoreTy::Str,
        );
        let mut_table = crate::lang::core_hash::compute_digest_table(&mut_fn);
        let key = (
            crate::lang::core_ir::DeclNamespace::Value,
            first_fn.name.clone(),
        );
        if mut_table.world1_digest == base_table.world1_digest
            || mut_table.defs.get(&key) == base_table.defs.get(&key)
        {
            sensitivity_ok = false;
            failures.push(format!(
                "digest-sensitivity: mutating fn `{}` did not change its digest",
                first_fn.name
            ));
        }
    }
    if let Some(first_const) = base_core.consts.first() {
        let mut mut_c = base_core.clone().into_data();
        mut_c.consts[0].value = crate::lang::core_ir::Expr::Str(
            "__const_sensitivity_probe__".to_owned(),
            crate::lang::core_ir::CoreTy::Str,
        );
        let mut_table = crate::lang::core_hash::compute_digest_table(&mut_c);
        if mut_table.world1_digest == base_table.world1_digest {
            sensitivity_ok = false;
            failures.push(format!(
                "digest-sensitivity: mutating const `{}` did not change world1_digest",
                first_const.name
            ));
        }
    }
    if let Some(first_gram) = base_core.grammars.first() {
        let gkey = (
            crate::lang::core_ir::DeclNamespace::Grammar,
            first_gram.name.clone(),
        );
        if !first_gram.tokens.is_empty() {
            let mut mut_tok = base_core.clone().into_data();
            mut_tok.grammars[0].tokens[0].pattern.push('x');
            let mut_table = crate::lang::core_hash::compute_digest_table(&mut_tok);
            if mut_table.defs.get(&gkey) == base_table.defs.get(&gkey)
                || mut_table.world1_digest == base_table.world1_digest
            {
                sensitivity_ok = false;
                failures.push(format!(
                    "digest-sensitivity: mutating token rule in grammar `{}` did not change digest",
                    first_gram.name
                ));
            }
        }
        if first_gram.nonterms.iter().any(|nt| !nt.rules.is_empty()) {
            let mut mut_prod = base_core.clone().into_data();
            if let Some(nt) = mut_prod.grammars[0]
                .nonterms
                .iter_mut()
                .find(|nt| !nt.rules.is_empty())
            {
                nt.rules[0]
                    .items
                    .push(crate::lang::core_ir::GrammarItem::Lit(
                        "__prod_probe__".to_owned(),
                    ));
            }
            let mut_table = crate::lang::core_hash::compute_digest_table(&mut_prod);
            if mut_table.defs.get(&gkey) == base_table.defs.get(&gkey)
                || mut_table.world1_digest == base_table.world1_digest
            {
                sensitivity_ok = false;
                failures.push(format!(
                    "digest-sensitivity: mutating production in grammar `{}` did not change digest",
                    first_gram.name
                ));
            }
        }
    }
    if sensitivity_ok {
        passed += 1;
    }

    // 6. Spec-EMI & World-2 invalidation check: dead-branch edits hit CaseDepSet cache while
    //    hot-branch, grammar, and World-2 query/test edits invalidate it.
    total += 1;
    let mut emi_ok = true;
    {
        let emi_src = r"
fn hot(x: Int) -> Int { x + 1 }
fn cold(x: Int) -> Int { x + 100 }
fn pick(x: Int) -> Int { if (x > 0) { hot(x) } else { cold(x) } }
test emi_probe { pick(5) }
";
        let mem_cache = crate::lang::cache::MemoryCache::new();
        let tc = crate::lang::cache::ToolchainId::ephemeral();
        if let (Ok(base_p), Ok(cold_p), Ok(hot_p)) = (
            crate::lang::elaborate_spec(emi_src),
            crate::lang::elaborate_spec(&emi_src.replace("x + 100", "x * 999")),
            crate::lang::elaborate_spec(&emi_src.replace("x + 1", "x + 2")),
        ) {
            let r1 = crate::lang::depset::eval_program_cached(&base_p, &mem_cache, &tc, "emi");
            let r2 = crate::lang::depset::eval_program_cached(&cold_p, &mem_cache, &tc, "emi");
            let r3 = crate::lang::depset::eval_program_cached(&hot_p, &mem_cache, &tc, "emi");
            let direct_hot = crate::lang::depset::format_outcome_summary(
                &crate::lang::core_eval::eval_program(&hot_p),
            );
            match (r1, r2, r3) {
                (Ok(a), Ok(b), Ok(c))
                    if !a.cache_hit
                        && b.cache_hit
                        && !c.cache_hit
                        && a.witness.outcome_summary == b.witness.outcome_summary
                        && c.witness.outcome_summary == direct_hot
                        && c.witness.outcome_summary != a.witness.outcome_summary => {}
                _ => {
                    emi_ok = false;
                    failures.push(
                        "spec-emi-violation: dead-branch hit or hot-branch invalidation failed"
                            .to_owned(),
                    );
                }
            }
        } else {
            emi_ok = false;
            failures.push("spec-emi-violation: failed to elaborate Spec-EMI probe".to_owned());
        }
    }
    if emi_ok {
        passed += 1;
    }

    // 10. Metamorphic `cached == clean` + zero warm misses on `Outcomes::batch` & `eval_program_cached`.
    total += 1;
    let mut cached_clean_ok = true;
    {
        let mem_cache = crate::lang::cache::MemoryCache::new();
        let outcomes = crate::lang::flow::artifacts::Outcomes::new(Some(&mem_cache));
        let clean = vec![CanonicalOutcome::Finished {
            value: "int(42)".to_owned(),
        }];
        let probe = OutcomeBatchKey::Transform(TransformProbeKey);
        let cold = outcomes.batch(probe, clean.len(), || clean.clone());
        let warm = outcomes.batch(probe, clean.len(), || {
            vec![CanonicalOutcome::Error {
                message: "unexpected uncached re-execution on warm run".to_owned(),
            }]
        });
        let hits = outcomes.hits.load(std::sync::atomic::Ordering::Relaxed);
        let misses = outcomes.misses.load(std::sync::atomic::Ordering::Relaxed);
        if !matches!((cold, warm), (Ok(a), Ok(b)) if a == clean && b == clean && hits == 1 && misses == 1)
        {
            cached_clean_ok = false;
            failures.push(format!(
                "metamorphic-cache-violation: cached != clean or warm run missed (hits={hits}, misses={misses})"
            ));
        }
    }
    if cached_clean_ok {
        passed += 1;
    }

    super::TransformAuditSummary {
        world1_decls_hashed: base_table.defs.len(),
        case_depsets_recorded,
        checks_passed: passed,
        checks_total: total,
        failures,
    }
}

/// Injects a single newline after the first comma inside a single-line steerable list in `src`
/// (if one exists) to exercise multi-line steerable formatting across non-brace closers (`>`, `.`,
/// `)`, `]`) over the general corpus without mutating strings or comments.
fn perturb_steerable_multiline(src: &str) -> Option<String> {
    use crate::lang::fmt::generic::{PF_EBNF_SEP, PF_STEERABLE};
    use crate::lang::syntax_tree::{NodeId, TokenId};

    let parsed = crate::lang::fmt::parse_kayo_cst(src);
    if !parsed.is_ok() {
        return None;
    }
    let policy = crate::lang::fmt::kayo_lang_policy();
    for (nid_idx, nd) in parsed.arena.nodes.iter().enumerate() {
        let Some((_, pf)) = policy.prod_info_for(nd.kind) else {
            continue;
        };
        if (pf.flags & (PF_STEERABLE | PF_EBNF_SEP)) == 0 || nd.has_any_newline() || nd.full_len == 0
        {
            continue;
        }
        let nid = NodeId(u32::try_from(nid_idx).unwrap_or(0));
        let first_tok = parsed.arena.first_token(nid)?;
        let last_tok = parsed.arena.last_token(nid)?;
        for tid_u32 in first_tok.0..=last_tok.0 {
            let tid = TokenId(tid_u32);
            if parsed.arena.token_text(tid) == "," {
                let t = parsed.arena.token(tid);
                let pos = (t.text_start + t.text_len) as usize;
                if pos < src.len() && src.is_char_boundary(pos) {
                    let mut out = String::with_capacity(src.len() + 2);
                    out.push_str(&src[..pos]);
                    out.push('\n');
                    out.push_str(&src[pos..]);
                    return Some(out);
                }
            }
        }
    }
    None
}

/// Deterministic CST-trivia whitespace perturbation (`FMT-16`/`FMT-20`): walks flat
/// [`SyntaxArena`] tokens (never touching string literals, regexes, or block comments) and
/// perturbs indentation (spaces + tabs), horizontal padding, CRLF line endings, and excessive
/// blank lines (4× `\n\n\n\n`) while preserving `// kayo-fmt: off` regions verbatim.
fn perturb_safe_whitespace(src: &str) -> String {
    use crate::lang::syntax_tree::TokenId;
    use crate::lang::trivia::TriviaKind;

    let parsed = crate::lang::fmt::parse_kayo_cst(src);
    if !parsed.is_ok() {
        return src.to_owned();
    }
    let arena = &parsed.arena;
    let mut out = String::with_capacity(src.len() + 256);
    let mut nl_idx = 0usize;

    for tok_idx in 0..arena.tokens.len() {
        let tid = TokenId(u32::try_from(tok_idx).unwrap_or(u32::MAX));
        let mut blank_run = 0usize;
        let mut saw_comment = false;
        for &tr in arena.token_leading(tid) {
            match tr.kind {
                TriviaKind::Newline => {
                    nl_idx += 1;
                    blank_run += 1;
                    out.push_str(if nl_idx.is_multiple_of(4) { "\r\n" } else { "\n" });
                    let is_existing_blank = (!saw_comment && blank_run == 1) || blank_run >= 2;
                    if is_existing_blank && nl_idx.is_multiple_of(3) {
                        out.push_str("\n\n");
                    }
                }
                TriviaKind::Whitespace => {
                    let indent = match tok_idx % 4 {
                        0 => "",
                        1 => "  ",
                        2 => "\t",
                        _ => "       ",
                    };
                    out.push_str(indent);
                }
                TriviaKind::LineComment | TriviaKind::BlockComment => {
                    saw_comment = true;
                    blank_run = 0;
                    out.push_str(tr.text(src));
                }
            }
        }
        out.push_str(arena.token_text(tid));
        for &tr in arena.token_trailing(tid) {
            match tr.kind {
                TriviaKind::Newline => {
                    nl_idx += 1;
                    out.push_str(if nl_idx.is_multiple_of(4) { "\r\n" } else { "\n" });
                }
                TriviaKind::Whitespace => match tok_idx % 3 {
                    0 => out.push(' '),
                    1 => out.push_str("   "),
                    _ => out.push_str(" \t "),
                },
                TriviaKind::LineComment | TriviaKind::BlockComment => {
                    out.push_str(tr.text(src));
                }
            }
        }
    }
    out
}

#[expect(
    clippy::too_many_lines,
    reason = "evaluates equivalent_outputs, distinct_outputs, and fixed_point flow properties"
)]
pub(super) fn evaluate_flow_properties(
    specs: &[FlowPropertySpec],
    cases: &[CaseAuditEntry],
    default_projection: &str,
) -> Vec<FlowPropertyResult> {
    let by_id: BTreeMap<&str, &CaseAuditEntry> =
        cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let mut out = Vec::with_capacity(specs.len());
    for spec in specs {
        let proj = if spec.projection.is_empty() {
            default_projection.to_owned()
        } else {
            spec.projection.clone()
        };
        let mut manifest_errors = Vec::new();
        let mut failures = Vec::new();
        let mut resolved: Vec<(&str, &str)> = Vec::new();
        for cid in &spec.cases {
            if let Some(entry) = by_id.get(cid.as_str()) {
                if !entry.is_credit_eligible() {
                    failures.push(format!(
                        "member `{cid}` is {:?}, not Holds ({})",
                        entry.determination_kind(),
                        entry.outcome_summary
                    ));
                }
                let prefix = if spec.projection.is_empty()
                    || spec.projection == "result"
                    || default_projection.split_whitespace().next() == Some(proj.as_str())
                {
                    String::new()
                } else {
                    format!("{proj}:")
                };
                let value = CompareLeg::CANONICAL
                    .iter()
                    .find_map(|leg| {
                        entry
                            .legs
                            .get(&format!("{prefix}{}", leg.as_str()))?
                            .output
                            .as_deref()
                    })
                    .or_else(|| {
                        entry
                            .legs
                            .get(&format!("{prefix}kayo-dsl-fmt"))
                            .and_then(|c| c.output.as_deref())
                    })
                    .or_else(|| {
                        let gprefix = format!("{prefix}grammar:");
                        entry
                            .legs
                            .iter()
                            .find(|(k, _)| k.starts_with(&gprefix))
                            .and_then(|(_, c)| c.output.as_deref())
                    });
                if let Some(value) = value {
                    resolved.push((cid.as_str(), value));
                } else {
                    failures.push(format!("missing {proj} output for {cid}"));
                }
            } else {
                manifest_errors.push(format!("missing case `{cid}` in flow"));
            }
        }
        let min_cases = if spec.relation == PropertyRelation::FixedPoint {
            1
        } else {
            2
        };
        if spec.cases.len() < min_cases {
            manifest_errors.push(format!("property requires at least {min_cases} case(s)"));
        }
        if failures.is_empty() && manifest_errors.is_empty() {
            match spec.relation {
                PropertyRelation::FixedPoint => {
                    for &(cid, val) in &resolved {
                        if let Some(entry) = by_id.get(cid) {
                            let expected = format!(
                                "ok:blake3:{}",
                                super::review::blake3_hex(&entry.source)
                            );
                            if val != expected {
                                failures.push(format!(
                                    "`{cid}` is not a formatting fixed point (expected `{expected}`, got `{val}`)"
                                ));
                            }
                        }
                    }
                }
                PropertyRelation::EquivalentOutputs => {
                    let (first_id, first_val) = resolved[0];
                    for &(cid, val) in &resolved[1..] {
                        if val != first_val {
                            failures.push(format!(
                                "`{first_id}` produced `{first_val}` != `{cid}` produced `{val}`"
                            ));
                        }
                    }
                }
                PropertyRelation::DistinctOutputs => {
                    for i in 0..resolved.len() {
                        for j in (i + 1)..resolved.len() {
                            let (id_a, val_a) = resolved[i];
                            let (id_b, val_b) = resolved[j];
                            if val_a == val_b {
                                failures.push(format!(
                                    "`{id_a}` and `{id_b}` collapsed to identical output `{val_a}`"
                                ));
                            }
                        }
                    }
                }
            }
        }
        let valid = manifest_errors.is_empty();
        failures.splice(0..0, manifest_errors);
        let waived = valid && spec.waive.is_some() && !failures.is_empty();
        let xpass = spec.waive.is_some() && failures.is_empty();
        if xpass {
            failures.push("XPass: waived property now holds — remove waive".to_owned());
        }
        let holds = failures.is_empty();
        out.push(FlowPropertyResult {
            name: spec.name.clone(),
            description: spec.description.clone(),
            projection: proj,
            relation: spec.relation,
            cases: spec.cases.clone(),
            holds,
            waived,
            xpass,
            failures,
        });
    }
    out
}

/// Folds a secondary projection's manifest pin into its case. A stale pin outranks a waiver, a
/// waiver outranks a gap, and a failed primary projection keeps its own outcome.
fn merge_projection_pin(case: &mut CaseAuditEntry, pin: Option<CaseKind>, fc: &KayoFlowCaseReport) {
    const RANKED: [CaseKind; 3] = [CaseKind::Gap, CaseKind::Waived, CaseKind::XPass];
    let rank = |kind: Option<CaseKind>| kind.and_then(|k| RANKED.iter().position(|r| *r == k));
    if case.outcome_kind != "error"
        && rank(pin) > rank(case.pin_kind())
        && let Some(label) = pin.and_then(CaseKind::pin_label)
    {
        label.clone_into(&mut case.outcome_kind);
        case.outcome_summary = describe_flow_case(fc);
    }
}

fn leg_cells(
    verdicts: &BTreeMap<String, LegVerdict>,
    selected: &[CompareLeg],
    disabled: &NotRunReason,
    output: impl Fn(&str, &LegVerdict) -> Option<String>,
) -> BTreeMap<String, LegCell> {
    CompareLeg::CANONICAL
        .into_iter()
        .chain(
            selected
                .iter()
                .copied()
                .filter(|l| *l == CompareLeg::Tooling),
        )
        .map(|leg| {
            let name = leg.as_str();
            let cell = if let Some(v) = verdicts.get(name) {
                LegCell::from_verdict(v, output(name, v))
            } else if selected.contains(&leg) {
                LegCell {
                    status: LegCellStatus::Error,
                    output: None,
                    detail: Some("missing vector result".into()),
                }
            } else {
                LegCell::from_verdict(
                    &LegVerdict::NotRun {
                        reason: disabled.clone(),
                    },
                    None,
                )
            };
            (name.to_owned(), cell)
        })
        .collect()
}

fn subject_rows(
    cases: &[CaseAuditEntry],
    selected: &[CompareLeg],
    disabled: &NotRunReason,
    projection: &str,
    oracle: Option<&str>,
    static_refusals: &BTreeMap<String, Vec<String>>,
) -> Vec<SubjectRow> {
    let static_ids: BTreeSet<_> = static_refusals.values().flatten().collect();
    let tooling = cases.iter().any(|c| {
        c.legs.get("tooling").is_some_and(|v| {
            !matches!(
                v.status,
                LegCellStatus::NotApplicable | LegCellStatus::NotRun
            )
        })
    });
    CompareLeg::CANONICAL
        .into_iter()
        .map(Some)
        .chain(oracle.map(|_| None))
        .chain(tooling.then_some(Some(CompareLeg::Tooling)))
        .map(|leg| {
            let name = leg.map(CompareLeg::as_str).or(oracle).unwrap_or_default();
            let reason = leg.and_then(|l| {
                if selected.contains(&l) {
                    unavailable_reason(l)
                } else {
                    Some(disabled.clone())
                }
            });
            let mut row = SubjectRow {
                name: name.to_owned(),
                leg: leg.map(|l| l.as_str().to_owned()),
                run_status: reason.map_or(LegRunStatus::Ran, LegRunStatus::NotRun),
                kind: match leg {
                    None => "oracle",
                    Some(CompareLeg::CoreEval) => "specification",
                    _ => "implementation",
                }
                .to_owned(),
                projection: projection.to_owned(),
                ..SubjectRow::default()
            };
            for case in cases {
                let cell = &case.legs[name];
                if cell.status == LegCellStatus::NotRun {
                    continue;
                }
                if cell.status == LegCellStatus::NotApplicable {
                    row.outside_domain += 1;
                    continue;
                }
                if static_ids.contains(&case.id)
                    || cell.status == LegCellStatus::StaticRefusalAgree
                {
                    row.static_refusal_domain += 1;
                } else {
                    row.runtime_domain += 1;
                }
                if cell.status != LegCellStatus::SoundnessFault
                    && case.pin_kind() == Some(CaseKind::Waived)
                {
                    row.waived += 1;
                    continue;
                }
                match cell.status {
                    LegCellStatus::Agree => row.runtime_holds += 1,
                    LegCellStatus::StaticRefusalAgree => row.static_refusal_holds += 1,
                    LegCellStatus::Gap => row.gaps += 1,
                    LegCellStatus::Disagree
                    | LegCellStatus::Error
                    | LegCellStatus::SoundnessFault => row.does_not_hold += 1,
                    LegCellStatus::Incomplete => {
                        row.inconclusive += 1;
                        if let Some(detail) = &cell.detail {
                            *row.blockers.entry(detail.clone()).or_default() += 1;
                        }
                    }
                    LegCellStatus::NotApplicable | LegCellStatus::NotRun => {}
                }
            }
            if row.runtime_domain + row.static_refusal_domain == 0
                && matches!(row.run_status, LegRunStatus::Ran)
            {
                row.run_status = LegRunStatus::NotRun(NotRunReason::NoCases);
            }
            row
        })
        .collect()
}

fn self_test_batches(
    core: &crate::lang::core_ir::CoreProgram,
    legs: &[CompareLeg],
    hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
    timeout: std::time::Duration,
    cache: &Outcomes<'_>,
) -> Result<BTreeMap<CompareLeg, Vec<CanonicalOutcome>>, LangError> {
    if core.tests.is_empty() {
        return Ok(BTreeMap::new());
    }
    let tests: Vec<_> = core.tests.iter().collect();
    let digest = crate::lang::flow::resolved_batch_digest(core, &tests);
    let hooks_digest = crate::lang::cache::compute_hooks_digest(hooks);
    let jobs = if hooks.is_empty() { legs.len() } else { 1 };
    crate::lang::compare::ordered_workers(legs.len(), jobs, |i| {
        let leg = legs[i];
        let label = format!("tests.{}", leg.as_str());
        let _timer = crate::lang::Profile::start(&label);
        let results = cache.batch(
            OutcomeBatchKey::SelfTests(SelfTestOutcomeKey {
                leg,
                base_digest: &core.semantic_digest,
                resolved_digest: digest,
                hooks_digest: &hooks_digest,
                timeout_secs: timeout.as_secs(),
                budget: crate::lang::compare::KORE_LEAN_BUDGET,
            }),
            tests.len(),
            || evaluate_batch_with_timeout(leg, core, &tests, hooks, timeout),
        )?;
        if results.len() != tests.len() {
            return Err(LangError::Backend {
                backend: "spec-self-tests",
                detail: format!("{} batch length mismatch", leg.as_str()),
            });
        }
        Ok((leg, results))
    })
    .into_iter()
    .collect()
}

/// Whether `outcome` is a passing self-test result.
///
/// Self-tests may finish with any observation (`unit` after `assert`, or a canonical tuple), so
/// `bool(false)` is the only finished value that states a failure.
fn self_test_passes(outcome: &CanonicalOutcome) -> bool {
    matches!(outcome, CanonicalOutcome::Finished { value } if value != "bool(false)")
}

/// Judges one self-test leg: agreement with `reference` holds only for a passing outcome, and
/// a leg that ran out of budget is incomplete even when `reference` exhausted the same budget.
fn judge_self_test(
    leg: CompareLeg,
    reference: &CanonicalOutcome,
    actual: &CanonicalOutcome,
) -> LegVerdict {
    if reference.soundness_fault().is_none()
        && let CanonicalOutcome::Incomplete { reason } = actual
    {
        return LegVerdict::Incomplete {
            reason: reason.clone(),
        };
    }
    match judge_leg(leg, reference, actual) {
        LegVerdict::Agree | LegVerdict::StaticRefusalAgree if !self_test_passes(actual) => {
            LegVerdict::Disagree {
                expected: CanonicalOutcome::Finished {
                    value: "bool(true)".to_owned(),
                },
                actual: actual.clone(),
            }
        }
        verdict => verdict,
    }
}

fn self_test_legs_for_plan(opts: &AuditOptions, eff: &[CompareLeg]) -> Vec<CompareLeg> {
    if opts.legs_source == super::LegsSource::Default {
        CompareLeg::CANONICAL.to_vec()
    } else {
        let mut legs = eff.to_vec();
        if !legs.contains(&CompareLeg::CoreEval) {
            legs.insert(0, CompareLeg::CoreEval);
        }
        legs
    }
}

fn spec_self_tests(
    prepared: &PreparedDriver<'_>,
    selected: &[CompareLeg],
    disabled: &NotRunReason,
    ledger: &ReviewLedger,
    root: Option<&Path>,
) -> Result<Vec<CaseAuditEntry>, LangError> {
    let PreparedDriver {
        manifest,
        loaded,
        base_core,
        cache,
    } = prepared;
    let timeout = kore_lean_timeout(
        manifest
            .object_kore_lean_timeout_secs()
            .unwrap_or(KORE_LEAN_TIMEOUT_SECS),
    );
    let outcomes = self_test_batches(
        base_core,
        selected,
        &loaded.wasm_hooks,
        timeout,
        cache,
    )?;
    Ok(base_core
        .tests
        .iter()
        .zip(loaded.self_test_sources())
        .enumerate()
        .map(|(idx, (test, (id, path, source)))| {
            let reference = &outcomes[&CompareLeg::CoreEval][idx];
            let (outcome_kind, outcome_summary) = describe_canonical_outcome(reference);
            let legs: BTreeMap<_, _> = CompareLeg::CANONICAL
                .into_iter()
                .map(|leg| {
                    let cell = if let Some(batch) = outcomes.get(&leg) {
                        let out = &batch[idx];
                        let verdict = judge_self_test(leg, reference, out);
                        let output = describe_canonical_outcome(out).1;
                        LegCell::from_verdict(&verdict, Some(output))
                    } else {
                        LegCell::from_verdict(
                            &LegVerdict::NotRun {
                                reason: disabled.clone(),
                            },
                            None,
                        )
                    };
                    (leg.as_str().to_owned(), cell)
                })
                .collect();
            CaseAuditEntry {
                review: reconcile_case(&id, &path, &source, ledger, root),
                id,
                path: rel_display(&path, root),
                group_key: "spec-self-tests".to_owned(),
                group_label: "Specification self-tests".to_owned(),
                description: test.name.clone(),
                outcome_kind,
                outcome_summary,
                parity_ok: !legs.values().any(LegCell::failed),
                legs,
                mutants_killed: Vec::new(),
                mutants_survived: Vec::new(),
                rule_hits: BTreeMap::new(),
                source,
            }
        })
        .collect())
}

/// Cases that may witness a declared obligation.
fn witness_case_ids(cases: &[CaseAuditEntry]) -> BTreeSet<&str> {
    cases
        .iter()
        .filter(|c| c.is_credit_eligible())
        .map(|c| c.id.as_str())
        .collect()
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "evaluates classic + query + fmt_pattern obligations and records structured witness case IDs"
)]
pub(super) fn evaluate_obligations_extended(
    specs: &[ObligationSpec],
    cases: &[CaseAuditEntry],
    static_refusals: &BTreeMap<String, Vec<String>>,
    runtime_refusals: &BTreeMap<String, Vec<String>>,
    fired_rules: &BTreeSet<String>,
    per_case_rich: &BTreeMap<String, crate::lang::coverage::RichCaseCoverage>,
    fmt_pattern_hits: &BTreeMap<String, Vec<String>>,
    base_core: &crate::lang::core_ir::CoreProgram,
    wasm_hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> Vec<ObligationRow> {
    let holding_cases = witness_case_ids(cases);
    // Pre-index per-case rich obligation IDs once (O(N_cases)) so `rules = [...]` resolves
    // witness case IDs cleanly without repeated set construction.
    let per_case_oids: Vec<(&str, BTreeSet<String>, &crate::lang::coverage::RichCaseCoverage)> =
        per_case_rich
            .iter()
            .map(|(cid, rich)| (cid.as_str(), rich.hit_obligation_ids(), rich))
            .collect();

    let mut out = Vec::with_capacity(specs.len());
    for spec in specs {
        let mut matched = Vec::new();
        let mut missing = Vec::new();
        let mut soundness_faults = Vec::new();
        let mut witness_set: BTreeSet<String> = BTreeSet::new();

        if let Some(qname) = spec.query.as_deref() {
            let evaluated = super::patterns::evaluate_query_obligation(
                base_core,
                qname,
                &spec.cases,
                spec.min_hits.unwrap_or(1),
                cases,
                wasm_hooks,
            );
            for m in &evaluated.matched {
                if let Some((_, cid)) = m.split_once('@') {
                    witness_set.insert(cid.to_owned());
                }
            }
            matched.extend(evaluated.matched);
            missing.extend(evaluated.missing);
            soundness_faults = evaluated.soundness_faults;
        } else {
            for cid in &spec.cases {
                if holding_cases.contains(cid.as_str()) {
                    matched.push(format!("case:{cid}"));
                    witness_set.insert(cid.clone());
                } else {
                    missing.push(format!("case:{cid}"));
                }
            }
        }
        if let Some(fp_id) = spec.fmt_pattern.as_deref() {
            let min_req = spec.min_hits.unwrap_or(1).max(1);
            let hits = fmt_pattern_hits.get(fp_id).cloned().unwrap_or_default();
            if hits.len() >= min_req {
                for cid in hits {
                    matched.push(format!("fmt_pattern:{fp_id}@{cid}"));
                    witness_set.insert(cid);
                }
            } else {
                missing.push(format!(
                    "fmt_pattern:{fp_id} ({}/{min_req} hits)",
                    hits.len()
                ));
            }
        }
        for code in &spec.refusals {
            let mut witnesses = static_refusals
                .get(code)
                .into_iter()
                .chain(runtime_refusals.get(code))
                .flatten()
                .peekable();
            if let Some(first) = witnesses.peek() {
                matched.push(format!("refusal:{code} ({first})"));
                witness_set.extend(witnesses.cloned());
            } else {
                missing.push(format!("refusal:{code}"));
            }
        }
        for rule in &spec.rules {
            if fired_rules.contains(rule) {
                matched.push(format!("rule:{rule}"));
                for (cid, oids, rich) in &per_case_oids {
                    let hit = oids.contains(rule)
                        || rich.rule_fired.get(rule).copied().unwrap_or(0) > 0
                        || rich.fn_hits.get(rule).copied().unwrap_or(0) > 0
                        || rule.strip_prefix("grammar::").is_some_and(|g| {
                            rich.grammar_parse_hits.get(g).copied().unwrap_or(0) > 0
                                || rich.grammar_unparse_hits.get(g).copied().unwrap_or(0) > 0
                        });
                    if hit {
                        witness_set.insert((*cid).to_owned());
                    }
                }
                for c in cases {
                    if holding_cases.contains(c.id.as_str())
                        && c.rule_hits.get(rule).copied().unwrap_or(0) > 0
                    {
                        witness_set.insert(c.id.clone());
                    }
                }
            } else {
                missing.push(format!("rule:{rule}"));
            }
        }
        let reached = missing.is_empty() && !matched.is_empty() && soundness_faults.is_empty();
        if matched.is_empty() && missing.is_empty() {
            missing.push("no criteria declared".to_owned());
        }
        let pin_all_witnesses = (spec.query.is_some() && !spec.cases.is_empty())
            || spec.min_hits.unwrap_or(1) > 1;
        out.push(ObligationRow {
            id: spec.id.clone(),
            category: spec.category.clone(),
            description: spec.description.clone(),
            reached,
            matched,
            missing,
            soundness_faults,
            witness_cases: witness_set.into_iter().collect(),
            pin_all_witnesses,
            found_by: spec.found_by.clone(),
            rationale: spec.rationale.clone(),
        });
    }
    out
}

pub(super) fn evaluate_obligations(
    specs: &[ObligationSpec],
    cases: &[CaseAuditEntry],
    static_refusals: &BTreeMap<String, Vec<String>>,
    runtime_refusals: &BTreeMap<String, Vec<String>>,
    fired_rules: &BTreeSet<String>,
) -> Vec<ObligationRow> {
    let holding_cases = witness_case_ids(cases);
    let mut out = Vec::with_capacity(specs.len());
    for spec in specs {
        let mut matched = Vec::new();
        let mut missing = Vec::new();
        let mut witness_set: BTreeSet<String> = BTreeSet::new();
        for cid in &spec.cases {
            if holding_cases.contains(cid.as_str()) {
                matched.push(format!("case:{cid}"));
                witness_set.insert(cid.clone());
            } else {
                missing.push(format!("case:{cid}"));
            }
        }
        for code in &spec.refusals {
            let mut witnesses = static_refusals
                .get(code)
                .into_iter()
                .chain(runtime_refusals.get(code))
                .flatten()
                .peekable();
            if let Some(first) = witnesses.peek() {
                matched.push(format!("refusal:{code} ({first})"));
                witness_set.extend(witnesses.cloned());
            } else {
                missing.push(format!("refusal:{code}"));
            }
        }
        for rule in &spec.rules {
            if fired_rules.contains(rule) {
                matched.push(format!("rule:{rule}"));
                for c in cases {
                    if holding_cases.contains(c.id.as_str())
                        && c.rule_hits.get(rule).copied().unwrap_or(0) > 0
                    {
                        witness_set.insert(c.id.clone());
                    }
                }
            } else {
                missing.push(format!("rule:{rule}"));
            }
        }
        let reached = missing.is_empty() && !matched.is_empty();
        if matched.is_empty() && missing.is_empty() {
            missing.push("no criteria declared".to_owned());
        }
        let pin_all_witnesses = spec.min_hits.unwrap_or(1) > 1;
        out.push(ObligationRow {
            id: spec.id.clone(),
            category: spec.category.clone(),
            description: spec.description.clone(),
            reached,
            matched,
            missing,
            soundness_faults: Vec::new(),
            witness_cases: witness_set.into_iter().collect(),
            pin_all_witnesses,
            found_by: spec.found_by.clone(),
            rationale: spec.rationale.clone(),
        });
    }
    out
}

pub(super) fn classify_case_group(
    id: &str,
    abs_path: &Path,
    flow_meta: &FlowAuditMetadata,
) -> (String, String) {
    for g in &flow_meta.group {
        if g.cases.iter().any(|c| c == id)
            || g.prefixes.iter().any(|p| id.starts_with(p))
            || g.contains.iter().any(|s| id.contains(s))
        {
            return (g.key.clone(), g.label.clone());
        }
    }
    let folder = abs_path
        .parent()
        .and_then(|p| p.file_name())
        .and_then(|s| s.to_str())
        .unwrap_or("cases");
    (folder.to_owned(), folder.to_owned())
}

pub(super) fn describe_canonical_outcome(outcome: &CanonicalOutcome) -> (String, String) {
    match outcome {
        CanonicalOutcome::Finished { value } => ("finished".to_owned(), value.clone()),
        CanonicalOutcome::Refused { code, phase } => {
            let p = match phase {
                RefusalPhase::Static => "static",
                RefusalPhase::Runtime => "runtime",
            };
            (format!("refused:{code}"), format!("refused({p}): {code}"))
        }
        CanonicalOutcome::Error { message } => ("error".to_owned(), format!("error: {message}")),
        CanonicalOutcome::Incomplete { reason } => {
            ("incomplete".to_owned(), format!("incomplete: {reason}"))
        }
        CanonicalOutcome::SoundnessFault { reason } => {
            (super::SOUNDNESS_FAULT.to_owned(), format!("soundness fault: {reason}"))
        }
        CanonicalOutcome::NotRun { reason } => ("not-run".to_owned(), reason.to_string()),
        CanonicalOutcome::NotApplicable => ("n/a".to_owned(), "n/a".to_owned()),
    }
}

pub(super) fn describe_flow_case(fc: &KayoFlowCaseReport) -> String {
    if let Some(detail) = &fc.detail {
        return detail.clone();
    }
    if let Some(o) = &fc.oracle {
        return format!("oracle={o}");
    }
    CompareLeg::CANONICAL
        .into_iter()
        .find_map(|leg| {
            let name = leg.as_str();
            fc.legs
                .get(name)
                .filter(|_| {
                    matches!(
                        fc.leg_verdicts.get(name),
                        Some(LegVerdict::Agree | LegVerdict::StaticRefusalAgree)
                    )
                })
                .map(|value| format!("{name}={value}"))
        })
        .unwrap_or_else(|| "No execution result".to_owned())
}

pub(super) fn extract_first_comment(src: &str) -> String {
    src.lines()
        .next()
        .unwrap_or("")
        .trim_start_matches('/')
        .trim_start_matches(';')
        .trim_start_matches('#')
        .trim()
        .to_owned()
}

pub(super) fn rel_display(path: &Path, repo_root: Option<&Path>) -> String {
    if let Some(root) = repo_root {
        let canon_root = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
        let canon_p = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        if let Ok(rel) = canon_p.strip_prefix(&canon_root) {
            return rel.to_string_lossy().replace('\\', "/");
        }
    }
    path.to_string_lossy().replace('\\', "/")
}

/// Parses canonical `grammar-obligations` gap IDs produced by `finalize.rs`:
/// - `"<scope>::grammar::<GName>::<Label>"` -> `Some((GName, Label))`
/// - `"grammar::<GName>::<Label>"` -> `Some((GName, Label))`
/// - `"<GName>::<Label>"` -> `Some((GName, Label))`
fn parse_grammar_obligation_id(id: &str) -> Option<(&str, &str)> {
    let tail = if let Some((_, after)) = id.split_once("::grammar::") {
        after
    } else if let Some(after) = id.strip_prefix("grammar::") {
        after
    } else {
        id
    };
    tail.split_once("::")
}

/// Parses canonical `syntax_path::` obligation IDs produced by `coverage.rs`:
/// `"syntax_path::G::Parent->G::Child"` (or with spaces around `->`) ->
/// `Some((parent_full, child_full, child_short))`.
fn parse_syntax_path_id(id: &str) -> Option<(&str, &str, &str)> {
    let body = id.strip_prefix("syntax_path::")?;
    let (parent_key, child_key) = body
        .split_once(" -> ")
        .or_else(|| body.split_once("->"))?;
    let c_short = child_key
        .split_once("::")
        .map_or(child_key, |(_, rest)| rest);
    Some((parent_key, child_key, c_short))
}

#[cfg(test)]
mod tests {
    use super::super::PhaseClock;
    use super::super::review::{CaseReviewInfo, CaseReviewStatus};
    use super::*;
    use std::fmt::Write as _;

    fn graded_row(parity_ok: bool) -> CaseAuditEntry {
        CaseAuditEntry {
            id: "c".to_owned(),
            path: "c.kayo".to_owned(),
            group_key: "corpus".to_owned(),
            group_label: "Corpus".to_owned(),
            description: String::new(),
            outcome_kind: "finished".to_owned(),
            outcome_summary: "1".to_owned(),
            legs: BTreeMap::new(),
            parity_ok,
            mutants_killed: Vec::new(),
            mutants_survived: Vec::new(),
            rule_hits: BTreeMap::new(),
            review: CaseReviewInfo {
                blake3: String::new(),
                short_hash: String::new(),
                status: CaseReviewStatus::Approved,
                approved_commit: None,
                reviewer: None,
                reason: None,
                added_lines: 0,
                removed_lines: 0,
                diff: None,
                outcome_drifted: false,
            },
            source: String::new(),
        }
    }

    #[test]
    fn grammar_parity_without_a_probe_is_reported_as_inconclusive() {
        let empty = GrammarFuzzSummary {
            skipped: vec!["grammar `G` not probed: scanner-backed".to_owned()],
            ..GrammarFuzzSummary::default()
        };
        let axis = grammar_parity_axis(&empty);
        assert_eq!((axis.passed, axis.failed, axis.uncovered), (0, 0, 1));
        assert_eq!(axis.status, super::super::AxisStatus::Warn);
        assert!(axis.label.contains("inconclusive"), "{}", axis.label);
        let text = grammar_parity_not_graded(&empty).expect("not graded");
        assert!(text.contains("0 of 0") && text.contains("scanner-backed"), "{text}");
    }

    #[test]
    fn grammar_parity_reports_the_finished_rate_and_skipped_probes() {
        let mut summary = GrammarFuzzSummary {
            total_probes: 8,
            passed: 6,
            finished_probes: 4,
            skipped_probes: 2,
            grammars_checked: vec!["G".to_owned()],
            ..GrammarFuzzSummary::default()
        };
        let axis = grammar_parity_axis(&summary);
        assert_eq!((axis.passed, axis.uncovered, axis.total), (6, 2, 8));
        assert_eq!(axis.label, "Grammar Cross-Leg Parity (G; finished 50.0%; 2 skipped)");
        assert!(grammar_parity_not_graded(&summary).is_some());

        summary.passed = 8;
        summary.skipped_probes = 0;
        assert_eq!(grammar_parity_axis(&summary).status, super::super::AxisStatus::Pass);
        assert_eq!(grammar_parity_not_graded(&summary), None);
    }

    #[test]
    fn an_audit_whose_grammars_have_no_probe_reports_the_parity_axis() {
        let dir = tempfile::tempdir().expect("tempdir");
        let write = |name: &str, text: &str| {
            std::fs::write(dir.path().join(name), text).expect("write");
        };
        write(
            "spec.kayo",
            "tokens L { Num : Int = \"[0-9]+\", }\nenum E { Lit(Int) }\n\
             grammar G : L <-> E { E { n:Num <-> E::Lit(n) where { requires true; }; } }\n\
             fn run(s: Str) -> Str { s }\ntest t { run(\"1\") == \"1\" }\n",
        );
        write("a.txt", "1");
        write(
            "hillclimb.toml",
            "[spec]\nentry = \"spec.kayo\"\ndriver = \"source\"\neval = \"run\"\n\
             [[case]]\nid = \"a\"\nfile = \"a.txt\"\nexpect = \"ok:1\"\n",
        );
        let opts = AuditOptions {
            legs: vec![CompareLeg::CoreEval, CompareLeg::Native],
            legs_source: super::super::LegsSource::Cli,
            run_mutations: false,
            run_prove: false,
            ..AuditOptions::default()
        };
        let report =
            super::super::run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit");
        let axis = report.axes.iter().find(|a| a.key == "grammar-gen-parity").expect("axis");
        assert_eq!((axis.passed, axis.uncovered), (0, 1), "{axis:?}");
        assert!(report.gaps.iter().any(|g| g.id == "grammar-parity-not-graded"));
    }

    #[test]
    fn audit_transforms_use_the_shared_checker_on_the_entry_module() {
        let dir = tempfile::tempdir().expect("tempdir");
        let entry = dir.path().join("main.kayo");
        std::fs::write(dir.path().join("lib.kayo"), "pub fn inc(x: Int) -> Int { x + 1 }\n")
            .expect("write");
        let main = "import lib::{inc};\nfn two() -> Int { inc(1) }\ntest t { two() }\n";
        std::fs::write(&entry, main).expect("write");
        for path in [dir.path(), entry.as_path()] {
            assert_eq!(check_entry_transforms(path).expect("spec"), Vec::<String>::new());
        }
        std::fs::write(&entry, main.replace("test t", "fn __kayo_transform_probe() -> Int { 1 }\ntest t"))
            .expect("write");
        let core = load_and_elaborate_with_overrides(&entry, &BTreeMap::new()).expect("spec").1;
        let summary = audit_core_transforms(&core, 0, &entry, dir.path(), false, false, &[], None);
        assert!(
            summary.failures.iter().any(|f| f.starts_with("source-transform: IndependentFn:")),
            "{:?}",
            summary.failures
        );
        assert_eq!(summary.checks_total - summary.checks_passed, 1, "{:?}", summary.failures);
    }

    #[test]
    fn corpus_load_errors_are_tool_errors_but_refusals_are_graded() {
        let span = crate::lang::span::Span::default();
        assert_eq!(load_error_kind(&LangError::refusal("code", span, "m")), None);
        let parse = LangError::parse(span, "m");
        assert!(matches!(load_error_kind(&parse), Some(ToolErrorKind::Parse(_))));
        let io = LangError::Io {
            context: "c".to_owned(),
            detail: "d".to_owned(),
        };
        assert!(matches!(load_error_kind(&io), Some(ToolErrorKind::Io(_))));
        let backend = LangError::Backend {
            backend: "b",
            detail: "d".to_owned(),
        };
        assert!(matches!(load_error_kind(&backend), Some(ToolErrorKind::Crash(_))));
    }

    #[test]
    fn corpus_case_evidence_is_fail_closed() {
        let failure = Some(ToolErrorKind::Parse("bad".to_owned()));
        assert_eq!(
            case_evidence(failure, &[graded_row(true)]).verdict(),
            kayo_verify::VerdictKind::ToolError
        );
        assert_eq!(case_evidence(None, &[]).verdict(), kayo_verify::VerdictKind::Waived);
        assert_eq!(
            case_evidence(None, &[graded_row(true), graded_row(true)]).verdict(),
            kayo_verify::VerdictKind::Pass
        );
        assert_eq!(
            case_evidence(None, &[graded_row(true), graded_row(false)]).verdict(),
            kayo_verify::VerdictKind::Fail
        );
    }

    #[test]
    fn unrecorded_and_errored_corpus_cases_fail_the_gate() {
        let mut ledger: ObligationLedger<Determination> = ObligationLedger::new();
        for id in ["ok", "bad-parse", "silent", "failing"] {
            assert!(ledger.declare(id));
        }
        ledger.record("ok", Evidence::Ran(Determination::Holds)).expect("record");
        ledger
            .record("bad-parse", Evidence::ToolError(ToolErrorKind::Parse("x".to_owned())))
            .expect("record");
        ledger.record("failing", Evidence::Ran(Determination::DoesNotHold)).expect("record");
        let failures = corpus_ledger_failures(&ledger.seal(), vec!["misuse".to_owned()]);
        assert_eq!(failures.len(), 3, "{failures:?}");
        assert_eq!(failures[0], "misuse");
        assert!(failures.iter().any(|f| f.contains("`bad-parse`")));
        assert!(failures.iter().any(|f| f.contains("`silent`")));
        assert!(!failures.iter().any(|f| f.contains("`ok`") || f.contains("`failing`")));
    }

    #[test]
    fn spec_sources_propagate_read_errors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let missing = dir.path().join("missing");
        assert!(matches!(
            read_spec_kayo_files(&missing),
            Err(LangError::Io { .. })
        ));
        assert!(spec_kayo_sources(&missing).is_err());
        std::fs::write(dir.path().join("a.kayo"), "test t { 1 }").expect("write");
        std::fs::write(dir.path().join("empty.kayo"), "  ").expect("write");
        std::fs::write(dir.path().join("notes.txt"), "x").expect("write");
        std::fs::create_dir(dir.path().join("dir.kayo")).expect("mkdir");
        assert!(
            read_spec_kayo_files(dir.path()).is_err(),
            "an unreadable `.kayo` entry must not be skipped"
        );
        std::fs::remove_dir(dir.path().join("dir.kayo")).expect("rmdir");
        let sources = spec_kayo_sources(dir.path()).expect("sources");
        assert_eq!(sources.len(), 1);
        assert_eq!(sources[0].0, "spec:a.kayo");
    }

    #[test]
    fn observed_refusals_keep_the_phase_of_their_leg() {
        let refused = |phase| ProjectedOutcome::Refused {
            code: "x".to_owned(),
            phase,
        };
        let mut fc: KayoFlowCaseReport = serde_json::from_value(serde_json::json!({
            "id": "c",
            "holds": true,
            "waived": false,
            "legs": { "core-eval": "refused:x" },
        }))
        .expect("report");
        let stat = refused(Some(RefusalPhase::Static));
        fc.outcomes.insert("core-eval".to_owned(), stat.clone());
        assert_eq!(observed_outcome(&fc, "refused:x", None), stat);

        fc.oracle = Some("refused:x".to_owned());
        assert_eq!(observed_outcome(&fc, "refused:x", None), refused(None));
        let runtime = Some(RefusalPhase::Runtime);
        assert_eq!(observed_outcome(&fc, "refused:x", runtime), refused(runtime));
    }

    #[test]
    fn refusal_obligations_use_clean_codes_for_both_phases() {
        let mut statics = BTreeMap::new();
        let mut runtimes = BTreeMap::new();
        record_refusal(
            &ProjectedOutcome::from_text("refused:static:code").or_phase(None),
            "a",
            &mut statics,
            &mut runtimes,
        );
        record_refusal(
            &ProjectedOutcome::from_text("refused:runtime:code").or_phase(Some(RefusalPhase::Static)),
            "b",
            &mut statics,
            &mut runtimes,
        );
        record_refusal(
            &ProjectedOutcome::from_text("refused:legacy:detail").or_phase(Some(RefusalPhase::Static)),
            "c",
            &mut statics,
            &mut runtimes,
        );
        assert_eq!(statics["code"], ["a"]);
        assert_eq!(runtimes["code"], ["b"]);
        assert_eq!(statics["legacy:detail"], ["c"]);
        let spec: ObligationSpec = toml::from_str(
            r#"id="o"
category="refusals"
refusals=["code"]"#,
        )
        .expect("obligation");
        let rows = evaluate_obligations_extended(
            &[spec],
            &[],
            &statics,
            &runtimes,
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &crate::lang::elaborate_spec("test t { 1 }").expect("core"),
            &BTreeMap::new(),
        );
        assert!(rows[0].reached);
        assert_eq!(rows[0].witness_cases, ["a", "b"]);
    }

    #[test]
    fn self_test_cache_tracks_order_bodies_observer_closure_and_timeout() {
        use std::sync::atomic::Ordering::Relaxed;
        let store = crate::lang::cache::MemoryCache::new();
        let cache = Outcomes::new(Some(&store));
        let run = |source: &str, seconds, cache: &Outcomes<'_>| {
            let core = crate::lang::elaborate_spec(source).expect("spec");
            self_test_batches(
                &core,
                &[CompareLeg::CoreEval],
                &BTreeMap::new(),
                std::time::Duration::from_secs(seconds),
                cache,
            )
            .expect("batch")
            .remove(&CompareLeg::CoreEval)
            .expect("core")
        };
        let source = "fn f() -> Int { 1 }
            query inner() -> Bool { true }
            law bridge: inner();
            query outer() -> Bool { bridge() }
            test a { if outer() { f() } else { 2 } } test b { 3 }";
        let cold = run(source, 30, &cache);
        assert_eq!(cold, run(source, 30, &cache));
        assert_eq!(
            (cache.hits.load(Relaxed), cache.misses.load(Relaxed)),
            (1, 1)
        );
        for changed in [
            source.replace("{ 3 }", "{ 4 }"),
            source.replace("true", "false"),
            source.replace("{ 1 }", "{ 5 }"),
        ] {
            assert_ne!(cold, run(&changed, 30, &cache));
        }
        let reordered = format!(
            "test b {{ 3 }} {}",
            source.trim_end_matches(" test b { 3 }")
        );
        assert_eq!(
            run(&reordered, 30, &cache),
            [cold[1].clone(), cold[0].clone()]
        );
        assert_eq!(cold, run(source, 31, &cache));
        assert_eq!(
            (cache.hits.load(Relaxed), cache.misses.load(Relaxed)),
            (1, 6)
        );
        let disabled = Outcomes::default();
        assert_eq!(cold, run(source, 30, &disabled));
        assert_eq!(
            (disabled.hits.load(Relaxed), disabled.misses.load(Relaxed)),
            (0, 0)
        );
    }

    #[test]
    fn self_test_verdict_requires_a_passing_outcome() {
        let finished = |value: &str| CanonicalOutcome::Finished {
            value: value.to_owned(),
        };
        let refused = |phase| CanonicalOutcome::Refused {
            code: "assertion-failed".to_owned(),
            phase,
        };
        let same = |out: &CanonicalOutcome| judge_self_test(CompareLeg::Native, out, out);
        for value in ["bool(true)", "unit", "int(0)", "tuple(bool(false), unit)"] {
            assert_eq!(same(&finished(value)), LegVerdict::Agree, "{value}");
        }
        for out in [
            finished("bool(false)"),
            refused(RefusalPhase::Runtime),
            refused(RefusalPhase::Static),
        ] {
            let verdict = same(&out);
            assert!(
                matches!(&verdict, LegVerdict::Disagree { actual, .. } if *actual == out),
                "{verdict:?}"
            );
        }
        let incomplete = CanonicalOutcome::Incomplete {
            reason: "fuel-exhausted:1".to_owned(),
        };
        assert!(matches!(
            same(&incomplete),
            LegVerdict::Incomplete { .. }
        ));
        assert!(matches!(
            judge_self_test(
                CompareLeg::Native,
                &finished("bool(false)"),
                &finished("bool(true)")
            ),
            LegVerdict::Disagree { .. }
        ));
    }

    const PINNED_SPEC: &str = r#"
fn eval_src(s: Str) -> Str {
    if (s == "gap") { "ok:unsupported:t1" }
    else if (s == "wrong") { "ok:done(2)" }
    else if (s == "boundary") { "ok:unsupported:b1" }
    else { "ok:done(1)" }
}
"#;

    /// Audits a corpus whose cases are `(id, input, manifest lines)`.
    fn audit_pinned(settings: &str, programs: &[(&str, &str, &str)], tail: &str) -> AuditReport {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("spec.kayo"), PINNED_SPEC).expect("write spec");
        std::fs::write(
            dir.path().join("MUTATIONS.toml"),
            r#"
[[mutation]]
id = "gap-branch"
[[mutation.edit]]
file = "spec.kayo"
find = "ok:unsupported:t1"
replace = "ok:unsupported:t9"

[[mutation]]
id = "done-branch"
[[mutation.edit]]
file = "spec.kayo"
find = "ok:done(1)"
replace = "ok:done(9)"
"#,
        )
        .expect("write mutations");
        let mut manifest = format!(
            r#"
[spec]
entry = "spec.kayo"
driver = "source"
eval = "eval_src"

[[subject]]
kind = "core-eval"

[[subject]]
kind = "native"

[hillclimb]
{settings}

[[end]]
class = "incomplete"
prefix = "ok:unsupported:"
incomplete = true
"#
        );
        for (id, input, lines) in programs {
            std::fs::write(dir.path().join(format!("{id}.txt")), input).expect("write case");
            writeln!(
                manifest,
                "\n[[case]]\nid = \"{id}\"\nfile = \"{id}.txt\"\n{lines}"
            )
            .expect("write to string");
        }
        manifest.push_str(tail);
        std::fs::write(dir.path().join("hillclimb.toml"), manifest).expect("write manifest");
        let opts = AuditOptions {
            legs: vec![CompareLeg::CoreEval, CompareLeg::Native],
            mutation_cap: 0,
            run_prove: false,
            run_fuzz: false,
            ..AuditOptions::default()
        };
        super::super::run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit")
    }

    /// Gate failures other than the transform self-check and the disabled fuzzer, which do not
    /// depend on case grades.
    fn case_gate_failures(report: &AuditReport) -> Vec<&str> {
        report
            .gate_failures
            .iter()
            .map(String::as_str)
            .filter(|f| {
                !f.contains("__isolated_rule_probe")
                    && !f.contains("--no-fuzz")
                    && !f.starts_with("Curated mutations (MUTATIONS.toml):")
            })
            .collect()
    }

    fn kind_of(report: &AuditReport, id: &str) -> CaseKind {
        report
            .cases
            .iter()
            .find(|c| c.id == id)
            .expect("case")
            .determination_kind()
    }

    const DONE: (&str, &str, &str) = ("done", "done", r#"expect = "ok:done(1)""#);
    const BOUNDARY: (&str, &str, &str) =
        ("boundary", "boundary", r#"expect = "ok:unsupported:b1""#);
    const GAP_LINES: &str = "expect = \"ok:done(1)\"\ngap = \"ok:unsupported:t1\"";

    #[test]
    fn declared_gap_passes_the_gate_and_stays_visible_without_credit() {
        let refused_gap = (
            "refusal",
            "gap",
            "expect = \"refused:linear\"\ngap = \"ok:unsupported:t1\"",
        );
        let obligation = r#"
[[obligation]]
id = "refuse-linear"
category = "refusals"
refusals = ["linear"]

[[obligation]]
id = "gap-case"
category = "cases"
cases = ["gap"]
"#;
        let programs = [DONE, BOUNDARY, ("gap", "gap", GAP_LINES), refused_gap];
        let report = audit_pinned("", &programs, obligation);
        assert!(case_gate_failures(&report).is_empty(), "{:?}", report.gate_failures);
        assert_eq!(kind_of(&report, "gap"), CaseKind::Gap);
        assert_eq!(kind_of(&report, "boundary"), CaseKind::Holds);

        let checks = report.axes.iter().find(|a| a.key == "checks").expect("checks");
        assert_eq!((checks.passed, checks.gaps, checks.total), (2, 2, 4));
        let legs = report
            .axes
            .iter()
            .find(|a| a.key == "canonical-legs")
            .expect("canonical legs");
        assert_eq!(legs.failed, 0, "{:?}", report.subjects);
        for leg in ["core-eval", "native"] {
            let row = report.subjects.iter().find(|s| s.name == leg).expect("subject");
            assert_eq!((row.runtime_holds, row.gaps, row.does_not_hold), (2, 2, 0), "{row:?}");
        }
        assert!(
            report
                .gaps
                .iter()
                .any(|g| g.severity == super::super::GapSeverity::Gap && g.id == "gap")
        );
        let next = super::super::render_next_text(&report, 50);
        assert!(next.contains("[GAP] (checks) gap"), "{next}");

        assert!(!report.coverage.runtime_refusal_codes.contains_key("linear"));
        assert!(!report.coverage.static_refusal_codes.contains_key("linear"));
        assert!(report.coverage.obligations.iter().all(|o| !o.reached));
        let curated = report.curated_mutations.as_ref().expect("curated");
        assert_eq!(curated.survived, ["gap-branch"]);
        assert_eq!(curated.killed, 1);
        let minimized = report.coverage.corpus_minimization.as_ref().expect("minimization");
        assert_eq!(minimized.total_holding_cases, 2);

        let strict = audit_pinned("fail_on_gaps = true", &programs, "");
        assert!(!strict.gate_ok);
        assert!(
            case_gate_failures(&strict).iter().any(|f| f.contains("fail_on_gaps")),
            "{:?}",
            strict.gate_failures
        );
    }

    #[test]
    fn regressed_and_fixed_pins_fail_the_gate() {
        let wrong = audit_pinned("", &[DONE, ("p", "wrong", GAP_LINES)], "");
        assert_eq!(kind_of(&wrong, "p"), CaseKind::Failed);
        assert_eq!(case_gate_failures(&wrong).len(), 1, "{:?}", wrong.gate_failures);

        let other_ticket = "expect = \"ok:done(1)\"\ngap = \"ok:unsupported:t2\"";
        let ticket = audit_pinned("", &[DONE, ("p", "gap", other_ticket)], "");
        assert_eq!(kind_of(&ticket, "p"), CaseKind::Failed);

        let waived = "expect = \"ok:done(1)\"\nwaive = \"upstream\"";
        for (lines, message) in [
            (GAP_LINES, "XPass: case declared gap now matches expect — remove gap pin"),
            (waived, "XPass: waived case now matches expect — remove waive"),
        ] {
            let fixed = audit_pinned("", &[DONE, ("p", "done", lines)], "");
            assert_eq!(kind_of(&fixed, "p"), CaseKind::XPass);
            assert!(!fixed.gate_ok);
            assert_eq!(case_gate_failures(&fixed), [format!("`p`: {message}")]);
            let checks = fixed.axes.iter().find(|a| a.key == "checks").expect("checks");
            assert_eq!((checks.passed, checks.failed, checks.total), (1, 1, 2));
            assert!(fixed.gaps.iter().any(|g| g.id == "p" && g.summary.contains("XPass")));
        }

        let still_waived = audit_pinned("", &[DONE, ("p", "wrong", waived)], "");
        assert_eq!(kind_of(&still_waived, "p"), CaseKind::Waived);
        assert!(case_gate_failures(&still_waived).is_empty());
    }

    #[test]
    fn properties_fail_closed_on_pinned_members_and_ratchet_their_waiver() {
        let property = |cases: &str, waive: &str| {
            format!(
                "\n[[property]]\nname = \"same\"\nrelation = \"equivalent_outputs\"\ncases = {cases}\n{waive}\n"
            )
        };
        let waive = "waive = \"pending t1\"";
        let gaps = [DONE, ("g1", "gap", GAP_LINES), ("g2", "gap", GAP_LINES)];
        let members = r#"["g1", "g2"]"#;

        let closed = audit_pinned("", &gaps, &property(members, ""));
        assert!(!closed.properties[0].holds && !closed.properties[0].waived);
        assert!(closed.properties[0].failures[0].contains("member `g1` is Gap, not Holds"));
        assert!(!case_gate_failures(&closed).is_empty());

        let accepted = audit_pinned("", &gaps, &property(members, waive));
        assert!(accepted.properties[0].waived && !accepted.properties[0].holds);
        assert!(case_gate_failures(&accepted).is_empty(), "{:?}", accepted.gate_failures);
        let axis = accepted.axes.iter().find(|a| a.key == "properties").expect("axis");
        assert_eq!((axis.passed, axis.failed, axis.waived), (0, 0, 1));

        let waived_case = "expect = \"ok:done(1)\"\nwaive = \"upstream\"";
        let programs = [("w1", "wrong", waived_case), ("w2", "wrong", waived_case)];
        let waived = audit_pinned("", &programs, &property(r#"["w1", "w2"]"#, ""));
        assert!(waived.properties[0].failures[0].contains("member `w1` is Waived"));

        let holding = [DONE, ("d2", "done", r#"expect = "ok:done(1)""#)];
        let members = r#"["done", "d2"]"#;
        assert!(audit_pinned("", &holding, &property(members, "")).properties[0].holds);
        let stale = audit_pinned("", &holding, &property(members, waive));
        assert!(stale.properties[0].xpass && !stale.properties[0].holds);
        assert_eq!(
            case_gate_failures(&stale),
            ["Property `same`: XPass: waived property now holds — remove waive"]
        );

        let typo = audit_pinned("", &holding, &property(r#"["done", "missing"]"#, waive));
        assert!(!typo.properties[0].waived, "a waiver does not excuse an unknown case");
        assert!(!case_gate_failures(&typo).is_empty());
    }

    #[test]
    fn failing_self_tests_fail_the_gate_when_every_leg_agrees() {
        let dir = tempfile::tempdir().expect("tempdir");
        let audit = |tests: &str| {
            std::fs::write(
                dir.path().join("spec.kayo"),
                format!("fn eval_src(s: Str) -> Int {{ 1 }}\n{tests}\n"),
            )
            .expect("write spec");
            std::fs::write(dir.path().join("a.txt"), "a").expect("write case");
            std::fs::write(
                dir.path().join("hillclimb.toml"),
                r#"
[spec]
entry = "spec.kayo"
driver = "source"
eval = "eval_src"

[[case]]
id = "a"
file = "a.txt"
expect = "ok:int(1)"
"#,
            )
            .expect("write manifest");
            let opts = AuditOptions {
                legs: vec![CompareLeg::CoreEval],
                run_mutations: false,
                run_prove: false,
                run_fuzz: false,
                ..AuditOptions::default()
            };
            super::super::run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit")
        };

        let good = audit("test holds { 1 == 1 }\ntest asserts { assert(1 == 1) }");
        assert!(good.soundness_ok, "{:?}", good.soundness_failures);

        let bad = audit("test is_false { 1 == 2 }\ntest asserts { assert(1 == 2); true }");
        assert!(!bad.soundness_ok && !bad.gate_ok);
        for id in ["spec::is_false", "spec::asserts"] {
            let case = bad.cases.iter().find(|c| c.id == id).expect("self-test");
            assert!(!case.parity_ok, "{id}");
            for leg in ["core-eval", "native"] {
                let cell = &case.legs[leg];
                assert_eq!(cell.status, LegCellStatus::Disagree, "{id} {leg}: {cell:?}");
                let failure = format!("Self-test `{id}` failed on `{leg}`");
                assert!(
                    bad.gate_failures.contains(&failure),
                    "{:?}",
                    bad.gate_failures
                );
            }
        }
        assert_eq!(
            bad.cases
                .iter()
                .find(|c| c.id == "spec::is_false")
                .expect("self-test")
                .legs["native"]
                .output
                .as_deref(),
            Some("bool(false)")
        );
        let axis = bad
            .axes
            .iter()
            .find(|a| a.key == "spec-self-tests")
            .expect("self-test axis");
        assert_eq!(axis.passed, 0, "{axis:?}");
        assert!(axis.failed >= 4, "{axis:?}");
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn self_test_cache_tracks_hook_code_and_fuel() {
        use kayo_hooks::{GuestPoolConfig, WasmHookRuntime};
        use std::sync::atomic::Ordering::Relaxed;
        let core = crate::lang::elaborate_spec(
            "
            effect BusMem { fn read(addr: U16) -> U8; }
            machine Cpu [BusMem] {
                tapes { x: U8 }
                rule step() { x: a => op } where { let op = BusMem::read(0); }
            }
            test t { Cpu::init({ x: 0 }).step().last.tapes.x }
        ",
        )
        .expect("spec");
        let store = crate::lang::cache::MemoryCache::new();
        let cache = Outcomes::new(Some(&store));
        let run = |op, fuel_per_call| {
            let wat = format!(
                r#"(component
                (core module $m (func (export "read") (param i32) (result i32) i32.const {op}))
                (core instance $i (instantiate $m))
                (func $read (param "addr" u16) (result u8) (canon lift (core func $i "read")))
                (instance $bus (export "read" (func $read)))
                (export "kayo:spec/bus-mem@0.1.0" (instance $bus)))"#
            );
            let buf = wast::parser::ParseBuffer::new(&wat).expect("parse");
            let bytes = wast::parser::parse::<wast::Wat>(&buf)
                .expect("component")
                .encode()
                .expect("wasm");
            let cfg = GuestPoolConfig {
                fuel_per_call,
                ..Default::default()
            };
            let hook = WasmHookRuntime::from_wasm_bytes(&bytes, cfg).expect("hook");
            self_test_batches(
                &core,
                &[CompareLeg::CoreEval],
                &BTreeMap::from([("BusMem".into(), std::sync::Arc::new(hook))]),
                std::time::Duration::from_secs(30),
                &cache,
            )
            .expect("batch")
        };
        let cold = run(1, 1000);
        assert_eq!(cold, run(1, 1000));
        assert_ne!(cold, run(2, 1000));
        assert_eq!(cold, run(1, 2000));
        for _ in 0..2 {
            let exhausted = run(1, 1);
            assert!(
                matches!(
                    exhausted[&CompareLeg::CoreEval].as_slice(),
                    [CanonicalOutcome::Incomplete { .. }]
                ),
                "{exhausted:?}"
            );
        }
        assert_eq!(
            (cache.hits.load(Relaxed), cache.misses.load(Relaxed)),
            (1, 5)
        );
    }

    #[test]
    fn self_test_cache_rejects_entire_transient_batches() {
        let store = crate::lang::cache::MemoryCache::new();
        let cache = Outcomes::new(Some(&store));
        for transient in [
            CanonicalOutcome::Incomplete {
                reason: "timeout".into(),
            },
            CanonicalOutcome::Error {
                message: "error".into(),
            },
            CanonicalOutcome::NotRun {
                reason: NotRunReason::DisabledByCli,
            },
            CanonicalOutcome::NotApplicable,
        ] {
            let results = cache
                .batch(
                    OutcomeBatchKey::SelfTests(SelfTestOutcomeKey {
                        leg: CompareLeg::Native,
                        base_digest: "base",
                        resolved_digest: blake3::hash(b"batch"),
                        hooks_digest: "hooks",
                        timeout_secs: 30,
                        budget: crate::lang::compare::KORE_LEAN_BUDGET,
                    }),
                    2,
                    || {
                        vec![
                            CanonicalOutcome::Finished {
                                value: "int(1)".into(),
                            },
                            transient.clone(),
                        ]
                    },
                )
                .expect("batch");
            assert_eq!(results[1], transient);
            assert_eq!(store.blob_count(), 0);
        }
    }

    #[test]
    fn lean_cache_tracks_unused_queries_in_declaration_order() {
        let compile = |queries: &str| {
            crate::lang::elaborate_spec(&format!("{queries} test t {{ 1 }}")).expect("core")
        };
        let base = compile("");
        let bad = compile(r#"query unused() -> Str { "sorry" }"#);
        assert_eq!(base.semantic_digest, bad.semantic_digest);
        assert_ne!(lean_live_digest(&base), lean_live_digest(&bad));
        let a = "query a() -> Int { 1 }";
        let b = "query b() -> Int { 2 }";
        assert_ne!(
            lean_live_digest(&compile(&format!("{a} {b}"))),
            lean_live_digest(&compile(&format!("{b} {a}")))
        );
        if !crate::lang::compare::lean_toolchain_available() {
            return;
        }
        let run = |core, cache: &Outcomes<'_>| {
            self_test_batches(
                core,
                &[CompareLeg::Lean],
                &BTreeMap::new(),
                std::time::Duration::from_secs(30),
                cache,
            )
            .expect("batch")
            .remove(&CompareLeg::Lean)
            .expect("Lean")
        };
        let store = crate::lang::cache::MemoryCache::new();
        let cache = Outcomes::new(Some(&store));
        let valid = run(&base, &cache);
        assert!(
            matches!(valid.as_slice(), [CanonicalOutcome::Finished { .. }]),
            "{valid:?}"
        );
        assert_eq!(valid, run(&base, &cache));
        let cold = run(&bad, &Outcomes::default());
        assert!(
            matches!(cold.as_slice(), [CanonicalOutcome::Error { message }] if message.contains("sorry"))
        );
        assert_eq!(cold, run(&bad, &cache));
        assert_eq!(cache.hits.load(std::sync::atomic::Ordering::Relaxed), 1);
    }

    #[test]
    fn lean_live_key_tracks_first_test_and_reachable_helpers() {
        let compile = |inner, first, second| {
            crate::lang::elaborate_spec(&format!(
                "
                query inner() -> Int {{ {inner} }}
                query outer() -> Int {{ inner() }}
                test a {{ outer() + {first} }}
                test b {{ {second} }}
            "
            ))
            .expect("core")
        };
        let base = compile(1, 2, 3);
        for changed in [compile(9, 2, 3), compile(1, 9, 3)] {
            assert_eq!(base.semantic_digest, changed.semantic_digest);
            assert_ne!(lean_live_digest(&base), lean_live_digest(&changed));
        }
        assert_eq!(lean_live_digest(&base), lean_live_digest(&compile(1, 2, 9)));
    }

    #[test]
    fn proof_worker_time_serializes_without_charging_overlap_to_the_main_thread() {
        let mut clock = PhaseClock::new();
        clock.times = serde_json::from_str(r#"{"flow_ms":90,"proofs_ms":2,"total_ms":92}"#)
            .expect("legacy phase timings");
        assert_eq!(clock.times.proof_worker_ms, 0);
        clock.record_proof_worker(std::time::Duration::from_millis(85));
        let timings = serde_json::to_value(&clock.times).expect("serialize timings");
        assert_eq!(timings["proof_worker_ms"], 85);
        assert_eq!(timings["proofs_ms"], 2);
        assert_eq!(timings["flow_ms"], 90);
        assert_eq!(timings["total_ms"], 92);
    }

    #[test]
    fn concurrent_lean_audit_requires_verified_proofs_a_manifest_and_proving() {
        use crate::lang::audit::LeanProofsRequirement::{Advisory, Verified};
        let dir = tempfile::tempdir().expect("tempdir");
        assert!(!audits_lean_concurrently(dir.path(), Verified, true));
        std::fs::write(dir.path().join("lake-manifest.json"), "{}").expect("manifest");
        assert!(audits_lean_concurrently(dir.path(), Verified, true));
        assert!(!audits_lean_concurrently(dir.path(), Verified, false), "--no-prove");
        assert!(!audits_lean_concurrently(dir.path(), Advisory, true));
    }

    #[test]
    fn no_prove_skips_the_live_lean_audit_with_and_without_a_cache() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("hillclimb.toml");
        std::fs::write(dir.path().join("main.kayo"), "fn f() -> Int { 1 } test t { f() }")
            .expect("spec");
        std::fs::write(
            &target,
            "[spec]\nentry = \"main.kayo\"\ndriver = \"kayo-tests\"\n[hillclimb]\nlean_proofs = \"verified\"\n[[case]]\nid = \"t\"\nfile = \"t\"\n",
        )
        .expect("manifest");
        let lean = dir.path().join("lean");
        std::fs::create_dir(&lean).expect("lean");
        std::fs::write(lean.join("lakefile.toml"), "name = \"p\"\n").expect("lakefile");
        std::fs::write(lean.join("lake-manifest.json"), "{}").expect("manifest");
        let opts = AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            legs_source: crate::lang::audit::LegsSource::Cli,
            run_mutations: false,
            run_prove: false,
            ..AuditOptions::default()
        };
        let store = crate::lang::cache::MemoryCache::new();
        for cache in [None, Some(&store as &dyn crate::lang::cache::ArtifactCache)] {
            let report = run_external_driver_audit(
                &target,
                &dir.path().join("REVIEW.toml"),
                &mut PhaseClock::new(),
                &ReviewLedger::default(),
                None,
                None,
                None,
                &opts,
                &crate::lang::audit::ObjectOptions {
                    cache,
                    ..Default::default()
                },
            )
            .expect("audit");
            let times = report.phase_timings_ms.as_ref();
            assert!(times.is_none_or(|t| t.proof_worker_ms == 0));
            if z3_available() {
                assert!(
                    report
                        .spec_properties
                        .iter()
                        .any(|row| row.policy == "lean_proofs"
                            && row.failures.iter().any(|f| f.contains("--no-prove"))),
                    "{:?}",
                    report.spec_properties
                );
            }
        }
    }

    #[test]
    fn extern_hook_law_cannot_bypass_gate_with_no_prove() {
        let dir = tempfile::tempdir().expect("tempdir");
        let file = dir.path().join("hook_law.kayo");
        std::fs::write(
            &file,
            "effect H {\n    fn f(x: Int) -> Int;\n    law bogus: forall x: Int . x == x + 1;\n}\ntest smoke { 1 + 1 == 2 }\n",
        )
        .expect("write hook_law.kayo");
        let opts = crate::lang::audit::AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            legs_source: crate::lang::audit::LegsSource::Cli,
            run_mutations: false,
            run_prove: false,
            gate: true,
            ..crate::lang::audit::AuditOptions::default()
        };
        let rep = crate::lang::audit::run_audit(&file, &opts).expect("run_audit corpus mode");
        assert!(
            !rep.gate_ok
                && rep
                    .gate_failures
                    .iter()
                    .any(|f| f == crate::lang::audit::plan::UNMET_PROOFS),
            "extern hook law must fail --no-prove --gate in corpus mode: {:?}",
            rep.gate_failures
        );
    }

    #[test]
    fn self_test_legs_respect_cli_legs_and_fast_without_dropping_default_canonical_legs() {
        let mut opts = crate::lang::audit::AuditOptions::default();
        assert_eq!(
            self_test_legs_for_plan(&opts, &[CompareLeg::CoreEval, CompareLeg::Native]),
            CompareLeg::CANONICAL.to_vec()
        );
        opts.legs_source = crate::lang::audit::LegsSource::Fast;
        assert_eq!(
            self_test_legs_for_plan(&opts, &[CompareLeg::CoreEval, CompareLeg::Native]),
            vec![CompareLeg::CoreEval, CompareLeg::Native]
        );
        opts.legs_source = crate::lang::audit::LegsSource::Cli;
        assert_eq!(
            self_test_legs_for_plan(&opts, &[CompareLeg::Native]),
            vec![CompareLeg::CoreEval, CompareLeg::Native]
        );
    }
}
