#![forbid(unsafe_code)]
//! Corpus-mode and spec-driven external-driver audit pipelines, flow properties, and obligations.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::finalize::finalize_audit_report;
use super::proofs::{collect_core_proofs, proof_package, run_single_core_proof};
use super::properties::Assertions;
use super::review::{ReviewLedger, reconcile_case, reconcile_case_with_outcome};
use super::{
    AuditOptions, AuditReport, CaseAuditEntry, CuratedMutationRow, CuratedMutationSummary,
    FlowAuditMetadata, FlowPropertyResult, FlowPropertySpec, LegCell, LegCellStatus, LegRunStatus,
    LegsSource, ObligationRow, ObligationSpec, ProofAuditSummary, PropertyRelation,
    RuleCoverageRow, SpecCoverageReport, SubjectRow, format_projection_label,
};
use crate::lang::LangError;
use crate::lang::check::check_and_elaborate;
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, LegVerdict, NotRunReason, RefusalPhase, compare_core_all_tests,
    compare_tests_with_timeout, evaluate_core_leg, judge_leg, lang_error_to_outcome,
    load_kayo_cases, unavailable_reason,
};
use crate::lang::core_eval::eval_test_with_shared_schema;
use crate::lang::grammar_lr::cached_lalr1_table;
use crate::lang::flow::{
    KayoFlowCaseReport, KayoFlowManifest, LoadedFlowSpec,
    collect_flow_spec_coverage_for_holds_cached, find_sibling_mutations_toml, load_mutations_toml,
    resolve_legs, resolve_spec_root_dir, run_cached,
    run_spec_ast_mutations_against_flow_with_coverage,
};
use crate::lang::hillclimb::{MutationKillReport, mutate_program};
use crate::lang::project::KayoManifest;
use crate::lang::prove::z3_available;

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "runs all corpus audit passes in one clean pipeline"
)]
pub(super) fn run_kayo_corpus_audit(
    target: &Path,
    ledger_path: &Path,
    ledger: &ReviewLedger,
    flow_meta: &FlowAuditMetadata,
    curated: Option<CuratedMutationSummary>,
    repo_root: Option<&Path>,
    git_head: Option<String>,
    opts: &AuditOptions,
    cache: Option<&dyn crate::lang::cache::ArtifactCache>,
) -> Result<AuditReport, LangError> {
    let mut assertions = Assertions::default();
    let entry = if target.join("kayo.toml").is_file() {
        KayoManifest::load(target)?.entry_path()
    } else {
        target.to_path_buf()
    };
    let raw_cases = load_kayo_cases(&entry)?;
    let mut no_tests = !raw_cases.is_empty();
    let mut mutations = MutationKillReport::default();
    let mut proofs = ProofAuditSummary {
        z3_available: z3_available(),
        ..ProofAuditSummary::default()
    };
    let mut legs = opts.legs.clone();
    if !legs.contains(&CompareLeg::CoreEval) {
        legs.push(CompareLeg::CoreEval);
    }

    proofs.lean_proof_package = proof_package(target, None);
    let disabled = disabled_reason(opts.legs_source, false);

    // Dynamic rule/step & grammar-production execution coverage + observed refusal codes
    let mut rule_rows = Vec::new();
    let mut grammar_prod_rows = Vec::new();
    let mut static_refusals = super::compiler_cases::check(target, &flow_meta.audit.compiler_cases)?;
    let mut runtime_refusals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut fired_rule_names: BTreeSet<String> = BTreeSet::new();

    let mut case_entries = Vec::with_capacity(raw_cases.len());
    let mut corpus_rich = crate::lang::coverage::RichCaseCoverage::default();
    let mut corpus_per_case_rich: BTreeMap<String, crate::lang::coverage::RichCaseCoverage> =
        BTreeMap::new();
    for (id, abs_path, src) in &raw_cases {
        let loaded = crate::lang::load_program_with_imports(abs_path);
        let killed_start = mutations.killed_tags.len();
        let survived_start = mutations.survived.len();
        let checked = loaded.and_then(|prog| {
            let core = check_and_elaborate(&prog)?;
            if opts.run_mutations && !core.tests.is_empty() {
                mutate_program(id, &prog, &core, opts.mutation_cap, &mut mutations);
            }
            Ok(core)
        });
        let (program, outcomes) = match checked {
            Ok(core) => {
                no_tests &= core.tests.is_empty();
                let outcomes = if core.tests.is_empty() {
                    Vec::new()
                } else if core.tests.len() > 1 {
                    compare_core_all_tests(&core, &legs)
                } else {
                    vec![(
                        id.clone(),
                        legs.iter()
                            .map(|&leg| (leg, evaluate_core_leg(leg, &core)))
                            .collect(),
                    )]
                };
                if opts.run_prove {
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
                }
                assertions.inspect(id, &core, &flow_meta.audit, &proofs, &[]);
                (Some(core), outcomes)
            }
            Err(e) => {
                let refusal = lang_error_to_outcome(e);
                if entry.extension().is_none_or(|ext| ext != "toml") {
                    if let CanonicalOutcome::Refused { code, .. } = refusal {
                        static_refusals.entry(code).or_default().push(id.clone());
                    }
                    continue;
                }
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
        let shared_schema = program.as_ref().map(|core| {
            std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(core))
        });
        for (index, (name, row)) in outcomes.into_iter().enumerate() {
            let case_id = if name == *id {
                id.clone()
            } else {
                format!("{id}::{name}")
            };
            let id = &case_id;
            let reference = &row[&CompareLeg::CoreEval];
            let verdicts = opts
                .legs
                .iter()
                .map(|&leg| {
                    (
                        leg.as_str().to_owned(),
                        judge_leg(leg, reference, &row[&leg]),
                    )
                })
                .collect();
            if let CanonicalOutcome::Refused { code, phase } = reference {
                match phase {
                    RefusalPhase::Static => static_refusals
                        .entry(code.clone())
                        .or_default()
                        .push(id.clone()),
                    RefusalPhase::Runtime => runtime_refusals
                        .entry(code.clone())
                        .or_default()
                        .push(id.clone()),
                }
            }

            // Measure dynamic rule/step, grammar-production, and depth-2 rich coverage
            let mut case_rule_hits = BTreeMap::new();
            let mut case_rich_cov: Option<crate::lang::coverage::RichCaseCoverage> = None;
            if let (Some(core), Some(schema)) = (&program, &shared_schema)
                && let Some(test_decl) = core.tests.get(index)
            {
                let (_, rich_cov) =
                    eval_test_with_shared_schema(core, test_decl, schema, &BTreeMap::new());
                for m in &core.machines {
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
                for g in &core.grammars {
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

            let rev_info = reconcile_case(id, abs_path, src, ledger, repo_root);
            let (group_key, group_label) = classify_case_group(id, abs_path, flow_meta);
            let desc = extract_first_comment(src);
            let (outcome_kind, outcome_summary) = describe_canonical_outcome(reference);
            let leg_map = leg_cells(&verdicts, &opts.legs, &disabled, |name, verdict| {
                if name == "tooling" {
                    return None;
                }
                Some(match verdict {
                    LegVerdict::Disagree { actual, .. } => describe_canonical_outcome(actual).1,
                    _ => outcome_summary.clone(),
                })
            });
            let parity_ok = !leg_map.values().any(LegCell::failed);
            if parity_ok
                && outcome_kind != "waived"
                && let Some(rc) = case_rich_cov
            {
                for oid in rc.hit_obligation_ids() {
                    fired_rule_names.insert(oid);
                }
                corpus_rich.merge(&rc);
                corpus_per_case_rich.insert(id.clone(), rc);
            }
            case_entries.push(CaseAuditEntry {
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
            });
        }
    }

    let projection_label = format_projection_label(flow_meta, "CanonicalOutput");
    let subjects = subject_rows(
        &case_entries,
        &opts.legs,
        &disabled,
        &projection_label,
        None,
        &static_refusals,
    );
    let obligations = evaluate_obligations(
        &flow_meta.obligation,
        &case_entries,
        &static_refusals,
        &runtime_refusals,
        &fired_rule_names,
    );
    let leg_names: Vec<String> = opts.legs.iter().map(|l| l.as_str().to_owned()).collect();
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
    };

    let target_rel = rel_display(target, repo_root);
    let title = flow_meta
        .audit
        .title
        .clone()
        .unwrap_or_else(|| target_rel.clone());

    let properties = evaluate_flow_properties(&flow_meta.property, &case_entries, &projection_label);

    Ok(finalize_audit_report(
        title,
        target_rel,
        rel_display(ledger_path, repo_root),
        projection_label,
        "kayo-corpus".to_owned(),
        git_head,
        flow_meta,
        opts,
        subjects,
        no_tests,
        case_entries.len(),
        case_entries,
        coverage,
        mutations,
        curated,
        properties,
        assertions.finish(
            &flow_meta.audit,
            &mut proofs,
            ledger,
            super::proofs::package_dir(target, None).as_deref(),
            cache,
        ),
        proofs,
    ))
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "audits spec-driven .kayo FLOW.toml flows (spec vs corpus vs oracle)"
)]
pub(super) fn run_external_driver_audit(
    target: &Path,
    ledger_path: &Path,
    ledger: &ReviewLedger,
    flow_meta: &FlowAuditMetadata,
    mut curated: Option<CuratedMutationSummary>,
    repo_root: Option<&Path>,
    git_head: Option<String>,
    opts: &AuditOptions,
    objects: &super::ObjectOptions<'_>,
) -> Result<AuditReport, LangError> {
    let eff = match opts.legs_source {
        LegsSource::Default => resolve_legs(&KayoFlowManifest::load(target)?.spec.legs, None)?,
        LegsSource::Cli | LegsSource::Fast => opts.legs.clone(),
    };
    let disabled = disabled_reason(opts.legs_source, true);
    let cache = crate::lang::flow::artifacts::Outcomes::new(objects.cache);
    let _lease = objects
        .cache
        .map(|c| c.acquire_lease("hillclimb"))
        .transpose()
        .map_err(|e| LangError::Backend {
            backend: "artifact-cache",
            detail: e.to_string(),
        })?;
    let (manifest, loaded, flow_report) = run_cached(target, Some(&eff), None, &cache)?;
    let oracle_name = format!("oracle:{}", flow_report.oracle);
    let base_core = check_and_elaborate(&loaded.base_program)?;
    let spec_label = loaded
        .entry_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(&flow_report.driver)
        .to_owned();

    let base_dir = target.parent().unwrap_or_else(|| Path::new("."));
    let mut case_entries: Vec<CaseAuditEntry> = Vec::with_capacity(flow_report.cases.len());
    let mut static_refusals = super::compiler_cases::check(target, &flow_meta.audit.compiler_cases)?;
    let mut runtime_refusals: BTreeMap<String, Vec<String>> = BTreeMap::new();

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
        let selected = if let Some(p) = projection.filter(|p| !p.legs.is_empty()) {
            resolve_legs(&p.legs, None)?
        } else {
            eff.clone()
        };
        let mut members = BTreeMap::new();
        let (abs_path, src) = if manifest.spec.driver == "source" {
            let input = entry.review_input(base_dir)?;
            members = input.members;
            (input.root, input.text)
        } else {
            let path = base_dir.join(&entry.file);
            let text = std::fs::read_to_string(&path).unwrap_or_default();
            (path, text)
        };
        let observed_preview = fc
            .oracle
            .as_deref()
            .or_else(|| fc.legs.get("core-eval").map(String::as_str));
        let rev_info = reconcile_case_with_outcome(
            &fc.id,
            &abs_path,
            &src,
            observed_preview,
            ledger,
            repo_root,
        );
        let (group_key, group_label) = classify_case_group(&fc.id, &abs_path, flow_meta);
        let parity_ok = fc.holds || fc.waived;
        let mut leg_map = leg_cells(&fc.leg_verdicts, &selected, &disabled, |name, _| {
            fc.legs.get(name).cloned()
        });
        let oracle = match (&fc.oracle, vector.pinned_expect.as_ref()) {
            (None, _) => LegVerdict::NotApplicable,
            (Some(actual), Some(pin)) if actual != pin => LegVerdict::Disagree {
                expected: CanonicalOutcome::Finished { value: pin.clone() },
                actual: CanonicalOutcome::Finished {
                    value: actual.clone(),
                },
            },
            _ if vector.oracle_phase == Some(RefusalPhase::Static) => {
                LegVerdict::StaticRefusalAgree
            }
            _ => LegVerdict::Agree,
        };
        leg_map.insert(
            oracle_name.clone(),
            LegCell::from_verdict(&oracle, fc.oracle.clone()),
        );
        if secondary && let Some(p) = projection {
            let extra = leg_map
                .into_iter()
                .filter(|(_, c)| c.status != LegCellStatus::NotRun)
                .map(|(k, c)| (format!("{}:{k}", p.name), c));
            if fc.id != entry.id
                && let Some(case) = case_entries.last_mut()
            {
                case.legs.extend(extra);
                case.parity_ok &= parity_ok;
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
        let observed_out = fc
            .oracle
            .as_deref()
            .or_else(|| fc.legs.get("core-eval").map(String::as_str));
        if let Some(code) = observed_out.and_then(|s| s.strip_prefix("refused:")) {
            let codes = if vector.oracle_phase == Some(RefusalPhase::Static) {
                &mut static_refusals
            } else {
                &mut runtime_refusals
            };
            codes
                .entry(code.to_owned())
                .or_default()
                .push(fc.id.clone());
        }
        let outcome_kind = if fc.waived {
            "waived".to_owned()
        } else if !fc.holds {
            "error".to_owned()
        } else if observed_out.is_some_and(|s| s.starts_with("refused:")) {
            "refused".to_owned()
        } else {
            "finished".to_owned()
        };
        if check_sources
            && vector
                .pinned_expect
                .as_deref()
                .or(observed_out)
                .is_some_and(|s| !s.starts_with("refused:"))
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

    // Evaluate host-tool formatting projections (`[[projection]] kind = "fmt"`): supports BOTH
    // `kayo-lang` (`oracle = "kayo-dsl-fmt"`) AND any user-defined DSL (`grammar = "<Name>"`),
    // feeding CST-kind / slot / token-pair / lint / production coverage into `[[obligation]]`s
    // and assembling the 5-axis `FmtCompletenessSummary` (`FMT-2`).
    let mut fmt_fired_rules: BTreeSet<String> = BTreeSet::new();
    let mut fmt_completeness: Option<super::FmtCompletenessSummary> = None;
    let fmt_property_cases: BTreeSet<String> = flow_meta
        .property
        .iter()
        .filter(|p| {
            manifest
                .projection
                .iter()
                .any(|pr| pr.name == p.projection && pr.kind == "fmt")
        })
        .flat_map(|p| p.cases.iter().cloned())
        .collect();

    for proj in manifest.projection.iter().filter(|p| p.kind == "fmt") {
        if let Some(grammar_name) = proj.grammar.as_deref() {
            let leg_key = format!("{}:grammar:{grammar_name}", proj.name);
            let Some(grammar) = base_core.grammars.iter().find(|g| g.name == grammar_name) else {
                continue;
            };
            let mut dirty_cases: Vec<(String, String)> = Vec::new();
            let mut valid_sources: Vec<String> = Vec::new();
            let mut prods_hit_dirty: BTreeSet<String> = BTreeSet::new();
            let mut dirs_hit: BTreeSet<String> = BTreeSet::new();
            let mut term_pairs_hit: BTreeSet<(u16, u16)> = BTreeSet::new();
            let mut trivia_shapes_hit: BTreeSet<crate::lang::fmt::FmtTriviaShape> = BTreeSet::new();
            let mut directive_trivia_hits: BTreeSet<(
                crate::lang::fmt::FmtDirectiveKind,
                crate::lang::fmt::FmtTriviaShape,
            )> = BTreeSet::new();
            let mut lr_conflicts_hit: BTreeSet<String> = BTreeSet::new();
            let mut merge_hazards_hit: BTreeSet<String> = BTreeSet::new();
            let mut pos_lint = false;
            let mut neg_lint = false;

            for case in &mut case_entries {
                if case.source.trim().is_empty()
                    || case.id.contains("::")
                    || case.outcome_kind == "waived"
                {
                    continue;
                }
                let mut case_lr_hits = BTreeSet::new();
                let parsed = crate::lang::cst::parse_grammar_cst_resilient(grammar, &case.source);
                if !parsed.is_ok() {
                    case.legs.insert(
                        leg_key.clone(),
                        LegCell::from_verdict(
                            &LegVerdict::StaticRefusalAgree,
                            Some("refused:parse-error".to_owned()),
                        ),
                    );
                    continue;
                }
                match crate::lang::cst::format_grammar_source_detailed_with_lr_hits(
                    grammar,
                    &case.source,
                    &mut case_lr_hits,
                ) {
                    Ok(det) => {
                        valid_sources.push(case.source.clone());
                        for k in case_lr_hits {
                            fmt_fired_rules.insert(format!("fmt_lr_conflict::{k}"));
                            lr_conflicts_hit.insert(k);
                        }
                        for p in &det.coverage.prods_hit {
                            fmt_fired_rules.insert(format!("fmt_prod::{p}"));
                            if !det.unchanged {
                                prods_hit_dirty.insert(p.clone());
                            }
                        }
                        for d in &det.coverage.directives_hit {
                            fmt_fired_rules.insert(format!("fmt_dir::{d}"));
                            dirs_hit.insert(d.clone());
                        }
                        term_pairs_hit.extend(det.coverage.token_term_pairs_hit.iter().copied());
                        for &sh in &det.coverage.trivia_shapes_hit {
                            fmt_fired_rules.insert(format!("fmt_trivia::{}", sh.name()));
                            trivia_shapes_hit.insert(sh);
                        }
                        for &(dk, sh) in &det.coverage.directive_trivia_hits {
                            fmt_fired_rules
                                .insert(format!("fmt_2d::{}::{}", dk.name(), sh.name()));
                            directive_trivia_hits.insert((dk, sh));
                        }
                        for mh in &det.coverage.merge_hazards_hit {
                            fmt_fired_rules.insert(format!("fmt_hazard::{mh}"));
                            merge_hazards_hit.insert(mh.clone());
                        }
                        if !det.lints.is_empty() {
                            pos_lint = true;
                            fmt_fired_rules.insert("fmt_lint::smashed-line".to_owned());
                        } else if det.formatted.lines().any(|l| l.len() > 140) {
                            neg_lint = true;
                        }
                        if !det.unchanged || fmt_property_cases.contains(&case.id) {
                            dirty_cases.push((case.source.clone(), det.formatted.clone()));
                        }
                        let out_hash = super::review::blake3_hex(&det.formatted);
                        case.legs.insert(
                            leg_key.clone(),
                            LegCell::from_verdict(
                                &LegVerdict::Agree,
                                Some(format!("ok:blake3:{out_hash}")),
                            ),
                        );
                    }
                    Err(err) => {
                        case.parity_ok = false;
                        case.legs.insert(
                            leg_key.clone(),
                            LegCell::from_verdict(
                                &LegVerdict::Disagree {
                                    expected: CanonicalOutcome::Finished {
                                        value: "ok:generic-cst-fmt".to_owned(),
                                    },
                                    actual: CanonicalOutcome::Finished {
                                        value: format!("err:{err}"),
                                    },
                                },
                                Some(format!("err:{err}")),
                            ),
                        );
                    }
                }
            }

            let all_prods = crate::lang::cst::grammar_production_labels(grammar);
            let missing_constructs: Vec<String> = all_prods
                .iter()
                .filter(|p| !prods_hit_dirty.contains(*p))
                .cloned()
                .collect();
            let all_dirs = crate::lang::cst::grammar_format_directive_keys(grammar);
            let missing_slots: Vec<String> = all_dirs
                .iter()
                .filter(|d| !dirs_hit.contains(*d))
                .cloned()
                .collect();
            let all_exact_pairs = crate::lang::cst::reachable_terminal_pairs(grammar);
            let (pairs_total, missing_pairs) = if all_exact_pairs.len() <= 250 {
                let observed =
                    crate::lang::cst::grammar_observed_terminal_pairs(grammar, &term_pairs_hit);
                let missing: Vec<String> = all_exact_pairs
                    .iter()
                    .filter(|pair| !observed.contains(*pair))
                    .map(|(a, b)| format!("{a} -> {b}"))
                    .collect();
                (all_exact_pairs.len(), missing)
            } else {
                let boundaries = crate::lang::cst::grammar_lr_spacing_boundaries(grammar);
                let observed = crate::lang::cst::grammar_observed_spacing_boundaries(
                    grammar,
                    &term_pairs_hit,
                );
                let missing: Vec<String> = boundaries
                    .iter()
                    .filter(|pair| !observed.contains(*pair))
                    .map(|(a, b)| format!("{a} -> {b}"))
                    .collect();
                (boundaries.len(), missing)
            };
            let mut missing_lint_checks = Vec::new();
            if !pos_lint {
                missing_lint_checks.push("positive:smashed-line".to_owned());
            }
            if !neg_lint {
                missing_lint_checks.push("negative-exemption:smashed-line".to_owned());
            }
            let mut survived_mutants = Vec::new();
            for &m in crate::lang::cst::GenericFmtMutantKind::ALL {
                let killed = dirty_cases.iter().any(|(src, canon)| {
                    match crate::lang::cst::format_grammar_source_with_mutant(grammar, src, m) {
                        Err(_) => true,
                        Ok(out) => out != *canon,
                    }
                });
                if !killed {
                    survived_mutants.push(m.id().to_owned());
                }
            }
            let all_trivia_shapes = crate::lang::fmt::FmtTriviaShape::ALL;
            let missing_trivia_shapes: Vec<String> = all_trivia_shapes
                .iter()
                .filter(|sh| !trivia_shapes_hit.contains(sh))
                .map(|sh| sh.name().to_owned())
                .collect();
            let all_dir_trivia = crate::lang::cst::grammar_directive_trivia_pairs(grammar);
            let missing_directive_trivia: Vec<String> = all_dir_trivia
                .iter()
                .filter(|pair| !directive_trivia_hits.contains(pair))
                .map(|(dk, sh)| format!("fmt_2d::{}::{}", dk.name(), sh.name()))
                .collect();
            let all_lr_conflicts = crate::lang::cst::grammar_positive_resolved_conflicts(grammar);
            let missing_lr_conflicts: Vec<String> = all_lr_conflicts
                .iter()
                .filter(|k| !lr_conflicts_hit.contains(*k))
                .cloned()
                .collect();
            let missing_lr_set: BTreeSet<String> = missing_lr_conflicts.iter().cloned().collect();
            let lr_conflict_skeletons =
                crate::lang::fmt::grammar_lr_conflict_skeletons(grammar, &missing_lr_set);
            let all_merge_hazards = crate::lang::cst::grammar_formable_merge_hazards(grammar);
            let missing_merge_hazards: Vec<String> = all_merge_hazards
                .iter()
                .filter(|h| !merge_hazards_hit.contains(*h))
                .cloned()
                .collect();
            let meta_suite =
                crate::lang::fmt::run_grammar_metamorphic_suite(grammar, &valid_sources);
            fmt_completeness = Some(super::FmtCompletenessSummary {
                mode: format!("grammar:{grammar_name}"),
                dirty_transform_cases: dirty_cases.len(),
                constructs_hit: all_prods.len().saturating_sub(missing_constructs.len()),
                constructs_total: all_prods.len(),
                missing_constructs,
                slots_hit: all_dirs.len().saturating_sub(missing_slots.len()),
                slots_total: all_dirs.len(),
                missing_slots,
                pairs_hit: pairs_total.saturating_sub(missing_pairs.len()),
                pairs_total,
                missing_pairs,
                lint_checks_passed: 2 - missing_lint_checks.len(),
                lint_checks_total: 2,
                missing_lint_checks,
                mutants_killed: crate::lang::cst::GenericFmtMutantKind::ALL
                    .len()
                    .saturating_sub(survived_mutants.len()),
                mutants_total: crate::lang::cst::GenericFmtMutantKind::ALL.len(),
                survived_mutants,
                trivia_shapes_hit: all_trivia_shapes
                    .len()
                    .saturating_sub(missing_trivia_shapes.len()),
                trivia_shapes_total: all_trivia_shapes.len(),
                missing_trivia_shapes,
                directive_trivia_hit: all_dir_trivia
                    .len()
                    .saturating_sub(missing_directive_trivia.len()),
                directive_trivia_total: all_dir_trivia.len(),
                missing_directive_trivia,
                lr_conflicts_hit: all_lr_conflicts
                    .len()
                    .saturating_sub(missing_lr_conflicts.len()),
                lr_conflicts_total: all_lr_conflicts.len(),
                missing_lr_conflicts,
                lr_conflict_skeletons,
                merge_hazards_hit: all_merge_hazards
                    .len()
                    .saturating_sub(missing_merge_hazards.len()),
                merge_hazards_total: all_merge_hazards.len(),
                missing_merge_hazards,
                metamorphic_passed: meta_suite.passed(),
                metamorphic_total: meta_suite.total(),
                metamorphic_failures: meta_suite.failures(),
            });
            continue;
        }

        // Unified `kayo-lang` CST formatter (`oracle = "kayo-dsl-fmt"`, powered by compiled
        // `syntax.kayo` static tables).
        let leg_key = format!("{}:kayo-dsl-fmt", proj.name);
        let mut prods_hit_any: BTreeSet<String> = BTreeSet::new();
        let mut dirs_hit: BTreeSet<String> = BTreeSet::new();
        let mut term_pairs_hit: BTreeSet<(u16, u16)> = BTreeSet::new();
        let mut trivia_shapes_hit: BTreeSet<crate::lang::fmt::FmtTriviaShape> = BTreeSet::new();
        let mut directive_trivia_hits: BTreeSet<(
            crate::lang::fmt::FmtDirectiveKind,
            crate::lang::fmt::FmtTriviaShape,
        )> = BTreeSet::new();
        let mut lr_conflicts_hit: BTreeSet<String> = BTreeSet::new();
        let mut merge_hazards_hit: BTreeSet<String> = BTreeSet::new();
        let mut lint_pos_rules: BTreeSet<String> = BTreeSet::new();
        let mut lint_neg_exemptions: BTreeSet<String> = BTreeSet::new();
        let mut fmt_mutant_corpus: Vec<(String, String)> = Vec::new();
        let mut valid_sources: Vec<String> = Vec::new();
        let mut dirty_transform_cases = 0usize;

        let fmt_policy_b3 = crate::lang::fmt::fmt_policy_blake3();
        let fmt_tc = crate::lang::cache::ToolchainId::dev();
        let parse_trivia_shape = |name: &str| {
            crate::lang::fmt::FmtTriviaShape::ALL
                .iter()
                .copied()
                .find(|sh| sh.name() == name)
        };
        let parse_dir_trivia = |key: &str| -> Option<(
            crate::lang::fmt::FmtDirectiveKind,
            crate::lang::fmt::FmtTriviaShape,
        )> {
            let rest = key.strip_prefix("fmt_2d::")?;
            let (dk_name, sh_name) = rest.split_once("::")?;
            let dk = crate::lang::fmt::FmtDirectiveKind::ALL
                .iter()
                .copied()
                .find(|d| d.name() == dk_name)?;
            let sh = parse_trivia_shape(sh_name)?;
            Some((dk, sh))
        };

        for case in &mut case_entries {
            if !Path::new(&case.path)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
            {
                continue;
            }
            let src_b3 = super::review::blake3_hex(&case.source);
            let cache_id = format!("kayo-fmt-2d::{}", case.id);
            let cached_entry = objects.cache.and_then(|c| {
                crate::lang::depset::Fmt2dCacheEntry::lookup(
                    c,
                    &fmt_tc,
                    &cache_id,
                    &src_b3,
                    fmt_policy_b3,
                )
                .ok()
                .flatten()
            });
            if let Some(entry) = cached_entry {
                valid_sources.push(case.source.clone());
                for k in &entry.lr_conflicts_hit {
                    fmt_fired_rules.insert(format!("fmt_lr_conflict::{k}"));
                    lr_conflicts_hit.insert(k.clone());
                }
                let is_dirty = !entry.unchanged;
                if is_dirty {
                    dirty_transform_cases += 1;
                }
                for p in &entry.prods_hit {
                    fmt_fired_rules.insert(format!("fmt::{p}"));
                    prods_hit_any.insert(p.clone());
                }
                for d in &entry.directives_hit {
                    fmt_fired_rules.insert(format!("fmt_dir::{d}"));
                    dirs_hit.insert(d.clone());
                }
                term_pairs_hit.extend(entry.token_term_pairs_hit.iter().copied());
                for sh_name in &entry.trivia_shapes_hit {
                    fmt_fired_rules.insert(format!("fmt_trivia::{sh_name}"));
                    if let Some(sh) = parse_trivia_shape(sh_name) {
                        trivia_shapes_hit.insert(sh);
                    }
                }
                for dt_key in &entry.directive_trivia_hits {
                    fmt_fired_rules.insert(dt_key.clone());
                    if let Some(pair) = parse_dir_trivia(dt_key) {
                        directive_trivia_hits.insert(pair);
                    }
                }
                for mh in &entry.merge_hazards_hit {
                    fmt_fired_rules.insert(format!("fmt_hazard::{mh}"));
                    merge_hazards_hit.insert(mh.clone());
                }
                if entry.has_lints {
                    let code = crate::lang::fmt::LintRule::SmashedLine.code().to_owned();
                    fmt_fired_rules.insert(format!("fmt_lint::{code}"));
                    lint_pos_rules.insert(code);
                }
                if entry.has_long_line_no_lint {
                    lint_neg_exemptions
                        .insert(crate::lang::fmt::LintRule::SmashedLine.code().to_owned());
                }
                if (fmt_property_cases.contains(&case.id)
                    || (is_dirty && fmt_mutant_corpus.len() < 48))
                    && let Ok(canon) = crate::lang::fmt::format_source(&case.source)
                {
                    fmt_mutant_corpus.push((case.source.clone(), canon));
                }
                case.legs.insert(
                    leg_key.clone(),
                    LegCell::from_verdict(
                        &LegVerdict::Agree,
                        Some(format!("ok:blake3:{}", entry.formatted_blake3)),
                    ),
                );
                continue;
            }

            let mut case_lr_hits = BTreeSet::new();
            let parsed =
                crate::lang::fmt::parse_kayo_cst_with_lr_hits(&case.source, &mut case_lr_hits);
            if !parsed.is_ok() {
                case.legs.insert(
                    leg_key.clone(),
                    LegCell::from_verdict(
                        &LegVerdict::StaticRefusalAgree,
                        Some("refused:parse-error".to_owned()),
                    ),
                );
                continue;
            }
            match crate::lang::fmt::format_parsed_detailed(&case.source, &parsed, true) {
                Ok(det) => {
                    valid_sources.push(case.source.clone());
                    for k in &case_lr_hits {
                        fmt_fired_rules.insert(format!("fmt_lr_conflict::{k}"));
                        lr_conflicts_hit.insert(k.clone());
                    }
                    let is_dirty = !det.unchanged;
                    if is_dirty {
                        dirty_transform_cases += 1;
                    }
                    for p in &det.coverage.prods_hit {
                        fmt_fired_rules.insert(format!("fmt::{p}"));
                        prods_hit_any.insert(p.clone());
                    }
                    for d in &det.coverage.directives_hit {
                        fmt_fired_rules.insert(format!("fmt_dir::{d}"));
                        dirs_hit.insert(d.clone());
                    }
                    term_pairs_hit.extend(det.coverage.token_term_pairs_hit.iter().copied());
                    for &sh in &det.coverage.trivia_shapes_hit {
                        fmt_fired_rules.insert(format!("fmt_trivia::{}", sh.name()));
                        trivia_shapes_hit.insert(sh);
                    }
                    for &(dk, sh) in &det.coverage.directive_trivia_hits {
                        fmt_fired_rules.insert(format!("fmt_2d::{}::{}", dk.name(), sh.name()));
                        directive_trivia_hits.insert((dk, sh));
                    }
                    for mh in &det.coverage.merge_hazards_hit {
                        fmt_fired_rules.insert(format!("fmt_hazard::{mh}"));
                        merge_hazards_hit.insert(mh.clone());
                    }
                    let has_lints = !det.lints.is_empty();
                    let has_long_line_no_lint =
                        !has_lints && det.formatted.lines().any(|l| l.len() > 140);
                    if has_lints {
                        let code = crate::lang::fmt::LintRule::SmashedLine.code().to_owned();
                        fmt_fired_rules.insert(format!("fmt_lint::{code}"));
                        lint_pos_rules.insert(code);
                    }
                    if has_long_line_no_lint {
                        lint_neg_exemptions
                            .insert(crate::lang::fmt::LintRule::SmashedLine.code().to_owned());
                    }
                    if fmt_property_cases.contains(&case.id)
                        || (is_dirty && fmt_mutant_corpus.len() < 48)
                    {
                        fmt_mutant_corpus.push((case.source.clone(), det.formatted.clone()));
                    }
                    let out_hash = super::review::blake3_hex(&det.formatted);
                    if let Some(c) = objects.cache {
                        let entry = crate::lang::depset::Fmt2dCacheEntry {
                            fmt_policy_blake3: fmt_policy_b3.to_owned(),
                            formatted_blake3: out_hash.clone(),
                            unchanged: det.unchanged,
                            prods_hit: det.coverage.prods_hit.clone(),
                            directives_hit: det.coverage.directives_hit.clone(),
                            trivia_shapes_hit: det
                                .coverage
                                .trivia_shapes_hit
                                .iter()
                                .map(|sh| sh.name().to_owned())
                                .collect(),
                            directive_trivia_hits: det
                                .coverage
                                .directive_trivia_hits
                                .iter()
                                .map(|(dk, sh)| format!("fmt_2d::{}::{}", dk.name(), sh.name()))
                                .collect(),
                            lr_conflicts_hit: case_lr_hits,
                            merge_hazards_hit: det.coverage.merge_hazards_hit.clone(),
                            token_term_pairs_hit: det
                                .coverage
                                .token_term_pairs_hit
                                .iter()
                                .copied()
                                .collect(),
                            has_lints,
                            has_long_line_no_lint,
                        };
                        let _ = entry.store(c, &fmt_tc, &cache_id, &src_b3);
                    }
                    case.legs.insert(
                        leg_key.clone(),
                        LegCell::from_verdict(
                            &LegVerdict::Agree,
                            Some(format!("ok:blake3:{out_hash}")),
                        ),
                    );
                }
                Err(err) => {
                    case.parity_ok = false;
                    case.legs.insert(
                        leg_key.clone(),
                        LegCell::from_verdict(
                            &LegVerdict::Disagree {
                                expected: CanonicalOutcome::Finished {
                                    value: "ok:cst-fmt-invariants".to_owned(),
                                },
                                actual: CanonicalOutcome::Finished {
                                    value: format!("err:{err}"),
                                },
                            },
                            Some(format!("err:{err}")),
                        ),
                    );
                }
            }
        }

        // Also fold the spec's own `.kayo` files (e.g. `spec/syntax.kayo`) into production,
        // directive, 2D trivia, LR conflict, merge hazard, and token-pair coverage (CAS-cached).
        let fmt_spec_root = resolve_spec_root_dir(target, &manifest);
        if let Ok(entries) = std::fs::read_dir(&fmt_spec_root) {
            let mut spec_paths: Vec<_> = entries
                .filter_map(Result::ok)
                .map(|e| e.path())
                .filter(|p| {
                    p.extension()
                        .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
                })
                .collect();
            spec_paths.sort();
            for sp in spec_paths {
                if let Ok(src) = std::fs::read_to_string(&sp) {
                    let src_b3 = super::review::blake3_hex(&src);
                    let cache_id = format!("kayo-fmt-2d-spec::{}", sp.to_string_lossy());
                    let cached_entry = objects.cache.and_then(|c| {
                        crate::lang::depset::Fmt2dCacheEntry::lookup(
                            c,
                            &fmt_tc,
                            &cache_id,
                            &src_b3,
                            fmt_policy_b3,
                        )
                        .ok()
                        .flatten()
                    });
                    if let Some(entry) = cached_entry {
                        for k in &entry.lr_conflicts_hit {
                            fmt_fired_rules.insert(format!("fmt_lr_conflict::{k}"));
                            lr_conflicts_hit.insert(k.clone());
                        }
                        for p in &entry.prods_hit {
                            fmt_fired_rules.insert(format!("fmt::{p}"));
                            prods_hit_any.insert(p.clone());
                        }
                        for d in &entry.directives_hit {
                            fmt_fired_rules.insert(format!("fmt_dir::{d}"));
                            dirs_hit.insert(d.clone());
                        }
                        term_pairs_hit.extend(entry.token_term_pairs_hit.iter().copied());
                        for sh_name in &entry.trivia_shapes_hit {
                            fmt_fired_rules.insert(format!("fmt_trivia::{sh_name}"));
                            if let Some(sh) = parse_trivia_shape(sh_name) {
                                trivia_shapes_hit.insert(sh);
                            }
                        }
                        for dt_key in &entry.directive_trivia_hits {
                            fmt_fired_rules.insert(dt_key.clone());
                            if let Some(pair) = parse_dir_trivia(dt_key) {
                                directive_trivia_hits.insert(pair);
                            }
                        }
                        for mh in &entry.merge_hazards_hit {
                            fmt_fired_rules.insert(format!("fmt_hazard::{mh}"));
                            merge_hazards_hit.insert(mh.clone());
                        }
                        continue;
                    }
                    let mut sp_lr_hits = BTreeSet::new();
                    let parsed =
                        crate::lang::fmt::parse_kayo_cst_with_lr_hits(&src, &mut sp_lr_hits);
                    if parsed.is_ok()
                        && let Ok(det) = crate::lang::fmt::format_parsed_detailed(&src, &parsed, true)
                    {
                        for k in &sp_lr_hits {
                            fmt_fired_rules.insert(format!("fmt_lr_conflict::{k}"));
                            lr_conflicts_hit.insert(k.clone());
                        }
                        for p in &det.coverage.prods_hit {
                            fmt_fired_rules.insert(format!("fmt::{p}"));
                            prods_hit_any.insert(p.clone());
                        }
                        for d in &det.coverage.directives_hit {
                            fmt_fired_rules.insert(format!("fmt_dir::{d}"));
                            dirs_hit.insert(d.clone());
                        }
                        term_pairs_hit.extend(det.coverage.token_term_pairs_hit.iter().copied());
                        for &sh in &det.coverage.trivia_shapes_hit {
                            fmt_fired_rules.insert(format!("fmt_trivia::{}", sh.name()));
                            trivia_shapes_hit.insert(sh);
                        }
                        for &(dk, sh) in &det.coverage.directive_trivia_hits {
                            fmt_fired_rules
                                .insert(format!("fmt_2d::{}::{}", dk.name(), sh.name()));
                            directive_trivia_hits.insert((dk, sh));
                        }
                        for mh in &det.coverage.merge_hazards_hit {
                            fmt_fired_rules.insert(format!("fmt_hazard::{mh}"));
                            merge_hazards_hit.insert(mh.clone());
                        }
                        if let Some(c) = objects.cache {
                            let entry = crate::lang::depset::Fmt2dCacheEntry {
                                fmt_policy_blake3: fmt_policy_b3.to_owned(),
                                formatted_blake3: super::review::blake3_hex(&det.formatted),
                                unchanged: det.unchanged,
                                prods_hit: det.coverage.prods_hit.clone(),
                                directives_hit: det.coverage.directives_hit.clone(),
                                trivia_shapes_hit: det
                                    .coverage
                                    .trivia_shapes_hit
                                    .iter()
                                    .map(|sh| sh.name().to_owned())
                                    .collect(),
                                directive_trivia_hits: det
                                    .coverage
                                    .directive_trivia_hits
                                    .iter()
                                    .map(|(dk, sh)| format!("fmt_2d::{}::{}", dk.name(), sh.name()))
                                    .collect(),
                                lr_conflicts_hit: sp_lr_hits,
                                merge_hazards_hit: det.coverage.merge_hazards_hit.clone(),
                                token_term_pairs_hit: det
                                    .coverage
                                    .token_term_pairs_hit
                                    .iter()
                                    .copied()
                                    .collect(),
                                has_lints: !det.lints.is_empty(),
                                has_long_line_no_lint: det.lints.is_empty()
                                    && det.formatted.lines().any(|l| l.len() > 140),
                            };
                            let _ = entry.store(c, &fmt_tc, &cache_id, &src_b3);
                        }
                    }
                }
            }
        }

        let all_prods = crate::lang::fmt::kayo_lang_production_labels();
        let missing_constructs: Vec<String> = all_prods
            .iter()
            .filter(|p| !prods_hit_any.contains(*p))
            .cloned()
            .collect();
        let all_dirs = crate::lang::fmt::kayo_lang_directive_keys();
        let missing_slots: Vec<String> = all_dirs
            .iter()
            .filter(|d| !dirs_hit.contains(*d))
            .cloned()
            .collect();
        let lr_boundaries = crate::lang::fmt::kayo_lang_lr_spacing_boundaries();
        let observed_boundaries =
            crate::lang::fmt::kayo_lang_observed_spacing_boundaries(&term_pairs_hit);
        let missing_pairs: Vec<String> = lr_boundaries
            .iter()
            .filter(|pair| !observed_boundaries.contains(*pair))
            .map(|(a, b)| format!("{a} -> {b}"))
            .collect();
        let all_lints = crate::lang::fmt::LintRule::ALL;
        let mut missing_lint_checks = Vec::new();
        for &rule in all_lints {
            if !lint_pos_rules.contains(rule.code()) {
                missing_lint_checks.push(format!("positive:{}", rule.code()));
            }
            if !lint_neg_exemptions.contains(rule.code()) {
                missing_lint_checks.push(format!("negative-exemption:{}", rule.code()));
            }
        }
        let all_mutants = crate::lang::fmt::GenericFmtMutantKind::ALL;
        let mut survived_mutants = Vec::new();
        for &m in all_mutants {
            let killed = fmt_mutant_corpus.iter().any(|(src, canon)| {
                match crate::lang::fmt::format_source_with_mutant(src, m) {
                    Err(_) => true,
                    Ok(out) => out != *canon,
                }
            });
            if !killed {
                survived_mutants.push(m.id().to_owned());
            }
        }
        let all_trivia_shapes = crate::lang::fmt::FmtTriviaShape::ALL;
        let missing_trivia_shapes: Vec<String> = all_trivia_shapes
            .iter()
            .filter(|sh| !trivia_shapes_hit.contains(sh))
            .map(|sh| sh.name().to_owned())
            .collect();
        let all_dir_trivia = crate::lang::fmt::kayo_lang_directive_trivia_pairs();
        let missing_directive_trivia: Vec<String> = all_dir_trivia
            .iter()
            .filter(|pair| !directive_trivia_hits.contains(pair))
            .map(|(dk, sh)| format!("fmt_2d::{}::{}", dk.name(), sh.name()))
            .collect();
        let all_lr_conflicts = crate::lang::fmt::kayo_lang_positive_resolved_conflicts();
        let missing_lr_conflicts: Vec<String> = all_lr_conflicts
            .iter()
            .filter(|k| !lr_conflicts_hit.contains(*k))
            .cloned()
            .collect();
        let missing_lr_set: BTreeSet<String> = missing_lr_conflicts.iter().cloned().collect();
        let lr_conflict_skeletons =
            crate::lang::fmt::kayo_lang_lr_conflict_skeletons(&missing_lr_set);
        let all_merge_hazards = crate::lang::fmt::kayo_lang_formable_merge_hazards();
        let missing_merge_hazards: Vec<String> = all_merge_hazards
            .iter()
            .filter(|h| !merge_hazards_hit.contains(*h))
            .cloned()
            .collect();
        let meta_suite = crate::lang::fmt::run_kayo_metamorphic_suite(&valid_sources);
        fmt_completeness = Some(super::FmtCompletenessSummary {
            mode: "kayo-dsl-fmt".to_owned(),
            dirty_transform_cases,
            constructs_hit: all_prods.len().saturating_sub(missing_constructs.len()),
            constructs_total: all_prods.len(),
            missing_constructs,
            slots_hit: all_dirs.len().saturating_sub(missing_slots.len()),
            slots_total: all_dirs.len(),
            missing_slots,
            pairs_hit: lr_boundaries.len().saturating_sub(missing_pairs.len()),
            pairs_total: lr_boundaries.len(),
            missing_pairs,
            lint_checks_passed: (all_lints.len() * 2).saturating_sub(missing_lint_checks.len()),
            lint_checks_total: all_lints.len() * 2,
            missing_lint_checks,
            mutants_killed: all_mutants.len().saturating_sub(survived_mutants.len()),
            mutants_total: all_mutants.len(),
            survived_mutants,
            trivia_shapes_hit: all_trivia_shapes
                .len()
                .saturating_sub(missing_trivia_shapes.len()),
            trivia_shapes_total: all_trivia_shapes.len(),
            missing_trivia_shapes,
            directive_trivia_hit: all_dir_trivia
                .len()
                .saturating_sub(missing_directive_trivia.len()),
            directive_trivia_total: all_dir_trivia.len(),
            missing_directive_trivia,
            lr_conflicts_hit: all_lr_conflicts
                .len()
                .saturating_sub(missing_lr_conflicts.len()),
            lr_conflicts_total: all_lr_conflicts.len(),
            missing_lr_conflicts,
            lr_conflict_skeletons,
            merge_hazards_hit: all_merge_hazards
                .len()
                .saturating_sub(missing_merge_hazards.len()),
            merge_hazards_total: all_merge_hazards.len(),
            missing_merge_hazards,
            metamorphic_passed: meta_suite.passed(),
            metamorphic_total: meta_suite.total(),
            metamorphic_failures: meta_suite.failures(),
        });
    }

    super::object::compare(
        &manifest,
        &mut case_entries,
        objects,
        &cache,
        opts.run_prove,
    )?;
    let corpus_len = case_entries.len();
    // Dynamic rule, function, depth-2 & grammar-production coverage of `[spec]` accumulated
    // ONLY from `Holds` corpus vectors (Invariant I-4; preserves intentional `expect = "refused:*"`!).
    let mut rule_rows = Vec::new();
    let mut grammar_prod_rows = Vec::new();
    let mut fired_rules = fmt_fired_rules;
    let failing_base_ids: BTreeSet<&str> = case_entries
        .iter()
        .filter(|c| !c.parity_ok || c.outcome_kind == "waived")
        .map(|c| c.id.as_str())
        .collect();
    let holds_case_ids: BTreeSet<String> = flow_report
        .cases
        .iter()
        .filter(|fc| {
            let base = fc.id.split("::").next().unwrap_or(fc.id.as_str());
            fc.holds && !fc.waived && !failing_base_ids.contains(base)
        })
        .map(|fc| fc.id.clone())
        .collect();
    let cov_toolchain = crate::lang::cache::ToolchainId::dev();
    let spec_cov = collect_flow_spec_coverage_for_holds_cached(
        &base_core,
        &loaded,
        Some(&holds_case_ids),
        objects.cache,
        Some(&cov_toolchain),
    );
    for oid in spec_cov.rich.hit_obligation_ids() {
        fired_rules.insert(oid);
    }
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
            rule_rows.push(RuleCoverageRow {
                scope: spec_label.clone(),
                rule: fq,
                hits: h,
            });
        }
    }
    for f in &base_core.fns {
        if f.name.contains("__") {
            continue;
        }
        let fq = format!("fn::{}", f.name);
        let h = spec_cov.fns.get(&f.name).copied().unwrap_or(0);
        if h > 0 {
            fired_rules.insert(fq.clone());
            fired_rules.insert(f.name.clone());
        }
        rule_rows.push(RuleCoverageRow {
            scope: spec_label.clone(),
            rule: fq,
            hits: h,
        });
    }
    for g in &base_core.grammars {
        let tbl = cached_lalr1_table(g);
        for (_, key) in tbl.user_production_keys(&g.name) {
            let h = spec_cov.grammar_prods.get(&key).copied().unwrap_or(0);
            if h > 0 {
                fired_rules.insert(key.clone());
            }
            grammar_prod_rows.push(RuleCoverageRow {
                scope: spec_label.clone(),
                rule: key,
                hits: h,
            });
        }
    }

    // Execute curated sibling `MUTATIONS.toml` against the corpus (mutating `[spec]`, not corpus!)
    if opts.run_mutations
        && let Some(mut_path) = find_sibling_mutations_toml(target)
    {
        let spec_root = resolve_spec_root_dir(target, &manifest);
        let mut_inputs = load_mutations_toml(&mut_path, &spec_root)?;
        let cur = curated.as_mut().ok_or_else(|| LangError::Backend {
            backend: "mutations",
            detail: format!("{} has no mutations", mut_path.display()),
        })?;
        let base_table = base_core.digest_table();
        let toolchain = crate::lang::cache::detect_external_tools();
        let mrep = crate::lang::flow::run_kayo_flow_mutations_cached(
            &manifest,
            &loaded,
            &flow_report,
            &mut_inputs,
            Some(&[CompareLeg::CoreEval]),
            false,
            Some(&base_table),
            Some(&spec_cov.case_dep_sets),
            objects.cache,
            Some(&toolchain),
        )?;
        {
            cur.total = mrep.total;
            cur.killed = mrep.killed;
            cur.survived = mrep
                .entries
                .iter()
                .filter(|e| !e.holds || e.status == "survived")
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
                })
                .collect();
            cur.executed = true;
        }
    }

    // Automatic surface-AST + Core-IR mutations of `[spec]` checked against the corpus
    // with `CaseDepSet`-guided `unreached` pruning & "Coverage Lies" detection.
    let mutations = if opts.run_mutations {
        run_spec_ast_mutations_against_flow_with_coverage(
            &base_core,
            &loaded,
            &flow_report,
            Some(&spec_cov),
            opts.mutation_cap,
        )
    } else {
        MutationKillReport::default()
    };

    // Live Lean 4 verification of `[spec]`'s emitted theorems when `Lean` leg is requested
    let lean_live_ok = if opts.run_prove
        && eff.contains(&CompareLeg::Lean)
        && (!base_core.mappings.is_empty() || !base_core.machines.is_empty())
    {
        let outcomes_cache = crate::lang::flow::artifacts::Outcomes::new(objects.cache);
        let out = outcomes_cache
            .batch(
                "hillclimb-spec-lean-live",
                CompareLeg::Lean,
                &[base_core.semantic_digest.as_bytes()],
                || {
                    vec![crate::lang::compare::evaluate_core_leg_with_hooks(
                        CompareLeg::Lean,
                        &base_core,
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

    let mut proofs = if opts.run_prove {
        run_single_core_proof(
            &spec_label,
            &base_core,
            lean_live_ok,
            flow_meta.audit.grammar_class,
            &flow_meta.audit.grammar_class_overrides,
            objects.cache,
        )
    } else {
        ProofAuditSummary {
            z3_available: z3_available(),
            ..ProofAuditSummary::default()
        }
    };

    let default_proj = match flow_report.driver.as_str() {
        "wasm" => "WasmResult",
        "mir" => "MirResult",
        "evm" => "EvmCheck",
        "source" => "SourceOutcome",
        _ => "CanonicalOutput",
    };
    let projection_label = format_projection_label(flow_meta, default_proj);
    proofs.lean_proof_package = proof_package(target, manifest.spec.lean_proofs_dir.as_deref());
    let mut subjects = subject_rows(
        &case_entries,
        &eff,
        &disabled,
        &projection_label,
        Some(&oracle_name),
        &static_refusals,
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
            if cell.status == LegCellStatus::StaticRefusalAgree {
                row.static_refusal_domain += 1;
                row.static_refusal_holds += 1;
            } else {
                row.runtime_domain += 1;
                match cell.status {
                    LegCellStatus::Agree => row.runtime_holds += 1,
                    LegCellStatus::Incomplete | LegCellStatus::NotRun => row.inconclusive += 1,
                    _ => row.does_not_hold += 1,
                }
            }
        }
        subjects.push(row);
    }
    case_entries.extend(spec_self_tests(&base_core, &loaded, ledger, repo_root));

    // Evaluate host-side `[[fmt_pattern]]` obligations directly over parsed `SyntaxArena`s.
    let mut fmt_pattern_hits: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if !flow_meta.fmt_pattern.is_empty() {
        for pat in &flow_meta.fmt_pattern {
            let mut matched_cases = Vec::new();
            let target_grammar = pat
                .grammar
                .as_deref()
                .and_then(|gn| base_core.grammars.iter().find(|g| g.name == gn));
            for c in &case_entries {
                if !c.parity_ok || c.outcome_kind == "waived" || c.source.trim().is_empty() {
                    continue;
                }
                let hit = if let Some(g) = target_grammar {
                    let cst = crate::lang::cst::parse_grammar_cst_resilient(g, &c.source);
                    if cst.is_ok() {
                        let policy = crate::lang::fmt::generic::cached_format_policy_for(g);
                        super::patterns::match_fmt_pattern_in_cst(&cst, &policy, pat)
                    } else {
                        false
                    }
                } else {
                    let cst = crate::lang::fmt::parse_kayo_cst(&c.source);
                    if cst.is_ok() {
                        super::patterns::match_fmt_pattern_in_cst(
                            &cst,
                            crate::lang::fmt::kayo_lang_policy(),
                            pat,
                        )
                    } else {
                        false
                    }
                };
                if hit {
                    matched_cases.push(c.id.clone());
                }
            }
            matched_cases.sort();
            fmt_pattern_hits.insert(pat.id.clone(), matched_cases);
        }
    }

    // Statically validate harness-bound World-2 `[[obligation]] query` declarations against driver.
    for spec in &flow_meta.obligation {
        if let Some(qname) = spec.query.as_deref()
            && let Err(msg) = super::patterns::validate_obligation_query_for_driver(
                &base_core,
                qname,
                &flow_report.driver,
            )
        {
            return Err(LangError::Io {
                context: format!("invalid [[obligation]] `{}` in {}", spec.id, target.display()),
                detail: msg,
            });
        }
    }

    let mut obligations = evaluate_obligations_extended(
        &flow_meta.obligation,
        &case_entries,
        &static_refusals,
        &runtime_refusals,
        &fired_rules,
        &fmt_pattern_hits,
        &base_core,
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
                vec![format!("fmt_pattern:{} ({}/{min_req} hits)", pat.id, hits.len())]
            },
        });
    }

    // Reconcile unified `[[waiver]]` entries against the active `[coverage]` universe (including
    // target-relevant proof standing, typo detection, and hub replacement cases/queries).
    let cov_schema = crate::lang::coverage::CoverageSchema::from_program(&base_core);
    let active_universe = cov_schema.obligations_for_config(&flow_meta.coverage);
    let rich_hits = spec_cov.rich.hit_obligation_ids();
    let (mut waived_obligation_ids, mut waiver_rows, waiver_gate_failures) =
        super::patterns::reconcile_waivers_with_cases(
            &base_core,
            &flow_meta.waiver,
            &active_universe,
            &rich_hits,
            &proofs.laws,
            &proofs.lean_theorems,
            &case_entries,
            &loaded.wasm_hooks,
        );

    // Trustless Z3 `Unsat` pruning for uncovered depth-2 rule windows (cached by machine digest +
    // rule pair + z3 version; places proved-unreachable windows into `waived`, NEVER shrinks `total`).
    if flow_meta
        .coverage
        .rule_windows
        .effective_depth(flow_meta.coverage.depth)
        >= 2
        && opts.run_prove
        && z3_available()
    {
        let base_table = base_core.digest_table();
        let z3_tc = crate::lang::cache::detect_external_tools();
        for obl in &active_universe {
            if rich_hits.contains(obl) || waived_obligation_ids.contains(obl) {
                continue;
            }
            if let Some(rest) = obl.strip_prefix("rule_win::")
                && let Some((machine, pair)) = rest.split_once("::")
                && let Some((r1, r2)) = pair.split_once("->")
            {
                let (status, detail) = crate::lang::prove::check_rule_window_reachability_cached(
                    &base_core,
                    &base_table,
                    machine,
                    r1,
                    r2,
                    objects.cache,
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
                        detail: format!("Z3-proved unreachable: {detail}"),
                    });
                }
            }
        }
    }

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
    };

    let target_rel = rel_display(target, repo_root);
    let title = flow_meta
        .audit
        .title
        .clone()
        .unwrap_or_else(|| target_rel.clone());

    let properties = evaluate_flow_properties(&flow_meta.property, &case_entries, &projection_label);

    let mut assertions = Assertions::default();
    assertions.inspect(&spec_label, &base_core, &flow_meta.audit, &proofs, &sources);
    let dir = super::proofs::package_dir(target, manifest.spec.lean_proofs_dir.as_deref());
    let mut report = finalize_audit_report(
        title,
        target_rel,
        rel_display(ledger_path, repo_root),
        projection_label,
        "spec-flow".to_owned(),
        git_head,
        flow_meta,
        opts,
        subjects,
        false,
        corpus_len,
        case_entries,
        coverage,
        mutations,
        curated,
        properties,
        assertions.finish(
            &flow_meta.audit,
            &mut proofs,
            ledger,
            dir.as_deref(),
            objects.cache,
        ),
        proofs,
    );
    report.cache_hits = cache.hits.load(std::sync::atomic::Ordering::Relaxed);
    report.cache_misses = cache.misses.load(std::sync::atomic::Ordering::Relaxed);

    // Attach 4-bucket Depth-1/Depth-2 semantic coverage & unified `[[waiver]]` scorecard row
    // (Invariant I-1: waived obligations stay in `waived` and NEVER shrink `total`).
    let show_semantic_cov = flow_meta.coverage.depth >= 2
        || flow_meta.coverage.fn_branches != crate::lang::coverage::FnBranchMode::Off
        || !flow_meta.waiver.is_empty();
    if show_semantic_cov && !active_universe.is_empty() {
        let total = active_universe.len();
        let passed = active_universe
            .iter()
            .filter(|id| rich_hits.contains(*id))
            .count();
        let waived = active_universe
            .iter()
            .filter(|id| !rich_hits.contains(*id) && waived_obligation_ids.contains(*id))
            .count();
        let uncovered = total.saturating_sub(passed + waived);
        report.axes.push(super::AxisScore::build(
            "coverage",
            "semantic-depth-coverage",
            format!("Semantic Coverage (depth={})", flow_meta.coverage.depth),
            false,
            passed,
            0,
            waived,
            uncovered,
            "coverage",
        ));

        // Enforce `fn_branches = "strict"` on `--gate` and emit actionable `--next` gaps.
        let uncovered_branches: Vec<&String> = active_universe
            .iter()
            .filter(|id| {
                (id.starts_with("fn_arm::") || id.starts_with("fn_if::"))
                    && !rich_hits.contains(*id)
                    && !waived_obligation_ids.contains(*id)
            })
            .collect();
        if flow_meta.coverage.fn_branches == crate::lang::coverage::FnBranchMode::Strict
            && !uncovered_branches.is_empty()
        {
            report.gate_ok = false;
            report.gate_failures.push(format!(
                "Strict fn_branches coverage has {} uncovered branch(es) (e.g. `{}`)",
                uncovered_branches.len(),
                uncovered_branches[0]
            ));
            for bid in uncovered_branches.iter().take(20) {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "semantic-depth-coverage".to_owned(),
                    id: (*bid).clone(),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Strict function branch `{bid}` has 0 corpus hits"),
                    action: format!(
                        "Add a Holds corpus case exercising `{bid}` or declare an explicit `[[waiver]]`"
                    ),
                });
            }
        }

        // Emit actionable `--next` gaps for uncovered depth-2 obligations (capped for readability).
        if flow_meta.coverage.depth >= 2 {
            let uncovered_d2: Vec<&String> = active_universe
                .iter()
                .filter(|id| {
                    (id.starts_with("rule_win::")
                        || id.starts_with("call_edge::")
                        || id.starts_with("effect_edge::")
                        || id.starts_with("syntax_path::")
                        || id.starts_with("bits::"))
                        && !rich_hits.contains(*id)
                        && !waived_obligation_ids.contains(*id)
                })
                .collect();
            for oid in uncovered_d2.iter().take(15) {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "semantic-depth-coverage".to_owned(),
                    id: (*oid).clone(),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Depth-2 obligation `{oid}` has 0 corpus hits"),
                    action: format!(
                        "Add a Holds corpus case exercising `{oid}` or add a justified `[[waiver]]`"
                    ),
                });
            }
        }
    }

    // Surface `Obligation × Leg` differential blind spots directly in `--next` (zero extra eval!).
    for spot in report.coverage.obligation_leg_blind_spots.iter().take(10) {
        report.gaps.push(super::GapItem {
            severity: super::GapSeverity::Coverage,
            axis: "differential-coverage".to_owned(),
            id: format!("leg-blindspot:{}", spot.obligation_id),
            file: Some(rel_display(target, repo_root)),
            summary: format!(
                "Obligation `{}` covered on core-eval (e.g. {}) has 0 Agree hits on leg(s): {}",
                spot.obligation_id,
                spot.witness_cases.join(", "),
                spot.uncovered_legs.join(", "),
            ),
            action: format!(
                "Investigate why leg(s) [{}] do not Agree on `{}` witness case(s)",
                spot.uncovered_legs.join(", "),
                spot.obligation_id,
            ),
        });
    }

    for wf in waiver_gate_failures {
        report.gate_ok = false;
        report.gate_failures.push(wf.clone());
        report.gaps.push(super::GapItem {
            severity: super::GapSeverity::Hygiene,
            axis: "waivers".to_owned(),
            id: "waiver-audit".to_owned(),
            file: Some(rel_display(target, repo_root)),
            summary: wf,
            action: "Update or remove the stale/auto-lapsed `[[waiver]]` in hillclimb.toml"
                .to_owned(),
        });
    }

    // Deterministic seeded Generated Differential Fuzzing axis (1,024 generated well-typed,
    // mutation-corrupted, and alpha-renamed programs across spec-Native + Rust core/native/lean).
    if manifest.spec.driver == "source"
        && manifest.oracle.kind == "kayo-dsl"
        && !opts.legs.is_empty()
    {
        let eval_fn = manifest
            .spec
            .eval
            .as_deref()
            .unwrap_or("eval_kayo_source");
        let fuzz_summary = super::fuzz::run_generated_differential_fuzz(
            &base_core,
            eval_fn,
            &loaded.wasm_hooks,
            &cache,
        )?;
        report.axes.push(super::AxisScore::build(
            "checks",
            "generated-fuzz",
            format!(
                "Generated Differential Fuzzing (seed 0x{:x})",
                fuzz_summary.seed
            ),
            true,
            fuzz_summary.passed,
            fuzz_summary.failed,
            0,
            0,
            "overview",
        ));
        for fail in &fuzz_summary.failures {
            report.soundness_ok = false;
            report.gate_ok = false;
            report.soundness_failures.push(fail.clone());
            report.gate_failures.push(fail.clone());
            report.gaps.push(super::GapItem {
                severity: super::GapSeverity::Soundness,
                axis: "generated-fuzz".to_owned(),
                id: "generated-differential-fuzz".to_owned(),
                file: Some(rel_display(target, repo_root)),
                summary: fail.clone(),
                action: "Fix differential or type-soundness mismatch exposed by generated fuzzer"
                    .to_owned(),
            });
        }
        report.fuzz = Some(fuzz_summary);
        report.cache_hits = cache.hits.load(std::sync::atomic::Ordering::Relaxed);
        report.cache_misses = cache.misses.load(std::sync::atomic::Ordering::Relaxed);
    }

    let spec_root = crate::lang::flow::resolve_spec_root_dir(target, &manifest);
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
                && c.outcome_kind != "waived"
                && crate::lang::parser::parse_cst(&c.source).is_ok()
        })
        .map(|c| (c.id.clone(), c.source.clone()))
        .collect();
    let transform_summary = audit_core_transforms(
        &base_core,
        spec_cov.case_dep_sets.len(),
        &spec_root,
        flow_meta.audit.require_fmt,
        &valid_corpus_sources,
    );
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
        "overview",
    ));
    for fail in &transform_summary.failures {
        report.soundness_ok = false;
        report.gate_ok = false;
        report.soundness_failures.push(fail.clone());
        report.gate_failures.push(fail.clone());
        report.gaps.push(super::GapItem {
            severity: super::GapSeverity::Soundness,
            axis: "transforms".to_owned(),
            id: "digest-invariance".to_owned(),
            file: Some(rel_display(target, repo_root)),
            summary: fail.clone(),
            action: "Fix canonical Core-IR hashing or blast-radius isolation regression".to_owned(),
        });
    }
    report.transforms = Some(transform_summary);

    // Attach 5-axis Formatter & Lint Completeness (`FMT-2`) axis + `--next` gaps + `--gate`.
    if let Some(fc) = fmt_completeness {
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
        let uncovered_checks = total_checks.saturating_sub(passed_checks);
        report.axes.push(super::AxisScore::build(
            "coverage",
            "fmt-completeness",
            format!("Formatter & Lint Completeness ({})", fc.mode),
            false,
            passed_checks,
            0,
            0,
            uncovered_checks,
            "coverage",
        ));
        if flow_meta.audit.require_fmt_completeness {
            for c in &fc.missing_constructs {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-completeness".to_owned(),
                    id: format!("fmt-construct:{c}"),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("CST construct `{c}` has 0 dirty-to-clean `fmt` corpus hits"),
                    action: format!("Add a messy->canonical pair exercising `{c}` in `corpus/fmt/`"),
                });
            }
            for s in &fc.missing_slots {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-completeness".to_owned(),
                    id: format!("fmt-slot:{s}"),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Formatting slot/directive `{s}` has 0 `fmt` corpus hits"),
                    action: format!("Add a `corpus/fmt/` case exercising `{s}`"),
                });
            }
            for p in &fc.missing_pairs {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-completeness".to_owned(),
                    id: format!("fmt-pair:{p}"),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Token-boundary spacing class `{p}` has 0 dirty-to-clean `fmt` hits"),
                    action: format!("Add a messy->canonical `corpus/fmt/` pair exercising `{p}`"),
                });
            }
            for l in &fc.missing_lint_checks {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-completeness".to_owned(),
                    id: format!("fmt-lint:{l}"),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Lint completeness check `{l}` is uncovered"),
                    action: format!("Add a `corpus/fmt/` case covering `{l}`"),
                });
            }
            for m in &fc.survived_mutants {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-completeness".to_owned(),
                    id: m.clone(),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Formatter mutant `{m}` survived `corpus/fmt/`"),
                    action: format!("Pin a dirty->canonical `corpus/fmt/` pair that kills `{m}`"),
                });
            }
            if uncovered_checks > 0 {
                report.gate_ok = false;
                report.gate_failures.push(format!(
                    "Formatter & lint completeness ({passed_checks}/{total_checks}) has {uncovered_checks} gap(s) (constructs {}/{}, slots {}/{}, pairs {}/{}, lints {}/{}, mutants {}/{})",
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
        // 2D Formatter & Grammar Completeness axis (trivia shapes, directive x trivia,
        // positive resolved LR(1) conflict cells, and formable merge hazards).
        let total_2d = fc.trivia_shapes_total
            + fc.directive_trivia_total
            + fc.lr_conflicts_total
            + fc.merge_hazards_total;
        let passed_2d = fc.trivia_shapes_hit
            + fc.directive_trivia_hit
            + fc.lr_conflicts_hit
            + fc.merge_hazards_hit;
        let uncovered_2d = total_2d.saturating_sub(passed_2d);
        if total_2d > 0 {
            report.axes.push(super::AxisScore::build(
                "coverage",
                "fmt-2d",
                format!("Formatter & Grammar 2D ({})", fc.mode),
                false,
                passed_2d,
                0,
                0,
                uncovered_2d,
                "coverage",
            ));
            for sh in &fc.missing_trivia_shapes {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-2d".to_owned(),
                    id: format!("fmt-trivia:{sh}"),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Trivia shape `{sh}` has 0 formatter corpus hits"),
                    action: format!("Add a corpus case exercising trivia shape `{sh}`"),
                });
            }
            for dt in &fc.missing_directive_trivia {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-2d".to_owned(),
                    id: dt.clone(),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("2D formatter cell `{dt}` has 0 corpus hits"),
                    action: format!("Add a corpus case exercising `{dt}`"),
                });
            }
            for lr in &fc.missing_lr_conflicts {
                let action = fc.lr_conflict_skeletons.get(lr).map_or_else(
                    || format!("Add a corpus case exercising precedence/associativity `{lr}`"),
                    |skel| {
                        format!(
                            "Add a corpus case exercising `{lr}` (minimal LR(1) token skeleton: `{skel}`)"
                        )
                    },
                );
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-2d".to_owned(),
                    id: format!("fmt-lr:{lr}"),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Resolved LR(1) conflict `{lr}` has 0 corpus hits"),
                    action,
                });
            }
            for mh in &fc.missing_merge_hazards {
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Coverage,
                    axis: "fmt-2d".to_owned(),
                    id: format!("fmt-hazard:{mh}"),
                    file: Some(rel_display(target, repo_root)),
                    summary: format!("Token merge hazard `{mh}` has 0 formatter corpus hits"),
                    action: format!("Add a corpus case exercising multi-char hazard `{mh}`"),
                });
            }
        }

        // Strict Soundness axis for the 5 Universal Metamorphic Formatter Operators.
        if fc.metamorphic_total > 0 {
            let meta_failed = fc.metamorphic_total.saturating_sub(fc.metamorphic_passed);
            report.axes.push(super::AxisScore::build(
                "checks",
                "fmt-metamorphic",
                format!("Universal Metamorphic Formatter Operators ({})", fc.mode),
                true,
                fc.metamorphic_passed,
                meta_failed,
                0,
                0,
                "overview",
            ));
            for fail in &fc.metamorphic_failures {
                report.soundness_ok = false;
                report.gate_ok = false;
                report.soundness_failures.push(fail.clone());
                report.gate_failures.push(fail.clone());
                report.gaps.push(super::GapItem {
                    severity: super::GapSeverity::Soundness,
                    axis: "fmt-metamorphic".to_owned(),
                    id: "fmt-metamorphic".to_owned(),
                    file: Some(rel_display(target, repo_root)),
                    summary: fail.clone(),
                    action: "Fix universal metamorphic formatter invariant regression".to_owned(),
                });
            }
        }

        report.fmt_completeness = Some(Box::new(fc));
    }
    report.gaps.sort_by(|a, b| {
        a.severity
            .cmp(&b.severity)
            .then_with(|| a.axis.cmp(&b.axis))
            .then_with(|| a.id.cmp(&b.id))
    });
    Ok(report)
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "runs all native Core-IR, sensitivity, Spec-EMI, metamorphic cache, comment, fmt, perturbation, and differential CST checks"
)]
fn audit_core_transforms(
    base_core: &crate::lang::core_ir::CoreProgram,
    case_depsets_recorded: usize,
    spec_root: &Path,
    require_fmt_fixed_point: bool,
    valid_corpus_sources: &[(String, String)],
) -> super::TransformAuditSummary {
    let base_table = base_core.digest_table();
    let mut failures = Vec::new();
    let mut passed = 0_usize;
    let mut total = 4_usize;

    // 1. World-1 digest matches sealed CoreDigestTable.
    if base_core.semantic_digest == base_table.world1_digest.to_string() {
        passed += 1;
    } else {
        failures.push(
            "world1-digest-mismatch: CoreProgram::semantic_digest disagrees with CoreDigestTable"
                .to_owned(),
        );
    }

    // 2. World-2 test insertion leaves World-1 digests invariant.
    let mut tests_w2 = base_core.tests.clone();
    tests_w2.insert(
        0,
        crate::lang::core_ir::TestDecl {
            name: "__query_dependency_probe".to_owned(),
            hook_binds: Vec::new(),
            body: crate::lang::core_ir::Expr::Unit(crate::lang::core_ir::CoreTy::Unit),
        },
    );
    let with_w2 = base_core
        .with_tests(tests_w2)
        .unwrap_or_else(|_| base_core.clone());
    if with_w2.digest_table() == base_table {
        passed += 1;
    } else {
        failures.push(
            "world2-isolation: inserting a World-2 test changed World-1 digests".to_owned(),
        );
    }

    // 3. Reversing top-level `fns` order leaves every DefDigest and world1_digest invariant.
    let reversed = base_core
        .try_reseal(|draft| draft.fns.reverse())
        .unwrap_or_else(|_| base_core.clone());
    if reversed.digest_table() == base_table {
        passed += 1;
    } else {
        failures.push(
            "decl-order-invariance: reordering CoreProgram::fns changed digests".to_owned(),
        );
    }

    // 4. Appending an isolated function has zero blast-radius leak onto pre-existing defs.
    let appended = base_core
        .try_reseal(|draft| {
            draft.fns.push(crate::lang::core_ir::FnDecl {
                name: "__isolated_rule_probe".to_owned(),
                origin: crate::lang::core_ir::FnOrigin::Source,
                type_params: Vec::new(),
                is_partial: false,
                decreases: None,
                requires: None,
                params: Vec::new(),
                ret_ty: crate::lang::core_ir::TypeExpr::Unit,
                body: crate::lang::core_ir::Expr::Unit(crate::lang::core_ir::CoreTy::Unit),
            });
        })
        .unwrap_or_else(|_| base_core.clone());
    let report =
        crate::lang::transform::measure_blast_radius(&base_table, &appended.digest_table());
    if report.unchanged.len() == base_table.defs.len() {
        passed += 1;
    } else {
        failures.push(format!(
            "blast-radius-leak: appending an isolated fn perturbed {} pre-existing defs",
            base_table.defs.len().saturating_sub(report.unchanged.len())
        ));
    }

    // 5..7. Source-level whitespace, comment & `kayo fmt` invariance checks over `[spec]` files.
    let mut spec_kayo_files = Vec::new();
    if let Ok(entries) = std::fs::read_dir(spec_root) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) == Some("kayo") {
                spec_kayo_files.push(path);
            }
        }
    }
    spec_kayo_files.sort();
    if !spec_kayo_files.is_empty() {
        // 5. `prepend_comment` leaves `canon_surface` bit-for-bit invariant.
        total += 1;
        let mut comment_inv_ok = true;
        for file in &spec_kayo_files {
            if let Ok(src) = std::fs::read_to_string(file) {
                let commented =
                    crate::lang::transform::prepend_comment(&src, "ca-transform-probe");
                match (
                    crate::lang::hash::canon_surface_source(&src),
                    crate::lang::hash::canon_surface_source(&commented),
                ) {
                    (Ok(a), Ok(b)) if a == b => {}
                    _ => {
                        comment_inv_ok = false;
                        failures.push(format!(
                            "comment-invariance: prepending a comment altered canon_surface of `{}`",
                            file.display()
                        ));
                    }
                }
            }
        }
        if comment_inv_ok {
            passed += 1;
        }

        // 6. Every `[spec]` file satisfies all 5 CST `kayo fmt` invariants (and canonical fixed
        // point when `[hillclimb] require_fmt = true`).
        total += 1;
        let mut fmt_spec_ok = true;
        for file in &spec_kayo_files {
            if let Ok(src) = std::fs::read_to_string(file) {
                match crate::lang::fmt::format_source_with_lints(&src) {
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
        }
        if fmt_spec_ok {
            passed += 1;
        }

        // 7. Full-corpus seeded whitespace + blank-line + comment-injection perturbation check:
        // perturbing indentation, horizontal spacing, and blank lines across ALL `[spec]` files
        // AND ALL valid `.kayo` corpus cases preserves `canon_surface` AND converges to the exact
        // same `blake3(fmt(src))` (`FMT-2` Axis 5).
        total += 1;
        let mut ws_meta_ok = true;
        for file in &spec_kayo_files {
            if let Ok(src) = std::fs::read_to_string(file) {
                let perturbed = perturb_safe_whitespace(&src);
                match (
                    crate::lang::fmt::format_source(&src),
                    crate::lang::fmt::format_source(&perturbed),
                    crate::lang::hash::canon_surface_source(&src),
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
                    crate::lang::hash::canon_surface_source(&src),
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
        }
        if ws_meta_ok {
            passed += 1;
        }

        // 7b. Dynamic CRLF invariance + cleanup (`sort_imports`, `expand_smashed_lines`,
        // `format_range`) invariants (`FMT-16`, zero checked-in CRLF files in git).
        total += 1;
        let mut cleanup_crlf_ok = true;
        for file in &spec_kayo_files {
            if let Ok(src) = std::fs::read_to_string(file) {
                let crlf = crate::lang::fmt::synthesize_crlf(&src);
                match (
                    crate::lang::fmt::format_source(&src),
                    crate::lang::fmt::format_source(&crlf),
                ) {
                    (Ok(lf_out), Ok(crlf_out))
                        if lf_out == crlf_out && !crlf_out.contains('\r') => {}
                    _ => {
                        cleanup_crlf_ok = false;
                        failures.push(format!(
                            "crlf-invariance: `{}` diverged between LF and synthesized CRLF",
                            file.display()
                        ));
                    }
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
        // parity against live `syntax.kayo` across ALL `[spec]` AND ALL valid corpus files!
        if let Some(kayo_lang_g) = base_core
            .grammars
            .iter()
            .find(|g| g.name == "KayoLang" && g.format.is_some())
        {
            total += 1;
            let mut cst_parity_ok = true;
            let live_digest = crate::lang::fmt::kayo_tables::grammar_tables_digest(kayo_lang_g);
            if live_digest != crate::lang::fmt::kayo_lang_tables_digest() {
                cst_parity_ok = false;
                failures.push(
                    "aot-tables-freshness: kayo_lang_tables.bin is stale relative to syntax.kayo"
                        .to_owned(),
                );
            }
            let mut parity_sources: Vec<(String, String)> = Vec::new();
            for file in &spec_kayo_files {
                if let Ok(src) = std::fs::read_to_string(file) {
                    parity_sources.push((file.display().to_string(), src));
                }
            }
            for (cid, src) in valid_corpus_sources {
                parity_sources.push((cid.clone(), src.clone()));
            }
            for (label, sample) in &parity_sources {
                if !cst_parity_ok {
                    break;
                }
                let gen_cst = crate::lang::cst::parse_grammar_cst_with_options(kayo_lang_g, sample, false);
                if !gen_cst.is_ok() || gen_cst.arena.full_text() != *sample {
                    cst_parity_ok = false;
                    failures.push(format!(
                        "syntax-kayo-lossless-cst: `{label}` failed lossless parse under syntax.kayo"
                    ));
                    break;
                }
                match (
                    crate::lang::fmt::format_source(sample),
                    crate::lang::cst::format_grammar_source(kayo_lang_g, sample),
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

    // 8. Digest-Sensitivity across World-1 (fn, const, grammar production & token) and World-2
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

    // 9. Spec-EMI & World-2 invalidation check: dead-branch edits hit CaseDepSet cache while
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
        let tc = crate::lang::cache::ToolchainId::dev();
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
        let cold = outcomes.batch("transform-probe", CompareLeg::CoreEval, &[b"k"], || {
            clean.clone()
        });
        let warm = outcomes.batch("transform-probe", CompareLeg::CoreEval, &[b"k"], || {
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
        let mut failures = Vec::new();
        let mut resolved: Vec<(&str, &str)> = Vec::new();
        for cid in &spec.cases {
            if let Some(entry) = by_id.get(cid.as_str()) {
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
                            .get(&format!("{prefix}kayo-dsl-fmt"))?
                            .output
                            .as_deref()
                    });
                if let Some(value) = value {
                    resolved.push((cid.as_str(), value));
                } else {
                    failures.push(format!("missing {proj} output for {cid}"));
                }
            } else {
                failures.push(format!("missing case `{cid}` in flow"));
            }
        }
        let min_cases = if spec.relation == PropertyRelation::FixedPoint {
            1
        } else {
            2
        };
        if resolved.len() < min_cases && failures.is_empty() {
            failures.push(format!("property requires at least {min_cases} case(s)"));
        } else if failures.is_empty() {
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
        let holds = failures.is_empty();
        out.push(FlowPropertyResult {
            name: spec.name.clone(),
            description: spec.description.clone(),
            projection: proj,
            relation: spec.relation,
            cases: spec.cases.clone(),
            holds,
            failures,
        });
    }
    out
}

fn disabled_reason(source: LegsSource, flow: bool) -> NotRunReason {
    match source {
        LegsSource::Default if flow => NotRunReason::DisabledByManifest,
        LegsSource::Fast => NotRunReason::FastMode,
        _ => NotRunReason::DisabledByCli,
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
                if static_ids.contains(&case.id) {
                    row.static_refusal_domain += 1;
                } else {
                    row.runtime_domain += 1;
                }
                if case.outcome_kind == "waived" {
                    row.waived += 1;
                    continue;
                }
                match cell.status {
                    LegCellStatus::Agree => row.runtime_holds += 1,
                    LegCellStatus::StaticRefusalAgree => row.static_refusal_holds += 1,
                    LegCellStatus::Disagree | LegCellStatus::Error => row.does_not_hold += 1,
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

fn spec_self_tests(
    core: &crate::lang::core_ir::CoreProgram,
    loaded: &LoadedFlowSpec,
    ledger: &ReviewLedger,
    root: Option<&Path>,
) -> Vec<CaseAuditEntry> {
    let results =
        compare_tests_with_timeout(core, &CompareLeg::CANONICAL, &loaded.wasm_hooks, 30);
    results
        .into_iter()
        .zip(loaded.self_test_sources())
        .map(|((name, outcomes), (id, path, source))| {
            let reference = &outcomes[&CompareLeg::CoreEval];
            let (outcome_kind, outcome_summary) = describe_canonical_outcome(reference);
            let legs: BTreeMap<_, _> = outcomes
                .iter()
                .map(|(&leg, out)| {
                    let verdict = judge_leg(leg, reference, out);
                    let output = describe_canonical_outcome(out).1;
                    (
                        leg.as_str().to_owned(),
                        LegCell::from_verdict(&verdict, Some(output)),
                    )
                })
                .collect();
            CaseAuditEntry {
                review: reconcile_case(&id, &path, &source, ledger, root),
                id,
                path: rel_display(&path, root),
                group_key: "spec-self-tests".to_owned(),
                group_label: "Specification self-tests".to_owned(),
                description: name,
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
        .collect()
}

#[expect(clippy::too_many_arguments, reason = "evaluates classic + query + fmt_pattern obligations")]
pub(super) fn evaluate_obligations_extended(
    specs: &[ObligationSpec],
    cases: &[CaseAuditEntry],
    static_refusals: &BTreeMap<String, Vec<String>>,
    runtime_refusals: &BTreeMap<String, Vec<String>>,
    fired_rules: &BTreeSet<String>,
    fmt_pattern_hits: &BTreeMap<String, Vec<String>>,
    base_core: &crate::lang::core_ir::CoreProgram,
    wasm_hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> Vec<ObligationRow> {
    let holding_cases: BTreeSet<&str> = cases
        .iter()
        .filter(|c| c.parity_ok)
        .map(|c| c.id.as_str())
        .collect();
    let mut out = Vec::with_capacity(specs.len());
    for spec in specs {
        let mut matched = Vec::new();
        let mut missing = Vec::new();

        if let Some(qname) = spec.query.as_deref() {
            let (_, q_matched, q_missing) = super::patterns::evaluate_query_obligation(
                base_core,
                qname,
                &spec.cases,
                spec.min_hits.unwrap_or(1),
                cases,
                wasm_hooks,
            );
            matched.extend(q_matched);
            missing.extend(q_missing);
        } else {
            for cid in &spec.cases {
                if holding_cases.contains(cid.as_str()) {
                    matched.push(format!("case:{cid}"));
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
                }
            } else {
                missing.push(format!(
                    "fmt_pattern:{fp_id} ({}/{min_req} hits)",
                    hits.len()
                ));
            }
        }
        for code in &spec.refusals {
            if let Some(list) = static_refusals
                .get(code)
                .or_else(|| runtime_refusals.get(code))
                && !list.is_empty()
            {
                matched.push(format!("refusal:{code} ({})", list[0]));
            } else {
                missing.push(format!("refusal:{code}"));
            }
        }
        for rule in &spec.rules {
            if fired_rules.contains(rule) {
                matched.push(format!("rule:{rule}"));
            } else {
                missing.push(format!("rule:{rule}"));
            }
        }
        let reached = missing.is_empty() && !matched.is_empty();
        if matched.is_empty() && missing.is_empty() {
            missing.push("no criteria declared".to_owned());
        }
        out.push(ObligationRow {
            id: spec.id.clone(),
            category: spec.category.clone(),
            description: spec.description.clone(),
            reached,
            matched,
            missing,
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
    let holding_cases: BTreeSet<&str> = cases
        .iter()
        .filter(|c| c.parity_ok)
        .map(|c| c.id.as_str())
        .collect();
    let mut out = Vec::with_capacity(specs.len());
    for spec in specs {
        let mut matched = Vec::new();
        let mut missing = Vec::new();
        for cid in &spec.cases {
            if holding_cases.contains(cid.as_str()) {
                matched.push(format!("case:{cid}"));
            } else {
                missing.push(format!("case:{cid}"));
            }
        }
        for code in &spec.refusals {
            if let Some(list) = static_refusals
                .get(code)
                .or_else(|| runtime_refusals.get(code))
                && !list.is_empty()
            {
                matched.push(format!("refusal:{code} ({})", list[0]));
            } else {
                missing.push(format!("refusal:{code}"));
            }
        }
        for rule in &spec.rules {
            if fired_rules.contains(rule) {
                matched.push(format!("rule:{rule}"));
            } else {
                missing.push(format!("rule:{rule}"));
            }
        }
        let reached = missing.is_empty() && !matched.is_empty();
        if matched.is_empty() && missing.is_empty() {
            missing.push("no criteria declared".to_owned());
        }
        out.push(ObligationRow {
            id: spec.id.clone(),
            category: spec.category.clone(),
            description: spec.description.clone(),
            reached,
            matched,
            missing,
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
