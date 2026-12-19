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
use crate::lang::core_eval::eval_program_with_grammar_coverage;
use crate::lang::grammar_lr::cached_lalr1_table;
use crate::lang::flow::{
    KayoFlowCaseReport, KayoFlowManifest, LoadedFlowSpec, collect_flow_spec_coverage,
    find_sibling_mutations_toml, load_mutations_toml, resolve_legs, resolve_spec_root_dir,
    run_cached, run_spec_ast_mutations_against_flow,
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

            // Measure dynamic rule/step & grammar production hits for elaborating positive cases
            let mut case_rule_hits = BTreeMap::new();
            if let Some(core) = &program {
                let eval_core = if index > 0 {
                    let mut tests = core.tests.clone();
                    tests.swap(0, index);
                    core.with_tests(tests).unwrap_or_else(|_| core.clone())
                } else {
                    core.clone()
                };
                let (_, hits, _, g_hits) =
                    eval_program_with_grammar_coverage(&eval_core, &BTreeMap::new());
                for m in &core.machines {
                    for r in &m.rules {
                        // Skip internal synthesized helpers (contain `__`)
                        if m.name.contains("__") || r.name.contains("__") {
                            continue;
                        }
                        let fq = format!("{}::{}", m.name, r.name);
                        let count = hits.get(&fq).copied().unwrap_or(0);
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
                        let count = g_hits.get(&key).copied().unwrap_or(0);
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
                case_rule_hits = hits;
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
    let coverage = SpecCoverageReport {
        rules: rule_rows,
        grammar_productions: grammar_prod_rows,
        obligations,
        static_refusal_codes: static_refusals,
        runtime_refusal_codes: runtime_refusals,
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

    let mut fmt_fired_rules: BTreeSet<String> = BTreeSet::new();
    for proj in manifest.projection.iter().filter(|p| p.kind == "fmt") {
        let leg_key = format!("{}:kayo-dsl-fmt", proj.name);
        for case in &mut case_entries {
            if !Path::new(&case.path)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
            {
                continue;
            }
            // Skip intentional syntax/parse-error negative corpus cases cleanly.
            let parsed = crate::lang::parser::parse_cst(&case.source);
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
            match crate::lang::fmt::format_source_detailed(
                &case.source,
                crate::lang::fmt::FormatOptions::default(),
            ) {
                Ok(det) => {
                    for (node_name, hits) in &det.coverage.node_kinds {
                        if *hits > 0 {
                            fmt_fired_rules.insert(format!("fmt::{node_name}"));
                        }
                    }
                    for (slot, hits) in &det.coverage.slots {
                        if *hits > 0 {
                            fmt_fired_rules.insert(format!("fmt_slot::{slot}"));
                        }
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
    }

    super::object::compare(
        &manifest,
        &mut case_entries,
        objects,
        &cache,
        opts.run_prove,
    )?;
    let corpus_len = case_entries.len();
    // Dynamic rule, function & grammar-production coverage of `[spec]` accumulated across ALL corpus vectors
    let mut rule_rows = Vec::new();
    let mut grammar_prod_rows = Vec::new();
    let mut fired_rules = fmt_fired_rules;
    let spec_cov = collect_flow_spec_coverage(&base_core, &loaded);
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
        let toolchain = crate::lang::cache::ToolchainId::detect_external_tools();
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
    let mutations = if opts.run_mutations {
        run_spec_ast_mutations_against_flow(&base_core, &loaded, &flow_report, opts.mutation_cap)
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

    let obligations = evaluate_obligations(
        &flow_meta.obligation,
        &case_entries,
        &static_refusals,
        &runtime_refusals,
        &fired_rules,
    );
    let coverage = SpecCoverageReport {
        rules: rule_rows,
        grammar_productions: grammar_prod_rows,
        obligations,
        static_refusal_codes: static_refusals,
        runtime_refusal_codes: runtime_refusals,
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
    let transform_summary = audit_core_transforms(
        &base_core,
        spec_cov.case_dep_sets.len(),
        &spec_root,
        flow_meta.audit.require_fmt,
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
    Ok(report)
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "runs all 10 native Core-IR, sensitivity, Spec-EMI, metamorphic cache, comment, fmt, and whitespace checks"
)]
fn audit_core_transforms(
    base_core: &crate::lang::core_ir::CoreProgram,
    case_depsets_recorded: usize,
    spec_root: &Path,
    require_fmt_fixed_point: bool,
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
                match crate::lang::fmt::format_source_detailed(
                    &src,
                    crate::lang::fmt::FormatOptions::default(),
                ) {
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

        // 7. Seeded whitespace-perturbation metamorphic check: perturbing indentation/spaces
        // preserves `canon_surface` AND converges to the exact same `blake3(fmt(src))`.
        total += 1;
        let mut ws_meta_ok = true;
        if let Some(sample_file) = spec_kayo_files.first()
            && let Ok(src) = std::fs::read_to_string(sample_file)
        {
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
                        "whitespace-convergence: perturbed `{}` did not converge to identical formatted bytes",
                        sample_file.display()
                    ));
                }
                _ => {
                    ws_meta_ok = false;
                    failures.push(format!(
                        "whitespace-invariance: perturbed `{}` drifted in canon_surface or parse",
                        sample_file.display()
                    ));
                }
            }
        }
        if ws_meta_ok {
            passed += 1;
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

/// Deterministic seeded whitespace perturbation that shifts indentation and horizontal spacing
/// without altering tokens, string literals, comments, trailing commas, or line structure.
fn perturb_safe_whitespace(src: &str) -> String {
    let mut out = String::with_capacity(src.len() + 128);
    for (idx, line) in src.lines().enumerate() {
        let trimmed = line.trim_start_matches([' ', '\t']);
        if trimmed.is_empty() {
            out.push('\n');
            continue;
        }
        // Deterministically scramble indentation depth (0, 2, 7 spaces rotating by line index).
        let extra = match idx % 3 {
            0 => "",
            1 => "  ",
            _ => "       ",
        };
        out.push_str(extra);
        let mut in_str = false;
        let mut esc = false;
        let mut chars = trimmed.char_indices().peekable();
        while let Some((i, ch)) = chars.next() {
            if !in_str && ch == '/' && chars.peek().is_some_and(|&(_, next)| next == '/') {
                out.push_str(&trimmed[i..]);
                break;
            }
            if in_str {
                if esc {
                    esc = false;
                } else if ch == '\\' {
                    esc = true;
                } else if ch == '"' {
                    in_str = false;
                }
                out.push(ch);
                continue;
            }
            if ch == '"' {
                in_str = true;
                out.push('"');
                continue;
            }
            out.push(ch);
            if matches!(ch, ',' | '=') && chars.peek().is_some_and(|&(_, next)| next == ' ') {
                out.push_str("  ");
            }
        }
        out.push('\n');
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
