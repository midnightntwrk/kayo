#![forbid(unsafe_code)]
//! Corpus-mode and spec-driven external-driver audit pipelines, flow properties, and obligations.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::finalize::finalize_audit_report;
use super::proofs::{run_corpus_proofs, run_single_core_proof};
use super::review::{ReviewLedger, reconcile_case};
use super::{
    AuditOptions, AuditReport, CaseAuditEntry, CuratedMutationRow, CuratedMutationSummary,
    FlowAuditMetadata, FlowPropertyResult, FlowPropertySpec, ObligationRow, ObligationSpec,
    ProofAuditSummary, PropertyRelation, RuleCoverageRow, SpecCoverageReport, SubjectRow,
    format_projection_label,
};
use crate::lang::LangError;
use crate::lang::check::check_and_elaborate;
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, CompareReport, LegVerdict, RefusalPhase, compare_cases,
    load_kayo_cases,
};
use crate::lang::core_eval::eval_program_with_coverage;
use crate::lang::flow::{
    KayoFlowCaseReport, collect_flow_spec_coverage, find_sibling_mutations_toml,
    load_mutations_toml, resolve_spec_root_dir, run_kayo_flow, run_kayo_flow_mutations,
    run_spec_ast_mutations_against_flow,
};
use crate::lang::hillclimb::{MutationKillReport, run_core_ir_mutations};
use crate::lang::parser::parse_program;
use crate::lang::prove::z3_available;

#[expect(clippy::too_many_arguments, clippy::too_many_lines, reason = "runs all corpus audit passes in one clean pipeline")]
pub(super) fn run_kayo_corpus_audit(
    target: &Path,
    ledger_path: &Path,
    ledger: &ReviewLedger,
    flow_meta: &FlowAuditMetadata,
    curated: Option<CuratedMutationSummary>,
    repo_root: Option<&Path>,
    git_head: Option<String>,
    opts: &AuditOptions,
) -> Result<AuditReport, LangError> {
    let raw_cases = load_kayo_cases(target)?;
    let compare = compare_cases(&raw_cases, &opts.legs);

    let mutations = if opts.run_mutations {
        run_core_ir_mutations(&raw_cases, opts.mutation_cap)
    } else {
        MutationKillReport::default()
    };

    let proofs = if opts.run_prove {
        run_corpus_proofs(&raw_cases, &compare, flow_meta.audit.grammar_class)
    } else {
        ProofAuditSummary {
            z3_available: z3_available(),
            ..ProofAuditSummary::default()
        }
    };

    // Index per-case mutation kills & survivors
    let mut killed_by_case: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for tag in &mutations.killed_tags {
        if let Some((cid, rest)) = tag.split_once("::") {
            killed_by_case
                .entry(cid.to_owned())
                .or_default()
                .push(rest.to_owned());
        }
    }
    let mut survived_by_case: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for tag in &mutations.survived {
        if let Some((cid, rest)) = tag.split_once("::") {
            survived_by_case
                .entry(cid.to_owned())
                .or_default()
                .push(rest.to_owned());
        }
    }

    // Dynamic rule/step execution coverage + observed refusal codes
    let mut rule_rows = Vec::new();
    let mut static_refusals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut runtime_refusals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut fired_rule_names: BTreeSet<String> = BTreeSet::new();

    let mut case_entries = Vec::with_capacity(raw_cases.len());
    for ((id, abs_path, src), cmp_case) in raw_cases.iter().zip(compare.cases.iter()) {
        if let CanonicalOutcome::Refused { code, phase } = &cmp_case.reference {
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

        // Measure dynamic rule/step hits for elaborating positive cases
        let mut case_rule_hits = BTreeMap::new();
        if !matches!(
            cmp_case.reference,
            CanonicalOutcome::Refused {
                phase: RefusalPhase::Static,
                ..
            }
        ) && let Ok(prog) = parse_program(src)
            && let Ok(core) = check_and_elaborate(&prog)
        {
            let (_, hits) = eval_program_with_coverage(&core, &BTreeMap::new());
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
            case_rule_hits = hits;
        }

        let rev_info = reconcile_case(id, abs_path, src, ledger, repo_root);
        let (group_key, group_label) = classify_case_group(id, abs_path, flow_meta);
        let desc = extract_first_comment(src);
        let (outcome_kind, outcome_summary) = describe_canonical_outcome(&cmp_case.reference);
        let mut leg_map = BTreeMap::new();
        let mut parity_ok = true;
        for (lname, verdict) in &cmp_case.legs {
            let (lbl, ok) = describe_leg_verdict(verdict);
            leg_map.insert(lname.clone(), lbl);
            if !ok {
                parity_ok = false;
            }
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
            mutants_killed: killed_by_case.remove(id).unwrap_or_default(),
            mutants_survived: survived_by_case.remove(id).unwrap_or_default(),
            rule_hits: case_rule_hits,
            review: rev_info,
            source: src.clone(),
        });
    }

    let projection_label = format_projection_label(flow_meta, "CanonicalOutput");
    let subjects = build_compare_subject_rows(&compare, &projection_label);
    let obligations = evaluate_obligations(
        &flow_meta.obligation,
        &case_entries,
        &static_refusals,
        &runtime_refusals,
        &fired_rule_names,
    );
    let coverage = SpecCoverageReport {
        rules: rule_rows,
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
        case_entries,
        coverage,
        mutations,
        curated,
        properties,
        proofs,
    ))
}

#[expect(clippy::too_many_arguments, clippy::too_many_lines, reason = "audits spec-driven .kayo FLOW.toml flows (spec vs corpus vs oracle)")]
pub(super) fn run_external_driver_audit(
    target: &Path,
    ledger_path: &Path,
    ledger: &ReviewLedger,
    flow_meta: &FlowAuditMetadata,
    mut curated: Option<CuratedMutationSummary>,
    repo_root: Option<&Path>,
    git_head: Option<String>,
    opts: &AuditOptions,
) -> Result<AuditReport, LangError> {
    let (manifest, loaded, flow_report) = run_kayo_flow(target, None, None)?;
    let base_core = check_and_elaborate(&loaded.base_program)?;
    let spec_label = loaded
        .entry_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(&flow_report.driver)
        .to_owned();

    let base_dir = target.parent().unwrap_or_else(|| Path::new("."));
    let mut case_entries = Vec::with_capacity(flow_report.cases.len());
    let mut static_refusals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut runtime_refusals: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for (idx, fc) in flow_report.cases.iter().enumerate() {
        let abs_path = manifest
            .program
            .get(idx)
            .map_or_else(|| base_dir.join(&fc.id), |p| base_dir.join(&p.file));
        let src = std::fs::read_to_string(&abs_path).unwrap_or_default();
        let rev_info = reconcile_case(&fc.id, &abs_path, &src, ledger, repo_root);
        let (group_key, group_label) = classify_case_group(&fc.id, &abs_path, flow_meta);
        let parity_ok = fc.holds || fc.waived;
        let mut leg_map = BTreeMap::new();
        for (lname, out) in &fc.legs {
            leg_map.insert(
                lname.clone(),
                if parity_ok {
                    format!("agree ({out})")
                } else {
                    format!("disagree ({out})")
                },
            );
        }
        if let Some(oracle_out) = &fc.oracle {
            leg_map.insert(
                format!("oracle:{}", flow_report.oracle),
                if parity_ok {
                    format!("agree ({oracle_out})")
                } else {
                    format!("disagree ({oracle_out})")
                },
            );
        }
        // Record observed refusal codes from spec/oracle outcomes so `[[obligation]]` checks work
        let observed_out = fc
            .legs
            .values()
            .next()
            .or(fc.oracle.as_ref())
            .map(String::as_str);
        if let Some(code) = observed_out.and_then(|s| s.strip_prefix("refused:")) {
            if fc.id.contains("refuse") {
                static_refusals
                    .entry(code.to_owned())
                    .or_default()
                    .push(fc.id.clone());
            } else {
                runtime_refusals
                    .entry(code.to_owned())
                    .or_default()
                    .push(fc.id.clone());
            }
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

    // Dynamic rule & function coverage of `[spec]` accumulated across ALL corpus vectors
    let mut rule_rows = Vec::new();
    let mut fired_rules = BTreeSet::new();
    let (spec_rule_hits, spec_fn_hits) = collect_flow_spec_coverage(&base_core, &loaded);
    for m in &base_core.machines {
        for r in &m.rules {
            if m.name.contains("__") || r.name.contains("__") {
                continue;
            }
            let fq = format!("{}::{}", m.name, r.name);
            let h = spec_rule_hits.get(&fq).copied().unwrap_or(0);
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
        let h = spec_fn_hits.get(&f.name).copied().unwrap_or(0);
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

    // Execute curated sibling `MUTATIONS.toml` against the corpus (mutating `[spec]`, not corpus!)
    if opts.run_mutations
        && let Some(cur) = curated.as_mut()
        && let Some(mut_path) = find_sibling_mutations_toml(target)
    {
        let spec_root = resolve_spec_root_dir(target, &manifest);
        if let Ok(mut_inputs) = load_mutations_toml(&mut_path, &spec_root)
            && let Ok(mrep) = run_kayo_flow_mutations(
                &manifest,
                &loaded,
                &flow_report,
                &mut_inputs,
                Some(&[CompareLeg::CoreEval]),
                false,
            )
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
    let lean_live_ok = if opts.legs.contains(&CompareLeg::Lean)
        && (!base_core.mappings.is_empty() || !base_core.machines.is_empty())
    {
        let out = crate::lang::compare::evaluate_core_leg_with_hooks(
            CompareLeg::Lean,
            &base_core,
            &loaded.wasm_hooks,
        );
        matches!(out, CanonicalOutcome::Finished { .. })
    } else {
        false
    };

    let proofs = if opts.run_prove {
        run_single_core_proof(
            &spec_label,
            &base_core,
            lean_live_ok,
            flow_meta.audit.grammar_class,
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
    let subjects = vec![SubjectRow {
        name: format!("spec:{spec_label} vs oracle:{}", flow_report.oracle),
        kind: "specification".to_owned(),
        projection: projection_label.clone(),
        runtime_holds: flow_report.holds,
        runtime_domain: flow_report.total,
        static_refusal_holds: 0,
        static_refusal_domain: 0,
        does_not_hold: flow_report.does_not_hold,
        waived: flow_report.waived,
        inconclusive: 0,
        outside_domain: 0,
        blockers: BTreeMap::new(),
    }];

    let obligations = evaluate_obligations(
        &flow_meta.obligation,
        &case_entries,
        &static_refusals,
        &runtime_refusals,
        &fired_rules,
    );
    let coverage = SpecCoverageReport {
        rules: rule_rows,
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
        "spec-flow".to_owned(),
        git_head,
        flow_meta,
        opts,
        subjects,
        case_entries,
        coverage,
        mutations,
        curated,
        properties,
        proofs,
    ))
}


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
                resolved.push((cid.as_str(), entry.outcome_summary.as_str()));
            } else {
                failures.push(format!("missing case `{cid}` in flow"));
            }
        }
        if resolved.len() < 2 && failures.is_empty() {
            failures.push("property requires at least 2 cases".to_owned());
        } else if failures.is_empty() {
            match spec.relation {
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

pub(super) fn build_compare_subject_rows(compare: &CompareReport, projection_label: &str) -> Vec<SubjectRow> {
    let mut rows = Vec::with_capacity(compare.summaries.len());
    for (name, sum) in &compare.summaries {
        let mut static_domain = sum.static_refusal_agree;
        for c in &compare.cases {
            if matches!(
                c.reference,
                CanonicalOutcome::Refused {
                    phase: RefusalPhase::Static,
                    ..
                }
            ) && let Some(v) = c.legs.get(name)
                && matches!(
                    v,
                    LegVerdict::Disagree { .. }
                        | LegVerdict::Error { .. }
                        | LegVerdict::Incomplete { .. }
                )
            {
                static_domain += 1;
            }
        }
        let kind = if name == "core-eval" {
            "specification"
        } else {
            "implementation"
        };
        rows.push(SubjectRow {
            name: name.clone(),
            kind: kind.to_owned(),
            projection: projection_label.to_owned(),
            runtime_holds: sum.runtime_agree,
            runtime_domain: sum.runtime_total,
            static_refusal_holds: sum.static_refusal_agree,
            static_refusal_domain: static_domain,
            does_not_hold: sum.disagree + sum.error,
            waived: 0,
            inconclusive: sum.incomplete,
            outside_domain: sum.not_applicable,
            blockers: sum.blockers.clone(),
        });
    }
    rows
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
        CanonicalOutcome::NotApplicable => ("n/a".to_owned(), "n/a".to_owned()),
    }
}

pub(super) fn describe_leg_verdict(verdict: &LegVerdict) -> (String, bool) {
    match verdict {
        LegVerdict::Agree => ("agree".to_owned(), true),
        LegVerdict::StaticRefusalAgree => ("static-refusal-agree".to_owned(), true),
        LegVerdict::NotApplicable => ("n/a".to_owned(), true),
        LegVerdict::Incomplete { reason } => (format!("incomplete: {reason}"), false),
        LegVerdict::Disagree { actual, .. } => (format!("disagree: {actual:?}"), false),
        LegVerdict::Error { message } => (format!("error: {message}"), false),
    }
}

pub(super) fn describe_flow_case(fc: &KayoFlowCaseReport) -> String {
    if let Some(detail) = &fc.detail {
        return detail.clone();
    }
    if let Some(o) = &fc.oracle {
        return format!("oracle={o}");
    }
    fc.legs
        .iter()
        .next()
        .map_or_else(|| "ok".to_owned(), |(k, v)| format!("{k}={v}"))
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
