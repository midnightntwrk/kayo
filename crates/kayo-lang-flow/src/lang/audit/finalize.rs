#![forbid(unsafe_code)]
//! Disjoint scorecard assembly, soundness banner computation, gap ranking, and gate verdicts.

use super::grammar_analysis::GrammarClassRequirement;
use super::review::CaseReviewStatus;
use super::{
    SOUNDNESS_FAULT,
    AuditReport, AxisScore, CaseAuditEntry, CaseKind, CuratedMutationSummary, EffectiveExecutionPlan,
    FlowAuditMetadata, FlowPropertyResult, GapItem, GapSeverity, LegCellStatus, LegHeader,
    LegRunStatus, ProofAuditSummary, SpecCoverageReport, SubjectRow,
};
use crate::lang::backend::lean::obligations::Check;
use crate::lang::flow::CrossProjectionCheckResult;
use crate::lang::hillclimb::MutationKillReport;

const MAX_CHECK_WITNESS_GAPS: usize = 10;

/// Disjoint per-determination counts whose sum is the corpus length.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct CaseTally {
    pub skipped: usize,
    pub failed: usize,
    pub incomplete: usize,
    pub waived: usize,
    pub gaps: usize,
    pub xpass: usize,
    pub holds: usize,
}

impl CaseTally {
    pub(super) fn of(cases: &[CaseAuditEntry]) -> Self {
        let mut t = Self::default();
        for case in cases {
            match case.determination_kind() {
                CaseKind::Skipped => t.skipped += 1,
                CaseKind::Failed => t.failed += 1,
                CaseKind::Incomplete => t.incomplete += 1,
                CaseKind::Waived => t.waived += 1,
                CaseKind::Gap => t.gaps += 1,
                CaseKind::XPass => t.xpass += 1,
                CaseKind::Holds => t.holds += 1,
            }
        }
        t
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "assembles every disjoint scorecard row, soundness banner, gaps, and gate verdicts"
)]
pub(super) fn finalize_audit_report(
    title: String,
    target: String,
    review_ledger_path: String,
    projection_label: String,
    mode: String,
    git_head: Option<String>,
    flow_meta: &FlowAuditMetadata,
    plan: &EffectiveExecutionPlan,
    subjects: Vec<SubjectRow>,
    no_tests: bool,
    corpus_len: usize,
    cases: Vec<CaseAuditEntry>,
    coverage: SpecCoverageReport,
    mut mutations: MutationKillReport,
    curated_mutations: Option<CuratedMutationSummary>,
    properties: Vec<FlowPropertyResult>,
    checks: Vec<CrossProjectionCheckResult>,
    spec_properties: Vec<super::SpecProperty>,
    mut proofs: ProofAuditSummary,
) -> AuditReport {
    let mut soundness_failures = Vec::new();
    let mut gaps = Vec::new();
    let mut axes = Vec::new();

    // --- Section 1: Checks & Projections ---
    let (corpus, self_tests) = cases.split_at(corpus_len.min(cases.len()));
    let tally = CaseTally::of(corpus);
    let (p_holds, p_dnh, p_inc, p_waived, skipped) = (
        tally.holds,
        tally.failed,
        tally.incomplete,
        tally.waived,
        tally.skipped,
    );
    axes.push(AxisScore::build(
        "checks",
        "checks",
        format!("Subject Checks (projection: {projection_label})"),
        skipped == 0 || p_inc > 0,
        p_holds,
        p_dnh + tally.xpass,
        p_waived,
        p_inc + skipped,
        "all-cases",
    )
    .with_gaps(tally.gaps));
    if p_dnh > 0 || p_inc > 0 {
        soundness_failures.push(format!(
            "Check determination failure: {p_dnh} DoesNotHold, {p_inc} Inconclusive"
        ));
    }
    if flow_meta.audit.fail_on_gaps && tally.gaps > 0 {
        soundness_failures.push(format!(
            "{} case(s) still at their declared gap (`fail_on_gaps = true`)",
            tally.gaps
        ));
    }
    for c in corpus {
        let (severity, summary, action) = match c.determination_kind() {
            CaseKind::Failed | CaseKind::Incomplete => (
                GapSeverity::Soundness,
                format!("DoesNotHold on `{}` ({})", c.id, c.outcome_summary),
                format!("Inspect failing subject(s) on `{}`", c.path),
            ),
            CaseKind::XPass => {
                soundness_failures.push(format!("`{}`: {}", c.id, c.outcome_summary));
                (
                    GapSeverity::Soundness,
                    format!("Stale pin on `{}` ({})", c.id, c.outcome_summary),
                    format!(
                        "Remove the stale `gap` or `waive` of `[[case]]` `{}` in `{target}`",
                        c.id
                    ),
                )
            }
            CaseKind::Gap => (
                GapSeverity::Gap,
                format!("Unimplemented behavior on `{}` ({})", c.id, c.outcome_summary),
                format!("Implement the behavior `{}` expects, then remove its `gap`", c.id),
            ),
            CaseKind::Skipped | CaseKind::Waived | CaseKind::Holds => continue,
        };
        gaps.push(GapItem {
            severity,
            axis: "checks".to_owned(),
            id: c.id.clone(),
            file: Some(c.path.clone()),
            summary,
            action,
        });
    }

    let canonical_legs = canonical_summary(&subjects, &mut axes, &mut gaps);
    for row in subjects.iter().filter(|r| {
        r.name.contains(':') && !r.name.starts_with("oracle:") && !r.name.starts_with("object:")
    }) {
        axes.push(AxisScore::build(
            "checks",
            &row.name,
            row.name.clone(),
            true,
            row.runtime_holds + row.static_refusal_holds,
            row.does_not_hold,
            0,
            row.inconclusive,
            "all-cases",
        )
        .with_gaps(row.gaps));
    }
    let object: Vec<_> = subjects
        .iter()
        .filter(|r| r.kind == "object" && r.name != "object:z3")
        .collect();
    if !object.is_empty() {
        let passed = object
            .iter()
            .filter(|r| r.does_not_hold + r.inconclusive == 0 && r.runtime_domain > 0)
            .count();
        axes.push(AxisScore::build(
            "checks",
            "object-legs",
            "Object Kayo Legs",
            true,
            passed,
            object.len() - passed,
            0,
            0,
            "all-cases",
        ));
    }
    let empty = canonical_legs.iter().all(|leg| leg.domain == 0);
    let not_run = if no_tests {
        "NOT RUN — no tests declared"
    } else {
        "NOT RUN — 0 cases"
    };
    if empty {
        gaps.push(GapItem {
            severity: GapSeverity::Hygiene,
            axis: "checks".into(),
            id: if no_tests { "no-tests" } else { "empty-corpus" }.into(),
            file: Some(target.clone()),
            summary: not_run.into(),
            action: if no_tests {
                "Declare a `test` in the specification entry module"
            } else {
                "Add executable cases or enable a subject that covers this corpus"
            }
            .into(),
        });
    }
    proofs.lean_pinned = crate::lang::compare::pinned_lean_version();
    proofs.lean_detected = crate::lang::compare::lean_toolchain_version();
    proofs.lean_status = canonical_legs
        .iter()
        .find(|leg| leg.name == "lean")
        .map(|leg| leg.run_status.clone())
        .unwrap_or_default();
    proofs.lean_pending_laws = proofs
        .laws
        .iter()
        .filter(|law| law.status == "unknown" && law.discharge.is_none())
        .map(|law| format!("{}::{}", law.case_id, law.law_name))
        .collect();
    if !self_tests.is_empty() {
        axes.push(self_test_axis(
            self_tests,
            &mut soundness_failures,
            &mut gaps,
        ));
    }

    // --- Section 1a: Domain-Scoped Cross-Projection Checks (`[[check]]` in hillclimb.toml) ---
    for chk in &checks {
        let label = format!("Check `{}` ({})", chk.name, chk.projections.join(" == "));
        let check_row = if chk.xpass {
            AxisScore::build(
                "checks",
                format!("check:{}", chk.name),
                label,
                true,
                0,
                chk.holds,
                chk.case_waived,
                0,
                "mutations",
            )
            .with_gaps(chk.gaps)
        } else if chk.waived {
            AxisScore::build(
                "checks",
                format!("check:{}", chk.name),
                label,
                false,
                chk.holds,
                0,
                chk.case_waived + chk.does_not_hold + chk.inconclusive,
                chk.skipped,
                "mutations",
            )
            .with_gaps(chk.gaps)
        } else {
            AxisScore::build(
                "checks",
                format!("check:{}", chk.name),
                label,
                chk.skipped == 0 || chk.inconclusive > 0,
                chk.holds,
                chk.does_not_hold,
                chk.case_waived,
                chk.inconclusive + chk.skipped,
                "mutations",
            )
            .with_gaps(chk.gaps)
        };
        axes.push(check_row);

        if chk.xpass {
            let summary = format!(
                "Check `{}`: XPass — waived check now holds on all {} case(s); remove `waive`",
                chk.name, chk.holds
            );
            soundness_failures.push(summary.clone());
            gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: "cross-checks".to_owned(),
                id: format!("check:{}", chk.name),
                file: Some(target.clone()),
                summary,
                action: format!(
                    "Remove the stale `waive` of `[[check]]` `{}` in `{target}`",
                    chk.name
                ),
            });
        } else if !chk.waived && (chk.does_not_hold > 0 || chk.inconclusive > 0) {
            if chk.soundness_faults > 0 {
                soundness_failures.push(format!(
                    "Check `{}` has {} soundness fault(s) ({} DoesNotHold, {} Inconclusive)",
                    chk.name, chk.soundness_faults, chk.does_not_hold, chk.inconclusive
                ));
            } else {
                soundness_failures.push(format!(
                    "Check `{}` ({}) failed: {} DoesNotHold, {} Inconclusive",
                    chk.name,
                    chk.projections.join(" == "),
                    chk.does_not_hold,
                    chk.inconclusive
                ));
            }
            let ordered_witnesses = chk
                .witnesses
                .iter()
                .filter(|w| w.detail.contains("soundness fault"))
                .chain(
                    chk.witnesses
                        .iter()
                        .filter(|w| !w.detail.contains("soundness fault")),
                );
            for w in ordered_witnesses.take(MAX_CHECK_WITNESS_GAPS) {
                let is_fault = w.detail.contains("soundness fault");
                gaps.push(GapItem {
                    severity: GapSeverity::Soundness,
                    axis: "cross-checks".to_owned(),
                    id: format!("check:{}::{}", chk.name, w.case_id),
                    file: cases
                        .iter()
                        .find(|c| c.id == w.case_id)
                        .map(|c| c.path.clone())
                        .or_else(|| Some(target.clone())),
                    summary: format!("Check `{}` on `{}`: {}", chk.name, w.case_id, w.detail),
                    action: if is_fault {
                        FAULT_ACTION.to_owned()
                    } else {
                        format!(
                            "Inspect projections [{}] on `{}`",
                            chk.projections.join(", "),
                            w.case_id
                        )
                    },
                });
            }
        }
    }

    // --- Section 2: Coverage (Obligations Reached) ---
    if !coverage.rules.is_empty() {
        let r_hit = coverage.rules.iter().filter(|r| r.hits > 0).count();
        let r_dead = coverage.rules.iter().filter(|r| r.hits == 0).count();
        axes.push(AxisScore::build(
            "coverage",
            "rule-obligations",
            "Rule & Step Obligations (dynamic hits)",
            false,
            r_hit,
            0,
            0,
            r_dead,
            "coverage",
        ));
        for r in coverage.rules.iter().filter(|r| r.hits == 0) {
            gaps.push(GapItem {
                severity: GapSeverity::Coverage,
                axis: "rule-obligations".to_owned(),
                id: format!("{}::{}", r.scope, r.rule),
                file: cases
                    .iter()
                    .find(|c| c.id == r.scope)
                    .map(|c| c.path.clone()),
                summary: format!("Obligation `{}` in `{}` unreached (0 hits)", r.rule, r.scope),
                action: format!("Add a case reaching `{}` in `{}`", r.rule, r.scope),
            });
        }
    }
    if !coverage.grammar_productions.is_empty() {
        let g_hit = coverage
            .grammar_productions
            .iter()
            .filter(|r| r.hits > 0)
            .count();
        let g_dead = coverage
            .grammar_productions
            .iter()
            .filter(|r| r.hits == 0)
            .count();
        axes.push(AxisScore::build(
            "coverage",
            "grammar-obligations",
            "Grammar Productions (dynamic hits)",
            false,
            g_hit,
            0,
            0,
            g_dead,
            "coverage",
        ));
        for r in coverage.grammar_productions.iter().filter(|r| r.hits == 0) {
            gaps.push(GapItem {
                severity: GapSeverity::Coverage,
                axis: "grammar-obligations".to_owned(),
                id: format!("{}::{}", r.scope, r.rule),
                file: cases
                    .iter()
                    .find(|c| c.id == r.scope)
                    .map(|c| c.path.clone()),
                summary: format!(
                    "Grammar production `{}` in `{}` unreached (0 hits)",
                    r.rule, r.scope
                ),
                action: format!(
                    "Add a corpus case exercising `{}` in `{}`",
                    r.rule, r.scope
                ),
            });
        }
    }
    for w in &coverage.waivers {
        for reason in &w.soundness_faults {
            let summary = format!("Waiver `{}` has a soundness fault: {reason}", w.id);
            soundness_failures.push(summary.clone());
            gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: "waivers".to_owned(),
                id: w.id.clone(),
                file: Some(target.clone()),
                summary,
                action: FAULT_ACTION.to_owned(),
            });
        }
    }
    if !coverage.obligations.is_empty() {
        let ob_ok = coverage.obligations.iter().filter(|o| o.reached).count();
        let ob_miss = coverage.obligations.len().saturating_sub(ob_ok);
        axes.push(AxisScore::build(
            "coverage",
            "declared-obligations",
            "Declared Obligations (hillclimb.toml)",
            false,
            ob_ok,
            0,
            0,
            ob_miss,
            "coverage",
        ));
        for o in &coverage.obligations {
            for reason in &o.soundness_faults {
                let summary = format!("Obligation `{}` has a soundness fault: {reason}", o.id);
                soundness_failures.push(summary.clone());
                gaps.push(GapItem {
                    severity: GapSeverity::Soundness,
                    axis: "declared-obligations".to_owned(),
                    id: o.id.clone(),
                    file: Some(target.clone()),
                    summary,
                    action: FAULT_ACTION.to_owned(),
                });
            }
        }
        for o in (coverage.obligations.iter())
            .filter(|o| !o.reached && o.soundness_faults.is_empty())
        {
            gaps.push(GapItem {
                severity: GapSeverity::Coverage,
                axis: "declared-obligations".to_owned(),
                id: o.id.clone(),
                file: Some(target.clone()),
                summary: format!(
                    "Unreached obligation `{}` ({}): missing {}",
                    o.id,
                    o.category,
                    o.missing.join(", ")
                ),
                action: format!("Add corpus case reaching `{}`", o.id),
            });
        }
    }

    if flow_meta.audit.require_compiler_diagnostics {
        let mut diag_hit = 0usize;
        let mut diag_miss = Vec::new();
        for code in crate::lang::diagnostics::static_refusal_codes() {
            let observed = coverage
                .static_refusal_codes
                .get(code)
                .or_else(|| coverage.runtime_refusal_codes.get(code))
                .is_some_and(|cases| !cases.is_empty());
            if observed {
                diag_hit += 1;
            } else {
                diag_miss.push(code);
            }
        }
        axes.push(AxisScore::build(
            "coverage",
            "compiler-diagnostics",
            "Compiler Diagnostics (DIAGNOSTIC_CATALOG)",
            false,
            diag_hit,
            0,
            0,
            diag_miss.len(),
            "coverage",
        ));
        for code in &diag_miss {
            gaps.push(GapItem {
                severity: GapSeverity::Coverage,
                axis: "compiler-diagnostics".to_owned(),
                id: format!("diagnostic:{code}"),
                file: Some(target.clone()),
                summary: format!("Registered static diagnostic `{code}` is not exercised by any corpus case"),
                action: format!("Add a refusing corpus case exercising `{code}` (see `kayo explain {code}`)"),
            });
        }
    }

    // --- Section 2b: Mutant Kills & Ammann/Kurtz Dominator Ranking ---
    // Only count failing survivors (`!e.holds`), never `expect_survive = true` curated entries!
    let curated_survived: Vec<String> = curated_mutations
        .as_ref()
        .filter(|c| c.executed)
        .map(|c| {
            c.entries
                .iter()
                .filter(|e| e.status == "survived" && !e.holds)
                .map(|e| e.id.clone())
                .collect()
        })
        .unwrap_or_default();
    let survivor_ranking = super::mutant_dominators::rank_surviving_mutants(
        &curated_survived,
        if plan.mutations.value {
            &mutations.survived
        } else {
            &[]
        },
        &mutations.coverage_lies,
        &mutations.unreached,
    );
    let mut combined_kill_matrix: std::collections::BTreeMap<String, std::collections::BTreeSet<String>> =
        std::collections::BTreeMap::new();
    let mut complete_mutants: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    if let Some(cur) = &curated_mutations
        && cur.executed
    {
        for e in &cur.entries {
            if !e.holds {
                continue;
            }
            let key = format!("curated::{}", e.id);
            if e.status == "static_refused" {
                let mut ks = std::collections::BTreeSet::new();
                ks.insert(format!("<static-check:{}>", e.id));
                combined_kill_matrix.insert(key.clone(), ks);
                complete_mutants.insert(key);
            } else if e.status == "killed" {
                let mut ks: std::collections::BTreeSet<String> =
                    e.killer_cases.iter().cloned().collect();
                if let Some(k) = &e.killer_case {
                    ks.insert(k.clone());
                }
                if !ks.is_empty() {
                    combined_kill_matrix.insert(key.clone(), ks);
                    if e.kill_matrix_complete {
                        complete_mutants.insert(key);
                    }
                }
            }
        }
    }
    if plan.mutations.value {
        for (tag, killer) in mutations.killed_tags.iter().zip(&mutations.killed_by) {
            let mut ks: std::collections::BTreeSet<String> = mutations
                .killed_by_all
                .get(tag)
                .into_iter()
                .flatten()
                .cloned()
                .collect();
            if let Some(k) = killer {
                ks.insert(k.clone());
            }
            if !ks.is_empty() {
                combined_kill_matrix.insert(tag.clone(), ks);
                if mutations.complete_kill_matrix_tags.contains(tag) {
                    complete_mutants.insert(tag.clone());
                }
            }
        }
    }
    if !combined_kill_matrix.is_empty() || survivor_ranking.surviving_dominators > 0 {
        mutations.dominator_summary = Some(super::mutant_dominators::build_dominator_summary(
            &combined_kill_matrix,
            &complete_mutants,
            &survivor_ranking,
        ));
    }
    if let Some(cur) = &curated_mutations
        && cur.executed
        && cur.total > 0
    {
        let cur_passed = cur.entries.iter().filter(|e| e.holds).count();
        let cur_uncovered = cur.survived.len();
        let cur_failed = cur
            .entries
            .iter()
            .filter(|e| !e.holds && e.status != "survived")
            .count();
        let refused: Vec<_> = cur
            .entries
            .iter()
            .filter(|e| e.holds && e.status == "static_refused")
            .collect();
        let mut cur_label = "Spec Misunderstandings (MUTATIONS.toml)".to_owned();
        if !refused.is_empty() {
            cur_label = format!("{cur_label}: {} statically refused", refused.len());
        }
        for row in refused {
            gaps.push(GapItem {
                severity: GapSeverity::Hygiene,
                axis: "curated-mutations".to_owned(),
                id: row.id.clone(),
                file: Some(cur.path.clone()),
                summary: format!(
                    "Mutation `{}` was refused by the checker, so no corpus case tested it",
                    row.id
                ),
                action: format!(
                    "Make the edit of `{}` typecheck so that a corpus case kills it",
                    row.id
                ),
            });
        }
        axes.push(AxisScore::build(
            "coverage",
            "curated-mutations",
            cur_label,
            false,
            cur_passed,
            cur_failed,
            0,
            cur_uncovered,
            "mutations",
        ));
        for row in &cur.entries {
            let Some(reason) = &row.soundness_fault else {
                continue;
            };
            let summary = format!("Replaying mutation `{}` has a soundness fault: {reason}", row.id);
            soundness_failures.push(summary.clone());
            gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: "curated-mutations".to_owned(),
                id: row.id.clone(),
                file: Some(cur.path.clone()),
                summary,
                action: FAULT_ACTION.to_owned(),
            });
        }
        for row in cur
            .entries
            .iter()
            .filter(|r| {
                matches!(
                    r.status.as_str(),
                    "incomplete"
                        | "error"
                        | "not_run"
                        | "budget_exceeded"
                        | "non_viable"
                        | "static_refused_unpinned"
                )
            })
        {
            gaps.push(GapItem {
                severity: GapSeverity::Mutation,
                axis: "curated-mutations".to_owned(),
                id: row.id.clone(),
                file: Some(cur.path.clone()),
                summary: format!("Mutation {} was inconclusive ({})", row.id, row.status),
                action: "Check the replay diagnostic and rerun the campaign".to_owned(),
            });
        }
        for row in cur.entries.iter().filter(|r| {
            !r.holds && matches!(r.status.as_str(), "killed" | "static_refused")
        }) {
            gaps.push(GapItem {
                severity: GapSeverity::Mutation,
                axis: "curated-mutations".to_owned(),
                id: row.id.clone(),
                file: Some(cur.path.clone()),
                summary: format!(
                    "Mutation `{}` in `{}` expected to survive but was {}",
                    row.id, cur.path, row.status
                ),
                action: format!(
                    "Inspect `{}` in `{}` (either update expect_survive or fix the spec/corpus)",
                    row.id, cur.path
                ),
            });
        }
        for mid in &cur.survived {
            gaps.push(GapItem {
                severity: GapSeverity::Mutation,
                axis: "curated-mutations".to_owned(),
                id: mid.clone(),
                file: Some(cur.path.clone()),
                summary: format!("Spec misunderstanding `{mid}` in `{}` survived all corpus cases", cur.path),
                action: format!("Add or strengthen a corpus case in hillclimb.toml to kill `{mid}`"),
            });
        }
    }
    if plan.mutations.value {
        let is_grammar_tag = |s: &str| {
            let tag = s.split_once("::").map_or(s, |(_, m)| m);
            tag.starts_with("grammar.")
        };
        let grammar_total = mutations
            .killed_tags
            .iter()
            .chain(mutations.survived.iter())
            .chain(mutations.inconclusive.keys())
            .filter(|t| is_grammar_tag(t))
            .count();
        let non_grammar_total = mutations.total.saturating_sub(grammar_total);
        let axis_label = if grammar_total > 0 {
            format!("Mutant Kills (surface/core={non_grammar_total}, grammar={grammar_total})")
        } else {
            "Mutant Kills (surface AST + Core-IR)".to_owned()
        };
        axes.push(AxisScore::build(
            "coverage",
            "mutations",
            axis_label,
            false,
            mutations.killed,
            mutations.inconclusive.len(),
            0,
            mutations.survived.len(),
            "mutations",
        ));
        for (id, reason) in &mutations.soundness_faults {
            let summary = format!("Replaying mutant `{id}` has a soundness fault: {reason}");
            soundness_failures.push(summary.clone());
            gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: "mutations".to_owned(),
                id: id.clone(),
                file: None,
                summary,
                action: FAULT_ACTION.to_owned(),
            });
        }
        for (id, detail) in &mutations.inconclusive {
            gaps.push(GapItem {
                severity: GapSeverity::Mutation,
                axis: "mutations".to_owned(),
                id: id.clone(),
                file: None,
                summary: detail.clone(),
                action: "Check the replay diagnostic and rerun the campaign".to_owned(),
            });
        }
        for s in &mutations.survived {
            let (cid, mtag) = s.split_once("::").unwrap_or((s.as_str(), ""));
            let is_lie = mutations.coverage_lies.contains(s);
            let action = if mtag.starts_with("grammar.") {
                format!("Add a corpus case exercising the grammar distinction `{mtag}`")
            } else {
                format!("Strengthen assertions in `{cid}` to kill `{mtag}`")
            };
            gaps.push(GapItem {
                severity: GapSeverity::Mutation,
                axis: if is_lie {
                    "coverage-lies".to_owned()
                } else {
                    "mutations".to_owned()
                },
                id: s.clone(),
                file: cases.iter().find(|c| c.id == cid).map(|c| c.path.clone()),
                summary: if is_lie {
                    format!("Coverage lie: `{mtag}` in `{cid}` was reached yet mutant survived")
                } else {
                    format!("Surviving mutant `{mtag}` in `{cid}`")
                },
                action,
            });
        }
    }

    // --- Section 1b: User-Declared Metamorphic Properties (`[[property]]` in FLOW.toml) ---
    if !properties.is_empty() {
        let prop_holds = properties.iter().filter(|p| p.holds).count();
        let prop_waived = properties.iter().filter(|p| p.waived).count();
        let prop_fail = properties.len() - prop_holds - prop_waived;
        axes.push(AxisScore::build(
            "checks",
            "properties",
            "Declared Properties (hillclimb.toml)",
            true,
            prop_holds,
            prop_fail,
            prop_waived,
            0,
            "mutations",
        ));
        for p in &properties {
            if !p.holds && !p.waived {
                soundness_failures.push(if p.xpass {
                    format!("Property `{}`: {}", p.name, p.failures.join("; "))
                } else {
                    format!(
                        "Property `{}` DoesNotHold ({} witness(es))",
                        p.name,
                        p.failures.len()
                    )
                });
                for f in &p.failures {
                    gaps.push(GapItem {
                        severity: GapSeverity::Soundness,
                        axis: "properties".to_owned(),
                        id: p.name.clone(),
                        file: Some(target.clone()),
                        summary: if p.xpass {
                            format!("Property `{}`: {f}", p.name)
                        } else {
                            format!("Property `{}` DoesNotHold: {f}", p.name)
                        },
                        action: if p.xpass {
                            format!("Remove the stale `waive` of `[[property]]` `{}`", p.name)
                        } else {
                            "Inspect participating cases in hillclimb.toml".to_owned()
                        },
                    });
                }
            }
        }
    }

    // --- Section 4: Formal Proofs (organized by Proof Obligation Kind + Prover) ---
    let require_lean = flow_meta.audit.lean_proofs == super::LeanProofsRequirement::Verified;
    if let Some(pkg) = &proofs.lean_proof_package {
        let (passed, failed, uncovered) = match pkg.audit_passed {
            Some(true) => (pkg.verified_theorems.unwrap_or(pkg.theorem_names.len()), 0, 0),
            Some(false) => (0, 1, 0),
            None => (0, 0, pkg.theorem_names.len()),
        };
        axes.push(AxisScore::build(
            "proofs",
            "lean-proof-package",
            "Lean Proof Package [Lean 4]",
            require_lean,
            passed,
            failed,
            0,
            uncovered,
            "proofs",
        ));
    }
    if plan.z3_proofs.value {
        if proofs.laws_total > 0 {
            let lean_verified = proofs
                .laws
                .iter()
                .filter(|r| {
                    r.status == "unknown"
                        && r.discharge
                            .as_deref()
                            .is_some_and(|d| d.starts_with("verified by "))
                })
                .count();
            let waived_laws = proofs
                .laws
                .iter()
                .filter(|r| {
                    r.status == "unknown"
                        && r.discharge
                            .as_deref()
                            .is_some_and(|d| d.starts_with("waived "))
                })
                .count();
            let label = if lean_verified > 0 {
                "Explicit Laws [Z3 / Lean 4]"
            } else {
                "Explicit Laws [Z3]"
            };
            axes.push(AxisScore::build(
                "proofs",
                "z3-laws",
                label,
                true,
                proofs.laws_proved + lean_verified,
                proofs.laws_refuted,
                waived_laws,
                (proofs.laws_unknown + proofs.laws_tool_error)
                    .saturating_sub(lean_verified + waived_laws),
                "proofs",
            ));
            for (law, status) in &proofs.lean_checks {
                if matches!(
                    status,
                    Check::Falsified { .. } | Check::Error { .. } | Check::SoundnessFault { .. }
                ) {
                    soundness_failures.push(format!("Rust law search {status} for {law}"));
                }
            }
            for row in proofs.laws.iter().filter(|row| row.status == SOUNDNESS_FAULT) {
                soundness_failures.push(format!(
                    "Soundness fault on law `{}::{}`: {}",
                    row.case_id, row.law_name, row.detail
                ));
            }
            if proofs.laws_refuted > 0 {
                soundness_failures.push(format!(
                    "Z3 refuted {} law(s) with counterexamples",
                    proofs.laws_refuted
                ));
            }
            gaps.extend(law_gaps(&proofs, flow_meta.audit.laws, &cases));
        }
        let ov_total = proofs.overlaps_disjoint + proofs.overlaps_found + proofs.overlaps_unknown;
        if ov_total > 0 {
            axes.push(AxisScore::build(
                "proofs",
                "z3-overlaps",
                "Rule Disjointness [Static + Z3]",
                false,
                proofs.overlaps_disjoint,
                0,
                0,
                proofs.overlaps_unknown + proofs.overlaps_found,
                "proofs",
            ));
        }

        for (kind, key, label) in [
            (
                "codec-roundtrip",
                "lean-roundtrips",
                "Codec Roundtrips (within declared domains)",
            ),
            ("codec-canonical", "lean-canonical", "Codec Canonicality"),
            (
                "readonly-input",
                "lean-readonly-input",
                "Readonly Preservation (callable rules)",
            ),
            (
                "readonly-step",
                "lean-readonly-step",
                "Readonly Preservation (autonomous step)",
            ),
            (
                "readonly-star",
                "lean-readonly-star",
                "Readonly Preservation (autonomous runs)",
            ),
            ("step-soundness", "lean-step-sound", "Step Soundness"),
            (
                "step-completeness",
                "lean-step-complete",
                "Step Completeness",
            ),
            ("determinism", "lean-determinism", "Determinism"),
            ("fuel-monotonicity", "lean-fuel-mono", "Fuel Monotonicity"),
        ] {
            let rows: Vec<_> = proofs
                .lean_theorems
                .iter()
                .filter(|t| t.kind == kind)
                .collect();
            if rows.is_empty() {
                continue;
            }
            let proved = rows
                .iter()
                .filter(|t| t.status == "proved" && t.zero_sorry)
                .count();
            let bad = rows.iter().filter(|t| t.status == "unverified").count();
            axes.push(AxisScore::build(
                "proofs",
                key,
                format!("{label} [Lean 4]"),
                false,
                proved,
                bad,
                0,
                rows.len() - proved - bad,
                "proofs",
            ));
            if bad > 0 && require_lean {
                soundness_failures.push(format!("Lean 4 {kind} has {bad} unverified theorem(s)"));
            }
        }

        let bounds_total = proofs.bounds_safe + proofs.bounds_warnings.len();
        if bounds_total > 0 {
            axes.push(AxisScore::build(
                "proofs",
                "z3-bounds",
                if flow_meta.audit.strict_bounds() {
                    "Arithmetic Bounds [Z3, strict]"
                } else {
                    "Arithmetic Bounds [Z3, advisory]"
                },
                flow_meta.audit.strict_bounds(),
                proofs.bounds_safe,
                0,
                0,
                proofs.bounds_warnings.len(),
                "proofs",
            ));
        }
    }

    // Grammar Unambiguity / Class (`LL(1)` / `LR(1)` / `GLR` / `Data-Dependent`):
    // pure-Rust static CFG analysis that runs even when Z3/Lean proofs are skipped.
    if !proofs.grammars.is_empty() {
        let strict_g = flow_meta.audit.grammar_class != GrammarClassRequirement::Any
            || !flow_meta.audit.grammar_class_overrides.is_empty();
        let g_ok = proofs
            .grammars
            .iter()
            .filter(|g| g.proved_unambiguous && g.meets_requirement)
            .count();
        let g_fail = proofs
            .grammars
            .iter()
            .filter(|g| !g.meets_requirement)
            .count();
        let g_waived = proofs
            .grammars
            .iter()
            .filter(|g| {
                g.meets_requirement
                    && !g.proved_unambiguous
                    && matches!(
                        g.required_class,
                        GrammarClassRequirement::DataDependent | GrammarClassRequirement::Glr
                    )
            })
            .count();
        let g_adv = proofs
            .grammars
            .len()
            .saturating_sub(g_ok + g_fail + g_waived);
        axes.push(AxisScore::build(
            "proofs",
            "grammar-unambiguity",
            "Grammar Unambiguity [LL(1) / LR(1)]",
            strict_g,
            g_ok,
            g_fail,
            g_waived,
            g_adv,
            "proofs",
        ));
        if g_fail > 0 {
            soundness_failures.push(format!(
                "Grammar class assertion failed on {g_fail} grammar(s)"
            ));
        }
        for g in &proofs.grammars {
            if !g.meets_requirement {
                let wit = g
                    .ambiguity_witness
                    .as_deref()
                    .map_or_else(String::new, |w| format!("; witness: `{w}`"));
                gaps.push(GapItem {
                    severity: GapSeverity::Soundness,
                    axis: "grammar-unambiguity".to_owned(),
                    id: format!("{}::{}", g.case_id, g.grammar_name),
                    file: cases
                        .iter()
                        .find(|c| c.id == g.case_id)
                        .map(|c| c.path.clone()),
                    summary: format!(
                        "Grammar `{}` is {} (required `{}`){wit}",
                        g.grammar_name,
                        g.class.label(),
                        g.required_class.label()
                    ),
                    action: "Add precedence/associativity, refactor ambiguous productions, or declare an explicit `grammar_class_overrides` entry".to_owned(),
                });
            } else if !g.proved_unambiguous
                && !matches!(
                    g.required_class,
                    GrammarClassRequirement::DataDependent | GrammarClassRequirement::Glr
                )
            {
                let wit = g
                    .ambiguity_witness
                    .as_deref()
                    .map_or_else(String::new, |w| format!(" (witness: `{w}`)"));
                gaps.push(GapItem {
                    severity: GapSeverity::Proof,
                    axis: "grammar-unambiguity".to_owned(),
                    id: format!("{}::{}", g.case_id, g.grammar_name),
                    file: cases
                        .iter()
                        .find(|c| c.id == g.case_id)
                        .map(|c| c.path.clone()),
                    summary: format!(
                        "Grammar `{}` is {}{wit}",
                        g.grammar_name,
                        g.class.label()
                    ),
                    action: "Declare precedence or set `grammar_class_overrides` if GLR/data-dependent is intentional"
                        .to_owned(),
                });
            }
        }
    }

    // --- Section 5: Sign-Off & Waivers (`REVIEW.toml`) ---
    let rev_approved = cases
        .iter()
        .filter(|c| {
            matches!(
                c.review.status,
                CaseReviewStatus::Approved | CaseReviewStatus::FormattingOnly
            )
        })
        .count();
    let rev_waived = cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::Waived)
        .count();
    let rev_stale = cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::StaleWaiver)
        .count();
    let rev_changed = cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::Changed)
        .count();
    let rev_new = cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::New)
        .count();
    axes.push(AxisScore::build(
        "signoff",
        "review",
        "Human Sign-Off (REVIEW.toml)",
        false,
        rev_approved,
        rev_stale,
        rev_waived,
        rev_changed + rev_new,
        "review",
    ));
    if rev_stale > 0 {
        soundness_failures.push(format!(
            "{rev_stale} stale waiver(s): case identity changed after waiver"
        ));
    }
    for c in &cases {
        match c.review.status {
            CaseReviewStatus::StaleWaiver => gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: "review".to_owned(),
                id: c.id.clone(),
                file: Some(c.path.clone()),
                summary: format!("Stale waiver on `{}` (identity drifted)", c.id),
                action: format!("Re-inspect `{}` and re-waive or sign off", c.id),
            }),
            CaseReviewStatus::Changed => gaps.push(GapItem {
                severity: GapSeverity::Review,
                axis: "review".to_owned(),
                id: c.id.clone(),
                file: Some(c.path.clone()),
                summary: format!(
                    "Changed since {} (+{}/-{} lines): `{}`",
                    c.review.approved_commit.as_deref().unwrap_or("prev"),
                    c.review.added_lines,
                    c.review.removed_lines,
                    c.id
                ),
                action: format!("Review inline diff and sign off `{}`", c.id),
            }),
            CaseReviewStatus::New => gaps.push(GapItem {
                severity: GapSeverity::Review,
                axis: "review".to_owned(),
                id: c.id.clone(),
                file: Some(c.path.clone()),
                summary: format!("New case without sign-off (+{} lines): `{}`", c.review.added_lines, c.id),
                action: format!("Inspect `{}` and sign off in REVIEW.toml", c.id),
            }),
            CaseReviewStatus::Approved
            | CaseReviewStatus::FormattingOnly
            | CaseReviewStatus::Waived
            | CaseReviewStatus::NotTracked => {}
        }
    }

    // --- Advisory Flow Hygiene reminders (keeps agents from forgetting core hillclimb pillars) ---
    if mode == "spec-flow" {
        if curated_mutations.is_none() {
            gaps.push(GapItem {
                severity: GapSeverity::Hygiene,
                axis: "hygiene".to_owned(),
                id: "missing-mutations-toml".to_owned(),
                file: Some(target.clone()),
                summary: "No sibling `MUTATIONS.toml` found beside manifest".to_owned(),
                action: "Add curated spec misunderstandings in `MUTATIONS.toml` so the corpus proves semantic faithfulness".to_owned(),
            });
        }
        if coverage.obligations.is_empty() {
            gaps.push(GapItem {
                severity: GapSeverity::Hygiene,
                axis: "hygiene".to_owned(),
                id: "missing-declared-obligations".to_owned(),
                file: Some(target.clone()),
                summary: "No `[[obligation]]` entries declared in manifest".to_owned(),
                action: "Add `[[obligation]]` entries in `hillclimb.toml` to track domain & refusal completeness".to_owned(),
            });
        }
        if !proofs.grammars.is_empty() && flow_meta.audit.grammar_class == GrammarClassRequirement::Any
        {
            gaps.push(GapItem {
                severity: GapSeverity::Hygiene,
                axis: "hygiene".to_owned(),
                id: "unset-grammar-class".to_owned(),
                file: Some(target.clone()),
                summary: "Spec declares a `grammar`, but `[hillclimb] grammar_class` is unset".to_owned(),
                action: "Set `grammar_class = \"lr1\"` or `\"ll1\"` under `[hillclimb]` to assert unambiguity".to_owned(),
            });
        }
    }

    for axis in &mut axes {
        if axis.total == 0 || (empty && matches!(axis.key.as_str(), "checks" | "canonical-legs")) {
            axis.floor_pct_tenths = 0;
            axis.pct_display = not_run.into();
            axis.status = super::AxisStatus::Warn;
        }
    }
    let mut policy_failures = vec![];
    super::properties::reconcile(&spec_properties, &mut axes, &mut gaps, &mut policy_failures);
    super::mutant_dominators::sort_gaps_with_dominators(&mut gaps, &survivor_ranking);

    let mut gate_failures = soundness_failures.clone();
    gate_failures.extend(policy_failures);
    if let Some(cur) = &curated_mutations
        && cur.executed
        && cur.total > 0
    {
        let failing: Vec<_> = cur
            .entries
            .iter()
            .filter(|e| !e.holds && e.soundness_fault.is_none())
            .collect();
        if !failing.is_empty() {
            let preview = failing
                .iter()
                .take(5)
                .map(|e| format!("`{}` ({})", e.id, e.status))
                .collect::<Vec<_>>()
                .join(", ");
            let more = if failing.len() > 5 {
                format!(", and {} more", failing.len() - 5)
            } else {
                String::new()
            };
            gate_failures.push(format!(
                "Curated mutations (MUTATIONS.toml): {} of {} mutation(s) failed to hold ({preview}{more})",
                failing.len(),
                cur.total,
            ));
        }
    }
    if empty {
        gate_failures.push(
            if no_tests {
                "no-tests: no tests declared"
            } else {
                "No checks ran — 0 cases"
            }
            .into(),
        );
    }
    let settings = &flow_meta.audit;
    if settings.require_signed_off && (rev_changed + rev_new + rev_stale) > 0 {
        gate_failures.push(format!(
            "Human sign-off required: {} case(s) pending",
            rev_changed + rev_new + rev_stale
        ));
    }
    if settings.require_compiler_diagnostics
        && let Some(ax) = axes.iter().find(|a| a.key == "compiler-diagnostics")
        && ax.uncovered > 0
    {
        gate_failures.push(format!(
            "Compiler diagnostic coverage {} ({}/{}) has {} uncovered static refusal code(s)",
            ax.pct_display, ax.passed, ax.total, ax.uncovered
        ));
    }

    gate_failures.extend(plan.unmet_manifest_requirements.iter().cloned());

    let soundness_ok = soundness_failures.is_empty();
    let gate_ok = gate_failures.is_empty();

    AuditReport {
        phase_timings_ms: None,
        plan: Some(Box::new(plan.clone())),
        canonical_legs,
        cache_hits: 0,
        cache_misses: 0,
        title,
        target,
        review_ledger_path,
        projection_label,
        mode,
        git_head,
        soundness_ok,
        soundness_failures,
        gate_ok,
        gate_failures,
        subjects,
        axes,
        gaps,
        coverage,
        mutations: Box::new(mutations),
        curated_mutations,
        properties,
        checks,
        spec_properties,
        proofs,
        cases,
        orphan_review_ids: Vec::new(),
        transforms: None,
        grammar_fuzz: None,
        fmt_completeness: None,
        prune: None,
        refinement_adequacy: Vec::new(),
        crash_dst: None,
        campaigns: Vec::new(),
    }
}

/// Repair of a soundness fault, which no change of the specification is owed for.
pub(super) const FAULT_ACTION: &str = "Report the checker or transformation defect that the fault names";

/// Gaps of every law that is false, not proved, or not checked because a tool failed.
///
/// A law with a counterexample has the ID prefix `falsified_law::`, and its action never asks for
/// a proof.
fn law_gaps(
    proofs: &ProofAuditSummary,
    requirement: super::LawsRequirement,
    cases: &[CaseAuditEntry],
) -> Vec<GapItem> {
    let gap = |severity, law: &str, prefix: &str, summary: String, action: &str| GapItem {
        severity,
        axis: "z3-laws".to_owned(),
        id: format!("{prefix}{law}"),
        file: cases
            .iter()
            .filter(|c| law.strip_prefix(c.id.as_str()).is_some_and(|l| l.starts_with("::")))
            .max_by_key(|c| c.id.len())
            .map(|c| c.path.clone()),
        summary,
        action: action.to_owned(),
    };
    let mut gaps = Vec::new();
    for (law, check) in &proofs.lean_checks {
        match check {
            Check::Falsified { witness, .. } => gaps.push(gap(
                GapSeverity::Soundness,
                law,
                "falsified_law::",
                format!("Law `{law}` is false; counterexample: {witness}"),
                "Fix the law or the declarations it uses; a false law has no proof",
            )),
            Check::Error { message } => gaps.push(gap(
                GapSeverity::Soundness,
                law,
                "",
                format!("Rust law search failed on `{law}`: {message}"),
                "Fix the law search error and rerun the audit",
            )),
            Check::SoundnessFault { reason } => gaps.push(gap(
                GapSeverity::Soundness,
                law,
                "",
                format!("Searching law `{law}` has a soundness fault: {reason}"),
                FAULT_ACTION,
            )),
            Check::Passed { .. } | Check::GaveUp { .. } => {}
        }
    }
    for row in &proofs.laws {
        let law = format!("{}::{}", row.case_id, row.law_name);
        match row.status.as_str() {
            "refuted" => gaps.push(gap(
                GapSeverity::Soundness,
                &law,
                "falsified_law::",
                format!("Z3 refuted law `{}`: {}", row.law_name, row.detail),
                "Fix law/rule counterexample exposed by Z3",
            )),
            SOUNDNESS_FAULT => gaps.push(gap(
                GapSeverity::Soundness,
                &law,
                "",
                format!("Law `{}` has a soundness fault: {}", row.law_name, row.detail),
                FAULT_ACTION,
            )),
            "tool-error" => gaps.push(gap(
                GapSeverity::Proof,
                &law,
                "",
                format!("Z3 failed on `{}`: {}", row.law_name, row.detail),
                "Fix the Z3 error and rerun the audit",
            )),
            "unknown"
                if requirement != super::LawsRequirement::AllProved
                    && !matches!(
                        proofs.lean_checks.get(&law),
                        Some(
                            Check::Falsified { .. }
                                | Check::Error { .. }
                                | Check::SoundnessFault { .. }
                        )
                    ) =>
            {
                gaps.push(gap(
                    GapSeverity::Proof,
                    &law,
                    "",
                    format!("Z3 inconclusive on `{}`: {}", row.law_name, row.detail),
                    "Discharge via Lean 4 or tighten SMT fragment",
                ));
            }
            _ => {}
        }
    }
    gaps
}

/// Scores specification self-tests by leg. Every leg that ran without passing is a soundness
/// failure, including an `Incomplete` leg.
fn self_test_axis(
    self_tests: &[CaseAuditEntry],
    soundness_failures: &mut Vec<String>,
    gaps: &mut Vec<GapItem>,
) -> AxisScore {
    let mut passed = 0;
    let mut failed = 0;
    let mut not_run = 0;
    for case in self_tests {
        for (name, cell) in &case.legs {
            let severity = match cell.status {
                LegCellStatus::Disagree
                | LegCellStatus::Error
                | LegCellStatus::SoundnessFault
                | LegCellStatus::Incomplete
                | LegCellStatus::Gap => {
                    failed += 1;
                    soundness_failures.push(format!("Self-test `{}` failed on `{name}`", case.id));
                    GapSeverity::Soundness
                }
                LegCellStatus::NotRun => {
                    not_run += 1;
                    GapSeverity::Hygiene
                }
                LegCellStatus::Agree | LegCellStatus::StaticRefusalAgree => {
                    passed += 1;
                    continue;
                }
                LegCellStatus::NotApplicable => continue,
            };
            gaps.push(GapItem {
                axis: "spec-self-tests".into(),
                severity,
                id: format!("{}::{name}", case.id),
                file: Some(case.path.clone()),
                summary: format!(
                    "{name} {:?} — {}",
                    cell.status,
                    cell.detail.as_deref().unwrap_or_default()
                ),
                action: format!("Check `{name}` on `{}`", case.id),
            });
        }
    }
    AxisScore::build(
        "checks",
        "spec-self-tests",
        "Specification self-tests by leg",
        false,
        passed,
        failed,
        0,
        not_run,
        "all-cases",
    )
}

fn canonical_summary(
    subjects: &[SubjectRow],
    axes: &mut Vec<AxisScore>,
    gaps: &mut Vec<GapItem>,
) -> Vec<LegHeader> {
    let mut failed = 0;
    let mut skipped = 0;
    let legs: Vec<_> = subjects
        .iter()
        .filter(|row| {
            crate::lang::compare::CompareLeg::CANONICAL
                .iter()
                .any(|leg| leg.as_str() == row.name)
        })
        .map(|row| {
            let not_run_reason = match &row.run_status {
                LegRunStatus::NotRun(reason) => {
                    skipped += 1;
                    if !matches!(reason, crate::lang::compare::NotRunReason::NoCases) {
                        gaps.push(GapItem {
                            severity: GapSeverity::Hygiene,
                            axis: "canonical-legs".into(),
                            id: row.name.clone(),
                            file: None,
                            summary: format!("`{}` NOT RUN: {reason}", row.name),
                            action: format!("Enable `{}` and verify the toolchain", row.name),
                        });
                    }
                    Some(reason.to_string())
                }
                LegRunStatus::Ran => {
                    if row.does_not_hold > 0 || row.inconclusive > 0 {
                        failed += 1;
                    }
                    None
                }
            };
            LegHeader {
                name: row.name.clone(),
                run_status: row.run_status.clone(),
                holds: row.runtime_holds + row.static_refusal_holds,
                domain: row.runtime_domain + row.static_refusal_domain,
                not_run_reason,
            }
        })
        .collect();
    axes.push(AxisScore::build(
        "checks",
        "canonical-legs",
        "Canonical Kayo Legs (5)",
        false,
        legs.len() - failed - skipped,
        failed,
        0,
        skipped,
        "all-cases",
    ));
    legs
}

#[cfg(test)]
mod tests {
    use super::{CaseTally, Check, ProofAuditSummary, law_gaps, self_test_axis};
    use crate::lang::audit::LawsRequirement;
    use crate::lang::prove::ProofLawRow;
    use crate::lang::audit::review::{ReviewLedger, reconcile_case};
    use crate::lang::audit::{
        AuditReport, CuratedMutationRow, CuratedMutationSummary, ObligationRow, SOUNDNESS_FAULT,
        SpecCoverageReport,
    };
    use crate::lang::audit::{AxisStatus, CaseAuditEntry, CaseKind, GapSeverity, LegCell, LegCellStatus};
    use std::collections::BTreeMap;
    use std::path::Path;

    fn case(
        id: &str,
        outcome_kind: &str,
        parity_ok: bool,
        legs: &[(&str, LegCellStatus)],
    ) -> CaseAuditEntry {
        CaseAuditEntry {
            id: id.to_owned(),
            path: format!("{id}.kayo"),
            group_key: String::new(),
            group_label: String::new(),
            description: String::new(),
            outcome_kind: outcome_kind.to_owned(),
            outcome_summary: String::new(),
            legs: legs
                .iter()
                .map(|(name, status)| {
                    (
                        (*name).to_owned(),
                        LegCell {
                            status: *status,
                            output: None,
                            detail: None,
                        },
                    )
                })
                .collect::<BTreeMap<_, _>>(),
            parity_ok,
            mutants_killed: Vec::new(),
            mutants_survived: Vec::new(),
            rule_hits: BTreeMap::new(),
            review: reconcile_case(id, Path::new(id), "", &ReviewLedger::default(), None),
            source: String::new(),
        }
    }

    #[test]
    fn false_and_failed_laws_are_gaps_that_never_ask_for_a_proof() {
        let row = |law_name: &str, status: &str| ProofLawRow {
            case_id: "spec".to_owned(),
            law_name: law_name.to_owned(),
            status: status.to_owned(),
            discharge: None,
            detail: "detail".to_owned(),
        };
        let falsified = Check::Falsified {
            witness: "[0, 0, 0]".to_owned(),
            shrink_steps: 1,
            seed: "7".to_owned(),
        };
        let error = Check::Error {
            message: "no generated value".to_owned(),
        };
        let proofs = ProofAuditSummary {
            laws: vec![
                row("wrong", "unknown"),
                row("broken", "unknown"),
                row("open", "unknown"),
                row("refuted", "refuted"),
                row("crashed", "tool-error"),
                row("proved", "proved"),
            ],
            lean_checks: BTreeMap::from([
                ("spec::wrong".to_owned(), falsified),
                ("spec::broken".to_owned(), error),
                ("spec::open".to_owned(), Check::Passed { tests: 500 }),
            ]),
            ..ProofAuditSummary::default()
        };
        let cases = [case("spec", "finished", true, &[])];
        for requirement in [LawsRequirement::default(), LawsRequirement::AllProved] {
            let gaps = law_gaps(&proofs, requirement, &cases);
            let mut expected = vec![
                ("spec::broken", GapSeverity::Soundness),
                ("falsified_law::spec::wrong", GapSeverity::Soundness),
                ("spec::open", GapSeverity::Proof),
                ("falsified_law::spec::refuted", GapSeverity::Soundness),
                ("spec::crashed", GapSeverity::Proof),
            ];
            if requirement == LawsRequirement::AllProved {
                expected.remove(2);
            }
            let found: Vec<_> = gaps.iter().map(|g| (g.id.as_str(), g.severity)).collect();
            assert_eq!(found, expected);
            for gap in &gaps {
                assert_eq!(gap.file.as_deref(), Some("spec.kayo"));
                assert_eq!(gap.action.contains("Lean"), gap.id == "spec::open", "{gap:?}");
            }
            assert!(gaps[1].summary.contains("counterexample: [0, 0, 0]"));
        }
    }

    #[test]
    fn next_lists_a_law_falsified_by_the_search_first() {
        use crate::lang::audit::next_worklist::{NextWorklist, WorklistKind};
        use crate::lang::audit::{AuditOptions, html::render_audit_html, run_audit};
        if !crate::lang::prove::z3_available() {
            return;
        }
        let dir = tempfile::tempdir().expect("tempdir");
        let file = dir.path().join("laws.kayo");
        let source = "law too_short: forall xs: List<Int>. List::len(xs) < 3;\ntest t { 1 }\n";
        std::fs::write(&file, source).expect("write");
        let report = run_audit(
            &file,
            &AuditOptions {
                legs: vec![crate::lang::compare::CompareLeg::CoreEval],
                run_mutations: false,
                ..AuditOptions::default()
            },
        )
        .expect("audit");
        let next = NextWorklist::from_report(&report, 1);
        assert_eq!(next.items[0].id, "falsified_law::laws::too_short");
        assert_eq!(next.items[0].kind, WorklistKind::OpenLaw);
        assert!(next.items[0].summary.contains("[0, 0, 0]"));
        assert!(report.gaps.iter().all(|g| !g.action.contains("Discharge via Lean")));
        let prefix = "Rust law search falsified [[0, 0, 0]]";
        assert!(report.soundness_failures.iter().any(|f| f.starts_with(prefix)));
        assert!(render_audit_html(&report, false).contains(prefix));
    }

    #[test]
    fn self_test_axis_fails_soundness_unless_the_leg_passes_or_did_not_run() {
        let cases = [case(
            "spec::t",
            "finished",
            false,
            &[
                ("core-eval", LegCellStatus::Agree),
                ("kore-lean", LegCellStatus::NotRun),
                ("lean", LegCellStatus::Incomplete),
                ("native", LegCellStatus::Disagree),
                ("symbolic", LegCellStatus::Error),
            ],
        )];
        let mut failures = Vec::new();
        let mut gaps = Vec::new();
        let axis = self_test_axis(&cases, &mut failures, &mut gaps);
        assert_eq!((axis.passed, axis.failed, axis.uncovered), (1, 3, 1));
        assert_eq!(axis.status, AxisStatus::Fail);
        assert_eq!(
            failures,
            [
                "Self-test `spec::t` failed on `lean`",
                "Self-test `spec::t` failed on `native`",
                "Self-test `spec::t` failed on `symbolic`",
            ]
        );
        let soundness = gaps
            .iter()
            .filter(|g| g.severity == GapSeverity::Soundness)
            .count();
        assert_eq!((soundness, gaps.len()), (3, 4));
    }

    #[test]
    fn case_partition_is_disjoint_and_waived_disagreement_counts_only_as_failed() {
        let cases = vec![
            case("holds", "finished", true, &[("core-eval", LegCellStatus::Agree)]),
            case("waived", "waived", true, &[("core-eval", LegCellStatus::Disagree)]),
            case(
                "waived-object-fail",
                "waived",
                false,
                &[
                    ("core-eval", LegCellStatus::Agree),
                    ("object:native", LegCellStatus::Disagree),
                ],
            ),
            case("incomplete", "error", false, &[("lean", LegCellStatus::Incomplete)]),
            case("gap", "gap", true, &[("core-eval", LegCellStatus::Gap)]),
            case("gap-object-fail", "gap", false, &[("object:native", LegCellStatus::Error)]),
            case("xpass", "xpass", false, &[("core-eval", LegCellStatus::Agree)]),
            case("skipped", "finished", true, &[("core-eval", LegCellStatus::NotRun)]),
            case("failed-no-legs", "error", false, &[]),
        ];
        assert_eq!(cases[2].determination_kind(), CaseKind::Failed);
        let t = CaseTally::of(&cases);
        assert_eq!(
            t,
            CaseTally {
                skipped: 1,
                failed: 3,
                incomplete: 1,
                waived: 1,
                gaps: 1,
                xpass: 1,
                holds: 1,
            }
        );
        assert_eq!(
            t.skipped + t.failed + t.incomplete + t.waived + t.gaps + t.xpass + t.holds,
            cases.len()
        );
        let eligible: Vec<_> = cases
            .iter()
            .filter(|c| c.is_credit_eligible())
            .map(|c| c.id.as_str())
            .collect();
        assert_eq!(eligible, ["holds"]);
    }

    fn finalized(
        coverage: SpecCoverageReport,
        curated: Option<CuratedMutationSummary>,
        proofs: ProofAuditSummary,
    ) -> AuditReport {
        let plan = super::EffectiveExecutionPlan::resolve(
            &crate::audit::PlanRequest::default(),
            &crate::audit::ManifestPlanInputs::default(),
        );
        super::finalize_audit_report(
            "t".to_owned(),
            "t".to_owned(),
            "REVIEW.toml".to_owned(),
            "p".to_owned(),
            "source".to_owned(),
            None,
            &super::FlowAuditMetadata::default(),
            &plan,
            Vec::new(),
            false,
            1,
            vec![case("c1", "finished", true, &[("core-eval", LegCellStatus::Agree)])],
            coverage,
            super::MutationKillReport::default(),
            curated,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            proofs,
        )
    }

    #[test]
    fn a_fault_of_a_curated_mutant_or_a_query_fails_soundness_and_the_gate() {
        let curated = |fault: Option<&str>| CuratedMutationSummary {
            total: 1,
            executed: true,
            entries: vec![CuratedMutationRow {
                id: "m".to_owned(),
                status: if fault.is_some() { SOUNDNESS_FAULT } else { "killed" }.to_owned(),
                holds: fault.is_none(),
                soundness_fault: fault.map(str::to_owned),
                ..CuratedMutationRow::default()
            }],
            ..CuratedMutationSummary::default()
        };
        let obligation = |faults: &[&str]| SpecCoverageReport {
            obligations: vec![ObligationRow {
                id: "o".to_owned(),
                category: String::new(),
                description: String::new(),
                reached: faults.is_empty(),
                matched: vec!["query:q@a".to_owned()],
                missing: Vec::new(),
                soundness_faults: faults.iter().map(|&f| f.to_owned()).collect(),
                witness_cases: Vec::new(),
                pin_all_witnesses: false,
                found_by: None,
                rationale: None,
            }],
            ..SpecCoverageReport::default()
        };
        let run = |coverage, curated| finalized(coverage, Some(curated), ProofAuditSummary::default());
        let clean = run(obligation(&[]), curated(None));
        assert!(clean.soundness_ok, "{:?}", clean.soundness_failures);
        let faults = [
            ("curated-mutations", "m", run(obligation(&[]), curated(Some("t: r")))),
            ("declared-obligations", "o", run(obligation(&["t: r"]), curated(None))),
        ];
        for (axis, id, report) in faults {
            assert!(!report.soundness_ok && !report.gate_ok, "{axis}");
            for failures in [&report.soundness_failures, &report.gate_failures] {
                assert!(failures.iter().any(|f| f.ends_with("has a soundness fault: t: r")));
            }
            let found: Vec<_> = report.gaps.iter().filter(|g| g.axis == axis).collect();
            assert_eq!(found.len(), 1, "{found:?}");
            assert_eq!((found[0].severity, found[0].id.as_str()), (GapSeverity::Soundness, id));
        }
    }

    #[test]
    fn explicit_laws_axis_credits_lean_kernel_verified_laws_and_separates_waivers() {
        let proofs = ProofAuditSummary {
            laws_total: 4,
            laws_proved: 1,
            laws_unknown: 3,
            laws: vec![
                ProofLawRow {
                    case_id: "spec".to_owned(),
                    law_name: "z3_ok".to_owned(),
                    status: "proved".to_owned(),
                    detail: String::new(),
                    discharge: None,
                },
                ProofLawRow {
                    case_id: "spec".to_owned(),
                    law_name: "lean_ok".to_owned(),
                    status: "unknown".to_owned(),
                    detail: "outside typed SMT fragment".to_owned(),
                    discharge: Some("verified by Proofs.law_lean_ok".to_owned()),
                },
                ProofLawRow {
                    case_id: "spec".to_owned(),
                    law_name: "waived_one".to_owned(),
                    status: "unknown".to_owned(),
                    detail: "outside typed SMT fragment".to_owned(),
                    discharge: Some("waived (documented exception)".to_owned()),
                },
                ProofLawRow {
                    case_id: "spec".to_owned(),
                    law_name: "still_open".to_owned(),
                    status: "unknown".to_owned(),
                    detail: "outside typed SMT fragment".to_owned(),
                    discharge: None,
                },
            ],
            ..ProofAuditSummary::default()
        };
        let report = finalized(SpecCoverageReport::default(), None, proofs);
        let ax = report
            .axes
            .iter()
            .find(|a| a.key == "z3-laws")
            .expect("z3-laws axis");
        assert_eq!(ax.label, "Explicit Laws [Z3 / Lean 4]");
        assert_eq!((ax.passed, ax.failed, ax.waived, ax.uncovered, ax.total), (2, 0, 1, 1, 4));
    }

    #[test]
    fn failing_or_surviving_curated_mutants_fail_the_gate() {
        let curated = CuratedMutationSummary {
            path: "MUTATIONS.toml".to_owned(),
            total: 4,
            killed: 2,
            survived: vec!["m-surv".to_owned()],
            executed: true,
            entries: vec![
                CuratedMutationRow {
                    id: "m-kill-1".to_owned(),
                    status: "killed".to_owned(),
                    holds: true,
                    ..CuratedMutationRow::default()
                },
                CuratedMutationRow {
                    id: "m-kill-2".to_owned(),
                    status: "killed".to_owned(),
                    holds: true,
                    ..CuratedMutationRow::default()
                },
                CuratedMutationRow {
                    id: "m-surv".to_owned(),
                    status: "survived".to_owned(),
                    holds: false,
                    ..CuratedMutationRow::default()
                },
                CuratedMutationRow {
                    id: "m-unpinned".to_owned(),
                    status: "static_refused_unpinned".to_owned(),
                    holds: false,
                    ..CuratedMutationRow::default()
                },
            ],
        };
        let report = finalized(
            SpecCoverageReport::default(),
            Some(curated),
            ProofAuditSummary::default(),
        );
        assert!(report.soundness_ok, "{:?}", report.soundness_failures);
        assert!(!report.gate_ok, "curated mutation failures must fail --gate");
        assert!(
            report.gate_failures.iter().any(|f| {
                f.contains("Curated mutations (MUTATIONS.toml)")
                    && f.contains("2 of 4")
                    && f.contains("`m-surv` (survived)")
                    && f.contains("`m-unpinned` (static_refused_unpinned)")
            }),
            "{:?}",
            report.gate_failures
        );
    }
}
