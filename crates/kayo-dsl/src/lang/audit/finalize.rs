#![forbid(unsafe_code)]
//! Disjoint scorecard assembly, soundness banner computation, gap ranking, and gate verdicts.

use super::grammar_analysis::GrammarClassRequirement;
use super::review::CaseReviewStatus;
use super::{
    AuditOptions, AuditReport, AxisScore, CaseAuditEntry, CuratedMutationSummary,
    FlowAuditMetadata, FlowPropertyResult, GapItem, GapSeverity, LegCellStatus, LegHeader,
    LegRunStatus, ProofAuditSummary, SpecCoverageReport, SubjectRow,
};
use crate::lang::hillclimb::MutationKillReport;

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
    opts: &AuditOptions,
    subjects: Vec<SubjectRow>,
    no_tests: bool,
    corpus_len: usize,
    cases: Vec<CaseAuditEntry>,
    coverage: SpecCoverageReport,
    mutations: MutationKillReport,
    curated_mutations: Option<CuratedMutationSummary>,
    properties: Vec<FlowPropertyResult>,
    mut proofs: ProofAuditSummary,
) -> AuditReport {
    let mut soundness_failures = Vec::new();
    let mut gaps = Vec::new();
    let mut axes = Vec::new();

    // --- Section 1: Checks & Projections ---
    let (corpus, self_tests) = cases.split_at(corpus_len);
    let p_waived = corpus.iter().filter(|c| c.outcome_kind == "waived").count();
    let p_inc = corpus
        .iter()
        .filter(|c| {
            !c.parity_ok
                && c.legs
                    .values()
                    .any(|l| l.status == LegCellStatus::Incomplete)
                && !c
                    .legs
                    .values()
                    .any(|l| matches!(l.status, LegCellStatus::Error | LegCellStatus::Disagree))
        })
        .count();
    let p_dnh = corpus.iter().filter(|c| !c.parity_ok).count() - p_inc;
    let skipped = corpus
        .iter()
        .filter(|case| {
            case.parity_ok
                && case.outcome_kind != "waived"
                && case.legs.iter().all(|(name, cell)| {
                    name.starts_with("oracle:")
                        || matches!(cell.status, LegCellStatus::NotRun | LegCellStatus::NotApplicable)
                })
        })
        .count();
    let p_holds = corpus.len() - p_dnh - p_inc - p_waived - skipped;
    axes.push(AxisScore::build(
        "checks",
        "checks",
        format!("Subject Checks (projection: {projection_label})"),
        skipped == 0 || p_inc > 0,
        p_holds,
        p_dnh,
        p_waived,
        p_inc + skipped,
        "all-cases",
    ));
    if p_dnh > 0 || p_inc > 0 {
        soundness_failures.push(format!(
            "Check determination failure: {p_dnh} DoesNotHold, {p_inc} Inconclusive"
        ));
        for c in corpus.iter().filter(|c| !c.parity_ok) {
            gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: "checks".to_owned(),
                id: c.id.clone(),
                file: Some(c.path.clone()),
                summary: format!("DoesNotHold on `{}` ({})", c.id, c.outcome_summary),
                action: format!("Inspect failing subject(s) on `{}`", c.path),
            });
        }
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
        ));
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
        .filter(|law| law.status == "unknown")
        .map(|law| format!("{}::{}", law.case_id, law.law_name))
        .collect();
    if !self_tests.is_empty() {
        let mut passed = 0;
        let mut failed = 0;
        let mut incomplete = 0;
        for case in self_tests {
            for (name, cell) in &case.legs {
                let severity = match cell.status {
                    LegCellStatus::Disagree | LegCellStatus::Error => {
                        failed += 1;
                        soundness_failures
                            .push(format!("Self-test `{}` failed on `{name}`", case.id));
                        GapSeverity::Soundness
                    }
                    LegCellStatus::Incomplete | LegCellStatus::NotRun => {
                        incomplete += 1;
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
        axes.push(AxisScore::build(
            "checks",
            "spec-self-tests",
            "Specification self-tests by leg",
            false,
            passed,
            failed,
            0,
            incomplete,
            "all-cases",
        ));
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
        for o in coverage.obligations.iter().filter(|o| !o.reached) {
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

    // --- Section 2b: Mutant Kills (measures corpus strength alongside Coverage) ---
    if let Some(cur) = &curated_mutations
        && cur.executed
        && cur.total > 0
    {
        axes.push(AxisScore::build(
            "coverage",
            "curated-mutations",
            "Spec Misunderstandings (MUTATIONS.toml)",
            false,
            cur.killed,
            0,
            0,
            cur.survived.len(),
            "mutations",
        ));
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
    if opts.run_mutations {
        axes.push(AxisScore::build(
            "coverage",
            "mutations",
            "Mutant Kills (surface AST + Core-IR)",
            false,
            mutations.killed,
            0,
            0,
            mutations.survived.len(),
            "mutations",
        ));
        for s in &mutations.survived {
            let (cid, mtag) = s.split_once("::").unwrap_or((s.as_str(), ""));
            gaps.push(GapItem {
                severity: GapSeverity::Mutation,
                axis: "mutations".to_owned(),
                id: s.clone(),
                file: cases.iter().find(|c| c.id == cid).map(|c| c.path.clone()),
                summary: format!("Surviving mutant `{mtag}` in `{cid}`"),
                action: format!("Strengthen assertions in `{cid}` to kill `{mtag}`"),
            });
        }
    }

    // --- Section 1b: User-Declared Metamorphic Properties (`[[property]]` in FLOW.toml) ---
    if !properties.is_empty() {
        let prop_fail = properties.iter().filter(|p| !p.holds).count();
        let prop_holds = properties.len().saturating_sub(prop_fail);
        axes.push(AxisScore::build(
            "checks",
            "properties",
            "Declared Properties (hillclimb.toml)",
            true,
            prop_holds,
            prop_fail,
            0,
            0,
            "all-cases",
        ));
        for p in &properties {
            if !p.holds {
                soundness_failures.push(format!(
                    "Property `{}` DoesNotHold ({} witness(es))",
                    p.name,
                    p.failures.len()
                ));
                for f in &p.failures {
                    gaps.push(GapItem {
                        severity: GapSeverity::Soundness,
                        axis: "properties".to_owned(),
                        id: p.name.clone(),
                        file: Some(target.clone()),
                        summary: format!("Property `{}` DoesNotHold: {f}", p.name),
                        action: "Inspect participating cases in hillclimb.toml".to_owned(),
                    });
                }
            }
        }
    }

    // --- Section 4: Formal Proofs (organized by Proof Obligation Kind + Prover) ---
    if opts.run_prove {
        if proofs.laws_total > 0 {
            axes.push(AxisScore::build(
                "proofs",
                "z3-laws",
                "Explicit Laws [Z3]",
                true,
                proofs.laws_proved,
                proofs.laws_refuted,
                0,
                proofs.laws_unknown,
                "proofs",
            ));
            for (law, status) in &proofs.lean_checks {
                if matches!(
                    status,
                    crate::lang::backend::lean::obligations::Check::Falsified { .. }
                ) {
                    soundness_failures.push(format!("KayoPlausible {status} for {law}"));
                }
            }
            if proofs.laws_refuted > 0 {
                soundness_failures.push(format!(
                    "Z3 refuted {} law(s) with counterexamples",
                    proofs.laws_refuted
                ));
            }
            for row in &proofs.laws {
                if row.status == "refuted" {
                    gaps.push(GapItem {
                        severity: GapSeverity::Soundness,
                        axis: "z3-laws".to_owned(),
                        id: format!("{}::{}", row.case_id, row.law_name),
                        file: cases
                            .iter()
                            .find(|c| c.id == row.case_id)
                            .map(|c| c.path.clone()),
                        summary: format!("Z3 refuted law `{}`: {}", row.law_name, row.detail),
                        action: "Fix law/rule counterexample exposed by Z3".to_owned(),
                    });
                } else if row.status == "unknown" {
                    gaps.push(GapItem {
                        severity: GapSeverity::Proof,
                        axis: "z3-laws".to_owned(),
                        id: format!("{}::{}", row.case_id, row.law_name),
                        file: cases
                            .iter()
                            .find(|c| c.id == row.case_id)
                            .map(|c| c.path.clone()),
                        summary: format!("Z3 inconclusive on `{}`: {}", row.law_name, row.detail),
                        action: "Discharge via Lean 4 or tighten SMT fragment".to_owned(),
                    });
                }
            }
        }
        let ov_total = proofs.overlaps_disjoint + proofs.overlaps_found + proofs.overlaps_unknown;
        if ov_total > 0 {
            axes.push(AxisScore::build(
                "proofs",
                "z3-overlaps",
                "Rule Determinism [Static + Z3]",
                true,
                proofs.overlaps_disjoint,
                proofs.overlaps_found,
                0,
                proofs.overlaps_unknown,
                "proofs",
            ));
            if proofs.overlaps_found > 0 {
                soundness_failures.push(format!(
                    "Z3 found {} overlapping rule pair(s)",
                    proofs.overlaps_found
                ));
            }
            for ov in &proofs.overlaps {
                if ov.status == "overlapping" {
                    gaps.push(GapItem {
                        severity: GapSeverity::Soundness,
                        axis: "z3-overlaps".to_owned(),
                        id: format!("{}::{}::{}", ov.case_id, ov.machine, ov.pair),
                        file: cases
                            .iter()
                            .find(|c| c.id == ov.case_id)
                            .map(|c| c.path.clone()),
                        summary: format!("Overlapping rules `{}` on `{}`", ov.pair, ov.machine),
                        action: "Make rule guards mutually exclusive".to_owned(),
                    });
                }
            }
        }

        // Lean 4 Codec Roundtrips (`mapping <->`)
        let rt_rows: Vec<_> = proofs
            .lean_theorems
            .iter()
            .filter(|t| t.kind == "codec-roundtrip")
            .collect();
        if !rt_rows.is_empty() {
            let rt_proved = rt_rows.iter().filter(|t| t.status == "proved").count();
            let rt_bad = rt_rows.iter().filter(|t| !t.zero_sorry).count();
            let rt_unchecked = rt_rows.len().saturating_sub(rt_proved + rt_bad);
            axes.push(AxisScore::build(
                "proofs",
                "lean-roundtrips",
                "Codec Roundtrips [Lean 4]",
                false,
                rt_proved,
                rt_bad,
                0,
                rt_unchecked,
                "proofs",
            ));
            if rt_bad > 0 {
                soundness_failures.push(format!(
                    "Lean 4 codec roundtrip theorem(s) contained sorry/axiom: {rt_bad}"
                ));
            }
        }

        // Lean 4 Executable Step Soundness (`MStep? → MStep`)
        let ss_rows: Vec<_> = proofs
            .lean_theorems
            .iter()
            .filter(|t| t.kind == "step-soundness")
            .collect();
        if !ss_rows.is_empty() {
            let ss_proved = ss_rows.iter().filter(|t| t.status == "proved").count();
            let ss_bad = ss_rows.iter().filter(|t| !t.zero_sorry).count();
            let ss_unchecked = ss_rows.len().saturating_sub(ss_proved + ss_bad);
            axes.push(AxisScore::build(
                "proofs",
                "lean-step-sound",
                "Step Soundness [Lean 4]",
                false,
                ss_proved,
                ss_bad,
                0,
                ss_unchecked,
                "proofs",
            ));
            if ss_bad > 0 {
                soundness_failures.push(format!(
                    "Lean 4 step_sound theorem(s) contained sorry/axiom: {ss_bad}"
                ));
            }
        }

        // Grammar Unambiguity / Class (`LL(1)` / `LR(1)` / `GLR` / `Data-Dependent`)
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

        let bounds_total = proofs.bounds_safe + proofs.bounds_warnings.len();
        if bounds_total > 0 {
            axes.push(AxisScore::build(
                "proofs",
                "z3-bounds",
                "Arithmetic Bounds [Z3, advisory]",
                false,
                proofs.bounds_safe,
                0,
                0,
                proofs.bounds_warnings.len(),
                "proofs",
            ));
        }
    }

    // --- Section 5: Sign-Off & Waivers (`REVIEW.toml`) ---
    let rev_approved = cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::Approved)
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
            CaseReviewStatus::Approved | CaseReviewStatus::Waived => {}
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
    gaps.sort_by(|a, b| a.severity.cmp(&b.severity).then_with(|| a.id.cmp(&b.id)));

    // Evaluate `[audit]` thresholds from `FLOW.toml`
    let mut gate_failures = soundness_failures.clone();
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
    let th = &flow_meta.audit;
    if let Some(min_m) = th.min_mutation_kill_pct
        && let Some(ax) = axes.iter().find(|a| a.key == "mutations")
        && u16::from(min_m) * 10 > ax.floor_pct_tenths
    {
        gate_failures.push(format!(
            "Mutant kill rate {} ({}/{}) below threshold {min_m}%",
            ax.pct_display, ax.passed, ax.total
        ));
    }
    if let Some(min_r) = th.min_rule_coverage_pct
        && let Some(ax) = axes.iter().find(|a| a.key == "rule-obligations")
        && u16::from(min_r) * 10 > ax.floor_pct_tenths
    {
        gate_failures.push(format!(
            "Rule obligation coverage {} ({}/{}) below threshold {min_r}%",
            ax.pct_display, ax.passed, ax.total
        ));
    }
    if let Some(min_g) = th.min_grammar_coverage_pct
        && let Some(ax) = axes.iter().find(|a| a.key == "grammar-obligations")
        && u16::from(min_g) * 10 > ax.floor_pct_tenths
    {
        gate_failures.push(format!(
            "Grammar production coverage {} ({}/{}) below threshold {min_g}%",
            ax.pct_display, ax.passed, ax.total
        ));
    }
    if let Some(min_ob) = th.min_obligation_coverage_pct
        && let Some(ax) = axes.iter().find(|a| a.key == "declared-obligations")
        && u16::from(min_ob) * 10 > ax.floor_pct_tenths
    {
        gate_failures.push(format!(
            "Declared obligation coverage {} ({}/{}) below threshold {min_ob}%",
            ax.pct_display, ax.passed, ax.total
        ));
    }
    if th.require_signed_off && (rev_changed + rev_new + rev_stale) > 0 {
        gate_failures.push(format!(
            "Human sign-off required: {} case(s) pending",
            rev_changed + rev_new + rev_stale
        ));
    }
    if th.fail_on_bounds_warnings && !proofs.bounds_warnings.is_empty() {
        gate_failures.push(format!(
            "Z3 reported {} arithmetic bounds warning(s)",
            proofs.bounds_warnings.len()
        ));
    }

    if th.require_compiler_diagnostics
        && let Some(ax) = axes.iter().find(|a| a.key == "compiler-diagnostics")
        && ax.uncovered > 0
    {
        gate_failures.push(format!(
            "Compiler diagnostic coverage {} ({}/{}) has {} uncovered static refusal code(s)",
            ax.pct_display, ax.passed, ax.total, ax.uncovered
        ));
    }

    let soundness_ok = soundness_failures.is_empty();
    let gate_ok = gate_failures.is_empty();

    AuditReport {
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
        mutations,
        curated_mutations,
        properties,
        proofs,
        cases,
        orphan_review_ids: Vec::new(),
        transforms: None,
    }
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
        .take(crate::lang::compare::CompareLeg::CANONICAL.len())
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
