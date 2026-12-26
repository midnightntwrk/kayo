#![forbid(unsafe_code)]
//! Direct connections between `kayo hillclimb` and Kayo's verification subsystems:
//! - In-process refinement adequacy (`Q0`–`Q6`) when a specification declares `refinement`s;
//! - Bounded crash refinement of every `refinement` with a `crash` clause;
//! - Read-only CAS campaign freshness & optional `[hillclimb.campaigns]` gating (`fuzz`, `cliffs`,
//!   `crash-dst`, `refine`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use kayo_lang_eval::lang::core_eval::{
    BarrierSite, CrashCoverageMode, CrashDiagnosis, CrashRefinementConfig, CrashRefinementFailure,
    CrashRefinementReport, CrashStatus, check_all_crash_refinements,
    eval_program_all_tests_with_rich_coverage,
};
use kayo_lang_verify::lang::adequacy::{
    DEFAULT_REFINEMENT_MUTANTS_PER_ORIGIN, collect_refinement_ub_observations, current_utc_iso_date,
    prove_dead_branches_for_refinement, q2_executed_hooks_gate, resolve_ct_claim,
};
use kayo_lang_verify::lang::campaign::{
    CampaignFreshness, CampaignFreshnessRow, CampaignKind, CampaignRequirements, CampaignStatus,
    canonical_project_id, inspect_campaign_freshness,
};
use kayo_lang_verify::lang::funnel_v2::{
    GateFailure, GateId, GateResult, MutationScope, NonVacuityEvidence, StageOutcome,
    collect_q0_observations, run_scoped_mutation_kills,
};
use kayo_lang_verify::lang::hillclimb::is_root_package_decl;
use serde::{Deserialize, Serialize};

use super::adequacy_v2::{AdequacyAuditInputs, non_vacuity_evidence, run_adequacy_v2};
use super::{AuditReport, AxisScore, FlowAuditMetadata, GapItem, GapSeverity};
use crate::lang::cache::{ArtifactCache, ToolchainId};
use crate::lang::canonical::canonicalize_val;
use crate::lang::core_hash::CoreDigestTable;
use crate::lang::core_ir::{CoreProgram, DeclNamespace, FnOrigin, TypeExpr};
use crate::lang::coverage::RichCaseCoverage;
use crate::lang::val::CodeInterner;

/// One adequacy gate determination recorded for a refinement during `kayo hillclimb`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefinementGateRow {
    /// Gate code (`"Q0"`..`"Q6"`).
    pub gate: String,
    /// `"passed"`, `"failed"`, or `"skipped"`.
    pub status: String,
    /// Concise factual summary or diagnostic.
    pub detail: String,
    /// Optional concrete failure witness.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<String>,
    /// Optional blamed artifact (`"spec-contract"`, `"impl-code"`, `"proof-file"`, `"toolchain"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub blame: Option<String>,
}

/// Adequacy summary for one declared `refinement` in `kayo hillclimb`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefinementAdequacyRow {
    /// Refinement name.
    pub refinement: String,
    /// Implementation subject type name.
    pub impl_ty: String,
    /// Specification subject type name.
    pub spec_ty: String,
    /// `true` iff every evaluated gate (`Q0`..`Q6`) passed or was skipped.
    pub complete: bool,
    /// Per-gate determinations in gate order.
    pub gates: Vec<RefinementGateRow>,
}

/// One crash image from which recovery does not refine the specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrashDstFailureRow {
    /// Number of crashes in the run.
    pub depth: usize,
    /// Rule after which the last crash happened.
    pub crash_rule: String,
    /// Index of that step in its epoch.
    pub crash_step_index: usize,
    /// Fault of the last crash for each persistent tape, as `tape = fault`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub faults: Vec<String>,
    /// What the recovered implementation shows and what the specification allows.
    pub observed_mismatch: String,
    /// `"MissingBarrier"`, `"AtomicityOrRecovery"`, or `"RecoveryFailed"`.
    pub diagnosis: String,
    /// Explanation of the diagnosis.
    pub detail: String,
    /// Every barrier that a `"MissingBarrier"` repair needs; no barrier can be left out.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub barriers: Vec<String>,
}

/// Crash check of one `refinement` with a `crash` clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrashDstRefinementRow {
    /// Refinement name.
    pub refinement: String,
    /// Implementation machine.
    pub impl_machine: String,
    /// Specification machine.
    pub spec_machine: String,
    /// `"passed"`, `"failed"`, or `"inconclusive"`.
    pub status: String,
    /// `"Exhaustive"` or `"Sampled"`.
    pub coverage: String,
    /// Schedules of observed calls that were crashed.
    pub traces_checked: usize,
    /// Distinct crash images from which recovery ran.
    pub images_checked: usize,
    /// Images with neither a failure nor a missing verdict; `0` when the check is inconclusive.
    pub passed_images: usize,
    /// Faults, crash points and images without a verdict.
    #[serde(default)]
    pub undecided_images: usize,
    /// Images after one crash.
    pub depth1_images: usize,
    /// Images after two or more crashes.
    pub depth2_images: usize,
    /// One row per failing image.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub failures: Vec<CrashDstFailureRow>,
    /// What was not checked, and why.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

/// Crash checks of every `refinement` with a `crash` clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrashDstAuditSummary {
    /// `"passed"`, `"failed"`, or `"inconclusive"`.
    pub status: String,
    /// `"Exhaustive"`, or `"Sampled"` when any refinement was sampled.
    pub coverage: String,
    /// Sum of [`CrashDstRefinementRow::images_checked`].
    pub images_checked: usize,
    /// Sum of [`CrashDstRefinementRow::passed_images`].
    pub passed_images: usize,
    /// Number of failing images.
    pub failed_images: usize,
    /// Sum of [`CrashDstRefinementRow::undecided_images`].
    #[serde(default)]
    pub undecided_images: usize,
    /// One row per checked refinement, in declaration order.
    pub refinements: Vec<CrashDstRefinementRow>,
}

fn type_head_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named(name, _) => name.clone(),
        other => format!("{other:?}"),
    }
}

fn gate_row(gate: GateId, result: &GateResult) -> RefinementGateRow {
    match result {
        Ok(StageOutcome::Passed { evidence }) => RefinementGateRow {
            gate: gate.code().to_owned(),
            status: "passed".to_owned(),
            detail: evidence.clone(),
            witness: None,
            blame: None,
        },
        Ok(StageOutcome::Skipped { reason }) => RefinementGateRow {
            gate: gate.code().to_owned(),
            status: "skipped".to_owned(),
            detail: reason.clone(),
            witness: None,
            blame: None,
        },
        Err(f) => RefinementGateRow {
            gate: gate.code().to_owned(),
            status: "failed".to_owned(),
            detail: f.detail.clone(),
            witness: f.witness.clone(),
            blame: Some(format!("{:?}", f.blame)),
        },
    }
}

/// Unified inputs for evaluating `Q0`–`Q7` refinement adequacy across `kayo hillclimb`,
/// `kayo refine`, and `kayo sign-off`.
#[expect(
    clippy::struct_excessive_bools,
    reason = "explicit per-gate evaluation toggles shared across CLI entrypoints"
)]
pub struct UnifiedAdequacyRequest<'a> {
    /// Sealed Core-IR program.
    pub core: &'a CoreProgram,
    /// Optional precomputed digest table (computed on demand when `include_q2` is set).
    pub table: Option<&'a CoreDigestTable>,
    /// Refinement names to evaluate.
    pub refinements: &'a [String],
    /// Rich coverage of `core`'s `test` corpus.
    pub rich: &'a RichCaseCoverage,
    /// `Q1` non-vacuity evidence.
    pub non_vacuity: NonVacuityEvidence,
    /// Optional `Q1` Z3 failure override.
    pub z3_q1_failure: Option<GateFailure>,
    /// Whether to run `Q5` scoped mutations.
    pub run_mutations: bool,
    /// Mutants drawn per origin for `Q5` (defaults to [`DEFAULT_REFINEMENT_MUTANTS_PER_ORIGIN`]).
    pub mutants_per_origin: usize,
    /// Whether to collect `Q3` UB witness pairs.
    pub include_ub: bool,
    /// Whether to evaluate `Q2` executed-hook parity.
    pub include_q2: bool,
    /// CLI `--secret` names for `Q6`.
    pub cli_secrets: &'a BTreeSet<String>,
    /// Optional CLI `--disclosure` function for `Q6`.
    pub disclosure: Option<&'a str>,
    /// Manifest `secret_tapes` map for `Q6`.
    pub secret_tapes: &'a BTreeMap<String, Vec<String>>,
    /// Waiver evaluation date (`YYYY-MM-DD`, e.g. [`current_utc_iso_date`] or `--as-of`).
    pub as_of: &'a str,
    /// Whether to prove unreachable branches dead with Z3 for `Q4`.
    pub prove_dead_branches: bool,
}

/// Unified per-refinement gate results returned by [`evaluate_refinements_unified`].
#[derive(Debug, Clone)]
pub struct UnifiedRefinementResult {
    /// Refinement name.
    pub refinement: String,
    /// Per-gate results in `Q0`…`Q7` order.
    pub results: Vec<(GateId, GateResult)>,
}

/// Single shared adequacy entrypoint consumed by both `kayo hillclimb` and `kayo refine` /
/// `kayo sign-off`.
#[must_use]
pub fn evaluate_refinements_unified(
    req: &UnifiedAdequacyRequest<'_>,
) -> Vec<UnifiedRefinementResult> {
    if req.refinements.is_empty() {
        return Vec::new();
    }
    let owned_table = if req.include_q2 && req.table.is_none() {
        Some(req.core.digest_table())
    } else {
        None
    };
    let table = req.table.or(owned_table.as_ref());

    req.refinements
        .iter()
        .map(|name| {
            let (observations, q0_failure) = match collect_q0_observations(req.core, name) {
                Ok(samples) => (Some(samples), None),
                Err(f) => (None, Some(f)),
            };
            let mutation = if req.run_mutations {
                MutationScope::for_refinement(req.core, name)
                    .map(|scope| run_scoped_mutation_kills(req.core, &scope, req.mutants_per_origin))
            } else {
                None
            };
            let mut interner = CodeInterner::new();
            let ub = req
                .include_ub
                .then(|| collect_refinement_ub_observations(req.core, name, &mut interner));
            let (ct, q6_failure) = match resolve_ct_claim(
                req.core,
                name,
                req.cli_secrets,
                req.disclosure,
                req.secret_tapes,
            ) {
                Ok(claim) => (claim, None),
                Err(f) => (None, Some(f)),
            };
            let z3_dead = if req.prove_dead_branches {
                prove_dead_branches_for_refinement(req.core, name, req.rich)
            } else {
                BTreeMap::new()
            };
            let audit = run_adequacy_v2(&AdequacyAuditInputs {
                core: req.core,
                refinement: name.clone(),
                observations,
                non_vacuity: Some(req.non_vacuity.clone()),
                hook_tapes: None,
                interner,
                ub,
                rich: Some(req.rich),
                fuzz_hits: BTreeSet::new(),
                z3_dead,
                waivers: Vec::new(),
                today: req.as_of.to_owned(),
                mutation,
                ct,
                submission: None,
            });
            let mut results = audit.report.results;
            for (gate, slot) in &mut results {
                match gate {
                    GateId::Q0 => {
                        if let Some(f) = &q0_failure {
                            *slot = Err(f.clone());
                        }
                    }
                    GateId::Q1 => {
                        if let Some(f) = &req.z3_q1_failure {
                            *slot = Err(f.clone());
                        }
                    }
                    GateId::Q2 => {
                        if let Some(tbl) = table {
                            *slot = q2_executed_hooks_gate(tbl, name);
                        }
                    }
                    GateId::Q6 => {
                        if let Some(f) = &q6_failure {
                            *slot = Err(f.clone());
                        }
                    }
                    _ => {}
                }
            }
            UnifiedRefinementResult {
                refinement: name.clone(),
                results,
            }
        })
        .collect()
}

/// Checks a v2 transparency log for active (unsuperseded) revocations or integrity failures and
/// attaches soundness failures / gaps to `report`.
#[cfg(not(target_arch = "wasm32"))]
pub fn attach_trust_revocations(
    log_path: &Path,
    target_display: &str,
    report: &mut AuditReport,
) {
    use kayo_lang_verify::lang::v2_store::{RevocationScope, TransparencyLog};

    let log = match TransparencyLog::open(log_path) {
        Ok(log) => log,
        Err(err) => {
            let msg = format!(
                "Transparency log `{}` failed verification: {err}",
                log_path.display()
            );
            report.soundness_ok = false;
            report.soundness_failures.push(msg.clone());
            report.gate_ok = false;
            report.gate_failures.push(msg.clone());
            report.gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: "trust-ledger".to_owned(),
                id: "trust-ledger::log-integrity".to_owned(),
                file: Some(target_display.to_owned()),
                summary: msg,
                action: format!(
                    "Repair or restore the transparency log at `{}`",
                    log_path.display()
                ),
            });
            return;
        }
    };
    let active = match log.active_revocations() {
        Ok(active) => active,
        Err(err) => {
            let msg = format!(
                "Transparency log `{}` could not be read: {err}",
                log_path.display()
            );
            report.soundness_ok = false;
            report.soundness_failures.push(msg.clone());
            report.gate_ok = false;
            report.gate_failures.push(msg.clone());
            return;
        }
    };
    if active.is_empty() {
        return;
    }
    report.axes.push(AxisScore::build(
        "proofs",
        "trust-ledger",
        "V2 Trust Log Revocations",
        true,
        0,
        active.len(),
        0,
        0,
        "gaps",
    ));
    for rev in active {
        let (kind, digest) = match rev.scope {
            RevocationScope::Cert(d) => ("cert", d),
            RevocationScope::Verdict(d) => ("verdict", d),
        };
        let msg = format!(
            "Revoked {kind} `blake3:{digest}` in `{}` (by {}, reason: {})",
            log_path.display(),
            rev.revoker,
            rev.reason
        );
        report.soundness_ok = false;
        report.soundness_failures.push(msg.clone());
        report.gate_ok = false;
        report.gate_failures.push(msg.clone());
        report.gaps.push(GapItem {
            severity: GapSeverity::Soundness,
            axis: "trust-ledger".to_owned(),
            id: format!("trust-ledger::revoked::{kind}::{digest}"),
            file: Some(target_display.to_owned()),
            summary: msg,
            action: format!(
                "Re-verify and sign off a replacement certificate for `{target_display}`"
            ),
        });
    }
}

/// Runs in-process refinement adequacy (`Q0`, `Q1`, `Q4`, `Q5`, `Q6`) for every root `refinement`
/// declared in `core` via [`evaluate_refinements_unified`] and attaches the
/// `refinement-adequacy` scorecard row and gaps.
pub(super) fn attach_refinement_adequacy(
    core: &CoreProgram,
    target_display: &str,
    flow_meta: &FlowAuditMetadata,
    run_mutations: bool,
    z3_checked: bool,
    waived: &BTreeSet<String>,
    report: &mut AuditReport,
) {
    let root_refs: Vec<_> = core
        .refinements
        .iter()
        .filter(|r| is_root_package_decl(&core.decl_modules, DeclNamespace::Refinement, &r.name))
        .collect();
    if root_refs.is_empty() {
        return;
    }

    let fallback_rich = if report.coverage.rich.is_none() {
        Some(eval_program_all_tests_with_rich_coverage(core, &BTreeMap::new()))
    } else {
        None
    };
    let rich = report
        .coverage
        .rich
        .as_deref()
        .or(fallback_rich.as_ref())
        .expect("fallback_rich populated when coverage.rich is None");
    let non_vacuity = non_vacuity_evidence(core, rich, &report.proofs.laws, z3_checked, waived);
    let refinement_names: Vec<String> = root_refs.iter().map(|r| r.name.clone()).collect();
    let empty_secrets = BTreeSet::new();
    let today = current_utc_iso_date();

    let unified = evaluate_refinements_unified(&UnifiedAdequacyRequest {
        core,
        table: None,
        refinements: &refinement_names,
        rich,
        non_vacuity,
        z3_q1_failure: None,
        run_mutations,
        mutants_per_origin: DEFAULT_REFINEMENT_MUTANTS_PER_ORIGIN,
        include_ub: false,
        include_q2: false,
        cli_secrets: &empty_secrets,
        disclosure: None,
        secret_tapes: &flow_meta.audit.secret_tapes,
        as_of: &today,
        prove_dead_branches: z3_checked,
    });

    let mut rows = Vec::with_capacity(root_refs.len());
    let mut passed = 0usize;
    let mut failed = 0usize;

    for (r, eval) in root_refs.into_iter().zip(unified) {
        let impl_name = type_head_name(&r.impl_ty);
        let spec_name = type_head_name(&r.spec_ty);
        let mut gates = Vec::new();
        let mut all_ok = true;
        for (gate, result) in eval.results {
            // Q2 (hook tapes), Q3 (fn-level UB), and Q7 (comparator harness) require external
            // `kayo refine` / `kayo sign-off` context when omitted in `hillclimb`; Q5 (mutation
            // adequacy) is skipped when mutations are explicitly disabled (`--no-mutations`).
            if matches!(gate, GateId::Q2 | GateId::Q3 | GateId::Q7)
                || (gate == GateId::Q5 && !run_mutations)
            {
                continue;
            }
            if result.is_err() {
                all_ok = false;
            }
            gates.push(gate_row(gate, &result));
        }
        if all_ok {
            passed += 1;
        } else {
            failed += 1;
            for g in gates.iter().filter(|g| g.status == "failed") {
                let summary = format!(
                    "Refinement `{}` failed adequacy gate {}: {}",
                    r.name, g.gate, g.detail
                );
                if matches!(g.gate.as_str(), "Q0" | "Q1" | "Q6") {
                    report.soundness_ok = false;
                    report.soundness_failures.push(summary.clone());
                    report.gate_ok = false;
                    report.gate_failures.push(summary.clone());
                } else {
                    report.gate_ok = false;
                    report.gate_failures.push(summary.clone());
                }
                report.gaps.push(GapItem {
                    severity: if matches!(g.gate.as_str(), "Q0" | "Q1" | "Q6") {
                        GapSeverity::Soundness
                    } else {
                        GapSeverity::Proof
                    },
                    axis: "refinement-adequacy".to_owned(),
                    id: format!("{}::{}", r.name, g.gate),
                    file: Some(target_display.to_owned()),
                    summary,
                    action: format!(
                        "Run `kayo refine {target_display}` and resolve `{}` on `{}`",
                        g.gate, r.name
                    ),
                });
            }
        }
        rows.push(RefinementAdequacyRow {
            refinement: r.name.clone(),
            impl_ty: impl_name,
            spec_ty: spec_name,
            complete: all_ok,
            gates,
        });
    }

    report.axes.push(AxisScore::build(
        "proofs",
        "refinement-adequacy",
        "Refinement Adequacy [Q0–Q6]",
        true,
        passed,
        failed,
        0,
        0,
        "proofs",
    ));
    report.refinement_adequacy = rows;
}

const fn crash_status_label(status: CrashStatus) -> &'static str {
    match status {
        CrashStatus::Passed => "passed",
        CrashStatus::Failed => "failed",
        CrashStatus::Inconclusive => "inconclusive",
    }
}

const fn crash_coverage_label(coverage: CrashCoverageMode) -> &'static str {
    match coverage {
        CrashCoverageMode::Exhaustive => "Exhaustive",
        CrashCoverageMode::Sampled => "Sampled",
    }
}

const fn crash_diagnosis_kind(diagnosis: &CrashDiagnosis) -> &'static str {
    match diagnosis {
        CrashDiagnosis::MissingBarrier { .. } => "MissingBarrier",
        CrashDiagnosis::AtomicityOrRecovery { .. } => "AtomicityOrRecovery",
        CrashDiagnosis::RecoveryFailed { .. } => "RecoveryFailed",
    }
}

fn barrier_site_text(site: &BarrierSite) -> String {
    let BarrierSite {
        machine,
        before_rule,
        after_rule,
        barrier_tape,
        barrier_rule,
    } = site;
    let until = after_rule.as_deref().map_or_else(
        || "before the call or recovery completes".to_owned(),
        |rule| format!("before rule `{rule}`"),
    );
    format!("`{machine}` needs `{barrier_tape}.{barrier_rule}` after rule `{before_rule}` and {until}")
}

fn crash_barriers(diagnosis: &CrashDiagnosis) -> Vec<String> {
    match diagnosis {
        CrashDiagnosis::MissingBarrier { sites, .. } => sites.iter().map(barrier_site_text).collect(),
        CrashDiagnosis::AtomicityOrRecovery { .. } | CrashDiagnosis::RecoveryFailed { .. } => Vec::new(),
    }
}

fn crash_diagnosis_detail(diagnosis: &CrashDiagnosis) -> String {
    match diagnosis {
        CrashDiagnosis::MissingBarrier { verified_images, .. } => format!(
            "{}; the repaired schedule passes {verified_images} image(s)",
            crash_barriers(diagnosis).join("; ")
        ),
        CrashDiagnosis::AtomicityOrRecovery { detail }
        | CrashDiagnosis::RecoveryFailed { detail } => detail.clone(),
    }
}

fn crash_repair_action(report: &CrashRefinementReport, diagnosis: &CrashDiagnosis) -> String {
    let machine = &report.impl_machine;
    match diagnosis {
        CrashDiagnosis::MissingBarrier { sites, .. } => {
            let calls: Vec<String> = sites
                .iter()
                .map(|s| {
                    format!(
                        "`{}.{}` after rule `{}` of `{}`",
                        s.barrier_tape, s.barrier_rule, s.before_rule, s.machine
                    )
                })
                .collect();
            format!("Call {}", calls.join(", and "))
        }
        CrashDiagnosis::AtomicityOrRecovery { .. } => {
            format!("Make the interrupted update of `{machine}` atomic, or make its recovery idempotent")
        }
        CrashDiagnosis::RecoveryFailed { .. } => {
            format!("Make recovery of `{machine}` reach a state that enables an observed rule")
        }
    }
}

fn crash_failure_row(failure: &CrashRefinementFailure) -> CrashDstFailureRow {
    CrashDstFailureRow {
        depth: failure.depth,
        crash_rule: failure.crash_rule_name.clone(),
        crash_step_index: failure.crash_step_index,
        faults: failure
            .faults
            .iter()
            .map(|(tape, fault)| format!("{tape} = {}", canonicalize_val(fault)))
            .collect(),
        observed_mismatch: failure.observed_mismatch.clone(),
        diagnosis: crash_diagnosis_kind(&failure.diagnosis).to_owned(),
        detail: crash_diagnosis_detail(&failure.diagnosis),
        barriers: crash_barriers(&failure.diagnosis),
    }
}

fn crash_refinement_row(report: &CrashRefinementReport) -> CrashDstRefinementRow {
    CrashDstRefinementRow {
        refinement: report.refinement.clone(),
        impl_machine: report.impl_machine.clone(),
        spec_machine: report.spec_machine.clone(),
        status: crash_status_label(report.status).to_owned(),
        coverage: crash_coverage_label(report.coverage).to_owned(),
        traces_checked: report.traces_checked,
        images_checked: report.images_checked,
        passed_images: match report.status {
            CrashStatus::Inconclusive => 0,
            CrashStatus::Passed | CrashStatus::Failed => report
                .images_checked
                .saturating_sub(report.failures.len())
                .saturating_sub(report.images_undecided),
        },
        undecided_images: report.images_undecided,
        depth1_images: report.depth1_images,
        depth2_images: report.depth2_images,
        failures: report.failures.iter().map(crash_failure_row).collect(),
        notes: report.skipped_reasons.clone(),
    }
}

/// Checks every `refinement` with a `crash` clause and attaches the `crash-dst` scorecard row,
/// summary, and gaps.
///
/// Attaches nothing when no refinement has a `crash` clause.
pub(super) fn attach_crash_dst(core: &CoreProgram, target_display: &str, report: &mut AuditReport) {
    if !core.refinements.iter().any(|r| r.crash.is_some()) {
        return;
    }
    let checks = check_all_crash_refinements(core, &CrashRefinementConfig::default());
    attach_crash_reports(&checks, target_display, report);
}

fn attach_crash_reports(
    checks: &[CrashRefinementReport],
    target_display: &str,
    report: &mut AuditReport,
) {
    let any = |status| checks.iter().any(|c| c.status == status);
    let status = if any(CrashStatus::Failed) {
        CrashStatus::Failed
    } else if checks.is_empty() || any(CrashStatus::Inconclusive) {
        CrashStatus::Inconclusive
    } else {
        CrashStatus::Passed
    };
    let coverage = if checks.iter().any(|c| c.coverage == CrashCoverageMode::Sampled) {
        CrashCoverageMode::Sampled
    } else {
        CrashCoverageMode::Exhaustive
    };
    let refinements: Vec<_> = checks.iter().map(crash_refinement_row).collect();
    let summary = CrashDstAuditSummary {
        status: crash_status_label(status).to_owned(),
        coverage: crash_coverage_label(coverage).to_owned(),
        images_checked: refinements.iter().map(|r| r.images_checked).sum(),
        passed_images: refinements.iter().map(|r| r.passed_images).sum(),
        failed_images: refinements.iter().map(|r| r.failures.len()).sum(),
        undecided_images: refinements.iter().map(|r| r.undecided_images).sum(),
        refinements,
    };
    let without_verdict = checks
        .iter()
        .map(|c| match c.status {
            CrashStatus::Inconclusive => c.images_checked.max(c.images_undecided).max(1),
            CrashStatus::Passed | CrashStatus::Failed => c.images_undecided,
        })
        .sum();
    report.axes.push(AxisScore::build(
        "checks",
        "crash-dst",
        format!("Crash Refinement DST ({})", summary.coverage),
        true,
        summary.passed_images,
        summary.failed_images,
        0,
        without_verdict,
        "gaps",
    ));

    for check in checks {
        attach_crash_gaps(check, target_display, report);
    }
    report.crash_dst = Some(Box::new(summary));
}

fn attach_crash_gaps(
    check: &CrashRefinementReport,
    target_display: &str,
    report: &mut AuditReport,
) {
    let name = &check.refinement;
    if let Some(reason) = &check.soundness_fault {
        let msg = format!("Crash refinement `{name}` has a soundness fault: {reason}");
        report.soundness_ok = false;
        report.soundness_failures.push(msg.clone());
        report.gate_ok = false;
        report.gate_failures.push(msg.clone());
        report.gaps.push(GapItem {
            severity: GapSeverity::Soundness,
            axis: "crash-dst".to_owned(),
            id: format!("crash-dst::{name}::{}", super::SOUNDNESS_FAULT),
            file: Some(target_display.to_owned()),
            summary: msg,
            action: super::finalize::FAULT_ACTION.to_owned(),
        });
    }
    let mut reported: Vec<&CrashDiagnosis> = Vec::new();
    for failure in &check.failures {
        if reported.contains(&&failure.diagnosis) {
            continue;
        }
        reported.push(&failure.diagnosis);
        let images = check
            .failures
            .iter()
            .filter(|f| f.diagnosis == failure.diagnosis)
            .count();
        let kind = crash_diagnosis_kind(&failure.diagnosis);
        let msg = format!(
            "Crash refinement `{name}` failed on {images} of {} image(s) [{kind}, {}]: at depth {} after rule `{}`, {}; {}",
            check.images_checked,
            crash_coverage_label(check.coverage),
            failure.depth,
            failure.crash_rule_name,
            failure.observed_mismatch,
            crash_diagnosis_detail(&failure.diagnosis),
        );
        report.soundness_ok = false;
        report.soundness_failures.push(msg.clone());
        report.gate_ok = false;
        report.gate_failures.push(msg.clone());
        let ordinal = if reported.len() == 1 {
            String::new()
        } else {
            format!("#{}", reported.len())
        };
        report.gaps.push(GapItem {
            severity: GapSeverity::Soundness,
            axis: "crash-dst".to_owned(),
            id: format!("crash-dst::{name}::{kind}{ordinal}"),
            file: Some(target_display.to_owned()),
            summary: msg,
            action: crash_repair_action(check, &failure.diagnosis),
        });
    }
    if check.status == CrashStatus::Inconclusive {
        let why = if check.skipped_reasons.is_empty() {
            "no image was checked".to_owned()
        } else {
            check.skipped_reasons.join("; ")
        };
        let msg = format!(
            "Crash refinement `{name}` has no verdict after {} image(s): {why}",
            check.images_checked
        );
        report.gate_ok = false;
        report.gate_failures.push(msg.clone());
        report.gaps.push(GapItem {
            severity: GapSeverity::Coverage,
            axis: "crash-dst".to_owned(),
            id: format!("crash-dst::{name}::inconclusive"),
            file: Some(target_display.to_owned()),
            summary: msg,
            action: format!(
                "Add a `test` that initializes `{}`, or remove the cause that the summary names",
                check.impl_machine
            ),
        });
    }
}

fn campaign_gap_action(policy: &CampaignRequirements, row: &CampaignFreshnessRow) -> String {
    let invalid = policy
        .for_kind(row.kind)
        .is_some_and(|r| r.policy_error(row.kind).is_some());
    if invalid {
        format!(
            "Correct `adapter` of `{}` under `[hillclimb.campaigns]`",
            row.kind.as_str()
        )
    } else {
        format!("Run `{}` to record a fresh CAS receipt", row.command_hint)
    }
}

/// Computes which exploratory campaigns apply to `core` and attaches read-only CAS freshness rows
/// (plus a strict `campaigns` scorecard row when `[hillclimb.campaigns]` gates any campaign).
#[expect(
    clippy::too_many_arguments,
    reason = "computes IR applicability, queries CAS freshness, and attaches gated scorecard/gaps"
)]
pub(super) fn attach_campaign_freshness(
    core: &CoreProgram,
    driver: &str,
    target: &Path,
    target_display: &str,
    flow_meta: &FlowAuditMetadata,
    cache: Option<&dyn ArtifactCache>,
    toolchain: &ToolchainId,
    report: &mut AuditReport,
) {
    let mut applicable: Vec<(CampaignKind, String)> = Vec::new();
    if !core.machines.is_empty() {
        applicable.push((
            CampaignKind::Fuzz,
            format!("{} machine(s) declared", core.machines.len()),
        ));
    } else if driver == "source" {
        applicable.push((CampaignKind::Fuzz, "driver = \"source\" specification".to_owned()));
    }
    let measurable_fns = core
        .fns
        .iter()
        .filter(|f| {
            f.origin == FnOrigin::Source
                && !f.params.is_empty()
                && is_root_package_decl(&core.decl_modules, DeclNamespace::Value, &f.name)
        })
        .count();
    if measurable_fns > 0 {
        applicable.push((
            CampaignKind::Cliffs,
            format!("{measurable_fns} parameterized World-1 function(s)"),
        ));
    }
    let crash_refinements = core.refinements.iter().filter(|r| r.crash.is_some()).count();
    if crash_refinements > 0 {
        applicable.push((
            CampaignKind::CrashDst,
            format!("{crash_refinements} refinement(s) with a `crash` clause"),
        ));
    }
    if !core.refinements.is_empty() {
        applicable.push((
            CampaignKind::Refine,
            format!("{} refinement(s) declared", core.refinements.len()),
        ));
    }

    let project_id = canonical_project_id(target);
    let rows = inspect_campaign_freshness(
        cache,
        toolchain,
        &project_id,
        &core.semantic_digest,
        target_display,
        &applicable,
        &flow_meta.audit.campaigns,
    );

    if flow_meta.audit.campaigns.any_gated() {
        let gated_rows: Vec<_> = rows.iter().filter(|r| r.gated).collect();
        let passed = gated_rows.iter().filter(|r| r.holds).count();
        let failed = gated_rows
            .iter()
            .filter(|r| {
                !r.holds
                    && matches!(
                        r.receipt.as_ref().map(|rc| &rc.status),
                        Some(CampaignStatus::Findings { .. })
                    )
                    && r.freshness == CampaignFreshness::Fresh
            })
            .count();
        let uncovered = gated_rows.len().saturating_sub(passed + failed);
        report.axes.push(AxisScore::build(
            "checks",
            "campaigns",
            "Exploratory Campaigns (CAS Gate)",
            true,
            passed,
            failed,
            0,
            uncovered,
            "gaps",
        ));
        for row in gated_rows.into_iter().filter(|r| !r.holds) {
            let reason = row.violations.join("; ");
            let msg = format!(
                "Required campaign `{}` failed CAS freshness gate: {reason}",
                row.kind.as_str()
            );
            report.gate_ok = false;
            report.gate_failures.push(msg.clone());
            report.gaps.push(GapItem {
                severity: if matches!(
                    row.receipt.as_ref().map(|rc| &rc.status),
                    Some(CampaignStatus::Findings { .. })
                ) && row.freshness == CampaignFreshness::Fresh
                {
                    GapSeverity::Soundness
                } else {
                    GapSeverity::Coverage
                },
                axis: "campaigns".to_owned(),
                id: format!("campaign::{}", row.kind.as_str()),
                file: Some(target_display.to_owned()),
                summary: msg,
                action: campaign_gap_action(&flow_meta.audit.campaigns, row),
            });
        }
    }

    report.campaigns = rows;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::audit::{AuditOptions, LegsSource, ObjectOptions, run_audit_with_objects};
    use crate::lang::cache::{MemoryCache, detect_external_tools};
    use crate::lang::campaign::{CAMPAIGN_RECEIPT_SCHEMA, CampaignReceipt, record_campaign_receipt};
    use crate::lang::compare::CompareLeg;

    const CRASH_BASE: &str = r"
abi Port { rule set(n: U8); rule get() -> U8; }
machine Spec : Port {
    tapes { v: U8, }
    rule set(n: U8) { v: _ => n, }
    rule get() -> U8 { v: a, } where { a }
}
machine Cell {
    tapes { durable: U8, cached: U8, }
    rule write(n: U8) { cached: _ => n, }
    rule read() -> U8 { cached: c, } where { c }
    rule flush() { durable: _ => c, cached: c, }
    rule faults() -> List<Bool> { durable: d, cached: c, } where { if d == c { [true] } else { [false, true] } }
    rule cut(keep: Bool) {
        durable: d => if keep { c } else { d },
        cached: c => if keep { c } else { d },
    }
}
";

    const SYNCED: &str = r"
machine Synced : Port {
    tapes { cell: Cell, }
    states { Ready, Written, }
    rule set(n: U8): Ready -> Written { cell: c => c.write(n), }
    rule sync: Written -> Ready { cell: c => c.flush(), }
    rule get() -> U8: Ready -> Ready { cell: c => c1, } where { let (c1, n) = c.read(); n }
}
refinement SyncedRefinesSpec : Synced => Spec {
    observes = { set, get };
    crash = { persist = cell.cut; faults = cell.faults; barrier = cell.flush; };
}
test synced { Synced::init({ cell: Cell::init({ durable: 3, cached: 3 }) }).set(5).resume() }
";

    const TORN: &str = r"
machine Torn : Port {
    tapes { a: Cell, b: Cell, n: U8, }
    states { Ready, FirstWritten, Half, SecondWritten, }
    rule set(v: U8): Ready -> FirstWritten { a: c => c.write(v), n: _ => v, }
    rule sync_first: FirstWritten -> Half { a: c => c.flush(), }
    rule second: Half -> SecondWritten { b: c => c.write(n), n: n, }
    rule sync_second: SecondWritten -> Ready { b: c => c.flush(), }
    rule get() -> U8: Ready -> Ready { a: c => c1, b: d => d1, } where {
        let (c1, x) = c.read();
        let (d1, y) = d.read();
        if x == y { x } else { 255 }
    }
}
refinement TornRefinesSpec : Torn => Spec {
    observes = { set, get };
    crash = { persist = { a.cut, b.cut }; faults = { a.faults, b.faults }; barrier = { a.flush, b.flush }; };
}
test torn {
    Torn::init({ a: Cell::init({ durable: 3, cached: 3 }), b: Cell::init({ durable: 3, cached: 3 }), n: 0 }).set(5).resume()
}
";

    const WAL: &str = r"
machine Wal : Port {
    tapes { log: Cell, data: Cell, n: U8, }
    states { Scan, Apply, Clear, Ready, Settled, Logged, Synced, Stored, }
    rule scan: Scan -> if v == 0 { Ready } else { Apply } { log: l => l1, n: _ => v, } where {
        let (l1, v) = l.read();
    }
    rule apply: Apply -> Clear { data: d => d.write(n), n: n, }
    rule clear: Clear -> Ready { log: l => l.write(0), }
    rule set(v: U8): Ready -> Settled { data: d => d.flush(), n: _ => v, }
    rule write_log: Settled -> Logged { log: l => l.write(n), n: n, }
    rule sync_log: Logged -> Synced { log: l => l.flush(), }
    rule store: Synced -> if n == 0 { Stored } else { Ready } { data: d => d.write(n), n: n, }
    rule sync_data: Stored -> Ready { data: d => d.flush(), }
    rule get() -> U8: Ready -> Ready { data: d => d1, } where { let (d1, v) = d.read(); v }
}
refinement WalRefinesSpec : Wal => Spec {
    observes = { set, get };
    crash = { persist = { log.cut, data.cut }; faults = { log.faults, data.faults }; barrier = data.flush; };
}
test wal {
    Wal::init({ log: Cell::init({ durable: 0, cached: 0 }), data: Cell::init({ durable: 3, cached: 3 }), n: 0 }).resume().set(5).resume()
}
";

    /// `spec` with every flushing step replaced by a step that changes nothing.
    fn without_flush(spec: &str) -> String {
        spec.replace("c => c.flush()", "c => c")
    }

    /// [`SYNCED`] whose `set` completes without a flush.
    fn unsynced() -> String {
        let spec = SYNCED
            .replace("Ready -> Written {", "Ready -> Ready {")
            .replace("    rule sync: Written -> Ready { cell: c => c.flush(), }\n", "")
            .replace("states { Ready, Written, }", "states { Ready, }");
        assert!(!spec.contains("Written") && !spec.contains("c.flush()"), "{spec}");
        spec
    }

    fn audit_with(spec: &str, hillclimb: &str) -> AuditReport {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("spec.kayo"), spec).expect("write spec");
        let manifest = dir.path().join("hillclimb.toml");
        std::fs::write(
            &manifest,
            format!("[spec]\nentry = \"spec.kayo\"\n\n[[subject]]\nkind = \"core-eval\"\n\n{hillclimb}"),
        )
        .expect("write manifest");
        run_audit_with_objects(&manifest, &fast_opts(), &ObjectOptions::default()).expect("audit")
    }

    fn crash_axis(report: &AuditReport) -> &AxisScore {
        report.axes.iter().find(|a| a.key == "crash-dst").expect("crash-dst axis")
    }

    /// Audits `spec`, compares every count with the engine, and returns the report and its summary.
    fn crash_audit(spec: &str) -> (AuditReport, CrashDstAuditSummary) {
        let report = audit_with(spec, "");
        let summary = CrashDstAuditSummary::clone(report.crash_dst.as_ref().expect("crash_dst"));
        let core = crate::lang::elaborate_spec(spec).expect("elaborate");
        let engine = check_all_crash_refinements(&core, &CrashRefinementConfig::default());
        let images: usize = engine.iter().map(|r| r.images_checked).sum();
        let failed: usize = engine.iter().map(|r| r.failures.len()).sum();
        let undecided: usize = engine.iter().map(|r| r.images_undecided).sum();
        assert_eq!(undecided, 0, "{engine:#?}");
        assert_eq!(summary.undecided_images, undecided);
        assert!(images > 0, "{engine:#?}");
        assert_eq!(summary.images_checked, images);
        assert_eq!(summary.failed_images, failed);
        assert_eq!(summary.passed_images, images - failed);
        let axis = crash_axis(&report);
        assert_eq!((axis.passed, axis.failed, axis.uncovered), (images - failed, failed, 0));
        assert_eq!(axis.total, images);
        (report, summary)
    }

    fn fast_opts() -> AuditOptions {
        AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            legs_source: LegsSource::Fast,
            run_mutations: false,
            run_prove: false,
            run_fuzz: false,
            ..AuditOptions::default()
        }
    }

    #[test]
    fn crash_dst_is_not_applicable_without_a_crash_clause() {
        let plain = "abi Port { rule set(n: U8); rule get() -> U8; }
machine Spec : Port { tapes { v: U8, } rule set(n: U8) { v: _ => n, } rule get() -> U8 { v: a, } where { a } }
machine Impl : Port { tapes { v: U8, } rule set(n: U8) { v: _ => n, } rule get() -> U8 { v: a, } where { a } }
refinement R : Impl => Spec { observes = { set, get }; }
test t { Impl::init({ v: 3 }).set(5) }";
        let report = audit_with(plain, "");
        assert!(report.crash_dst.is_none());
        assert!(!report.axes.iter().any(|a| a.key == "crash-dst"));
        assert!(!report.campaigns.iter().any(|c| c.kind == CampaignKind::CrashDst));

        let gated = audit_with(plain, "[hillclimb.campaigns]\ncrash_dst = {}\n");
        assert!(gated.crash_dst.is_none());
        let row = gated
            .campaigns
            .iter()
            .find(|c| c.kind == CampaignKind::CrashDst)
            .expect("gated campaign");
        assert!(row.gated && !row.holds);
        assert_eq!(row.freshness, CampaignFreshness::NeverRun);
        assert!(!gated.gate_ok);
    }

    #[test]
    fn passing_crash_refinement_reports_every_image() {
        let (report, summary) = crash_audit(&format!("{CRASH_BASE}{SYNCED}"));
        assert_eq!(summary.status, "passed", "{summary:#?}");
        assert_eq!(summary.coverage, "Exhaustive");
        assert_eq!(summary.failed_images, 0);
        assert!(!report.gate_failures.iter().any(|f| f.starts_with("Crash refinement")));
        assert!(!report.gaps.iter().any(|g| g.axis == "crash-dst"));
        let campaign = report
            .campaigns
            .iter()
            .find(|c| c.kind == CampaignKind::CrashDst)
            .expect("applicable campaign");
        assert!(!campaign.gated && campaign.holds);
    }

    #[test]
    fn depth_1_failures_are_diagnosed_and_counted_per_image() {
        let unsynced = unsynced();
        let (report, summary) = crash_audit(&format!("{CRASH_BASE}{unsynced}"));
        assert_eq!(summary.status, "failed", "{summary:#?}");
        let failure = &summary.refinements[0].failures[0];
        assert_eq!((failure.depth, failure.crash_rule.as_str()), (1, "set"));
        assert_eq!(failure.diagnosis, "MissingBarrier");
        assert!(failure.detail.contains("`cell.flush` after rule `set`"), "{}", failure.detail);
        assert_eq!(failure.faults.len(), 1);
        assert!(!report.soundness_ok && !report.gate_ok);
        let gap = report.gaps.iter().find(|g| g.axis == "crash-dst").expect("gap");
        assert_eq!(gap.id, "crash-dst::SyncedRefinesSpec::MissingBarrier");
        assert_eq!(gap.severity, GapSeverity::Soundness);
        let html = crate::lang::audit::html::render_audit_html(&report, false);
        assert!(html.contains("MissingBarrier"));

        let (_, summary) = crash_audit(&format!("{CRASH_BASE}{TORN}"));
        assert_eq!(summary.status, "failed", "{summary:#?}");
        let row = &summary.refinements[0];
        assert!(row.failures.iter().all(|f| f.depth == 1 && f.diagnosis == "AtomicityOrRecovery"));
        assert!(row.failures[0].observed_mismatch.contains("255"));
    }

    #[test]
    fn depth_2_failure_names_the_barrier_that_recovery_misses() {
        let (report, summary) = crash_audit(&format!("{CRASH_BASE}{WAL}"));
        assert_eq!(summary.status, "failed", "{summary:#?}");
        let row = &summary.refinements[0];
        assert!(row.depth1_images > 0 && row.depth2_images > 0);
        for failure in &row.failures {
            assert_eq!(failure.depth, 2);
            assert_eq!(failure.diagnosis, "MissingBarrier", "{}", failure.detail);
            assert!(
                failure.detail.contains("`data.flush` after rule `apply` and before rule `clear`"),
                "{}",
                failure.detail
            );
        }
        assert!(report.soundness_failures.iter().any(|f| f.contains("at depth 2")));

        let fixed = WAL
            .replace("states { Scan, Apply,", "states { Scan, Apply, Applied,")
            .replace(
                "rule apply: Apply -> Clear { data: d => d.write(n), n: n, }",
                "rule apply: Apply -> Applied { data: d => d.write(n), n: n, }
    rule sync_apply: Applied -> Clear { data: d => d.flush(), }",
            );
        let (report, summary) = crash_audit(&format!("{CRASH_BASE}{fixed}"));
        assert_eq!(summary.status, "passed", "{summary:#?}");
        assert!(!report.gate_failures.iter().any(|f| f.starts_with("Crash refinement")));
    }

    #[test]
    fn image_counts_add_up_over_refinements() {
        let unsynced = unsynced()
            .replace("Synced", "Lazy")
            .replace("test synced", "test lazy");
        let torn = without_flush(TORN);
        let (report, summary) = crash_audit(&format!("{CRASH_BASE}{SYNCED}{unsynced}{torn}"));
        let statuses: Vec<&str> = summary.refinements.iter().map(|r| r.status.as_str()).collect();
        assert_eq!(statuses, ["passed", "failed", "failed"]);
        let counts = |i: usize| {
            let row = &summary.refinements[i];
            (row.images_checked, row.passed_images, row.failures.len())
        };
        assert_eq!(counts(1), (3, 2, 1));
        let (images, passed, failed) = counts(2);
        assert!(failed > 1, "{summary:#?}");
        assert_eq!(passed, images - failed);
        let gaps: Vec<_> = report
            .gaps
            .iter()
            .filter(|g| g.id.starts_with("crash-dst::TornRefinesSpec"))
            .collect();
        assert_eq!(gaps.len(), 1, "{gaps:#?}");
        assert!(gaps[0].summary.contains(&format!("failed on {failed} of {images} image(s)")));
    }

    #[test]
    fn crash_refinement_without_faults_to_apply_is_inconclusive() {
        let base = CRASH_BASE.replace("where { if d == c", "where { requires d != d; if d == c");
        let report = audit_with(&format!("{base}{SYNCED}"), "");
        let summary = report.crash_dst.as_ref().expect("crash_dst");
        assert_eq!(summary.status, "inconclusive", "{summary:#?}");
        assert_eq!((summary.images_checked, summary.passed_images), (0, 0));
        assert!(summary.undecided_images > 0);
        assert_eq!(crash_axis(&report).uncovered, summary.undecided_images);
        assert!(!report.gate_ok);
        let gap = report.gaps.iter().find(|g| g.axis == "crash-dst").expect("gap");
        assert_eq!(gap.severity, GapSeverity::Coverage);
        assert!(gap.summary.contains("cell.faults"), "{}", gap.summary);
    }

    #[test]
    fn undecided_images_are_not_counted_as_passed() {
        let spec = format!("{CRASH_BASE}{}", unsynced());
        let core = crate::lang::elaborate_spec(&spec).expect("elaborate");
        let mut checks = check_all_crash_refinements(&core, &CrashRefinementConfig::default());
        let [check] = &mut checks[..] else {
            panic!("{checks:#?}");
        };
        assert_eq!(check.status, CrashStatus::Failed);
        assert_eq!(check.failures.len(), 1);
        check.images_checked = 10;
        check.images_undecided = 4;
        let attach = |checks: &[CrashRefinementReport]| {
            let mut report = audit_with("fn id(x: U8) -> U8 { x }\ntest t { id(1) }", "");
            attach_crash_reports(checks, "hillclimb.toml", &mut report);
            let summary = report.crash_dst.clone().expect("crash_dst");
            let axis = crash_axis(&report);
            assert_eq!(axis.passed, summary.passed_images);
            assert_eq!(axis.failed, summary.failed_images);
            assert_eq!(axis.total, axis.passed + axis.failed + axis.uncovered);
            let counts = (axis.passed, axis.failed, axis.uncovered);
            (counts, summary, report)
        };

        let (counts, summary, report) = attach(&checks);
        assert_eq!(counts, (5, 1, 4));
        assert_eq!((summary.passed_images, summary.undecided_images), (5, 4));
        assert_eq!(summary.refinements[0].undecided_images, 4);
        let html = crate::lang::audit::html::render_audit_html(&report, false);
        assert!(html.contains("(5 / 10 crash image(s) passed · 4 undecided · "));

        checks[0].images_undecided = 40;
        assert_eq!(attach(&checks).0, (0, 1, 40));

        checks[0].failures.clear();
        checks[0].status = CrashStatus::Inconclusive;
        assert_eq!(attach(&checks).0, (0, 0, 40));
        checks[0].images_undecided = 4;
        assert_eq!(attach(&checks).0, (0, 0, 10));
    }

    #[test]
    fn missing_barrier_lists_every_site() {
        let spec = format!("{CRASH_BASE}{}", unsynced());
        let core = crate::lang::elaborate_spec(&spec).expect("elaborate");
        let mut checks = check_all_crash_refinements(&core, &CrashRefinementConfig::default());
        let site = |before: &str, after: Option<&str>| BarrierSite {
            machine: "Synced".to_owned(),
            before_rule: before.to_owned(),
            after_rule: after.map(str::to_owned),
            barrier_tape: "cell".to_owned(),
            barrier_rule: "flush".to_owned(),
        };
        checks[0].failures[0].diagnosis = CrashDiagnosis::MissingBarrier {
            sites: vec![site("set", Some("sync")), site("sync", None)],
            verified_images: 6,
        };
        let mut report = audit_with("fn id(x: U8) -> U8 { x }\ntest t { id(1) }", "");
        attach_crash_reports(&checks, "hillclimb.toml", &mut report);
        let first = "`Synced` needs `cell.flush` after rule `set` and before rule `sync`";
        let second = "`Synced` needs `cell.flush` after rule `sync` and before the call or recovery completes";
        let failure = &report.crash_dst.as_ref().expect("crash_dst").refinements[0].failures[0];
        assert_eq!(failure.barriers, [first, second]);
        assert_eq!(
            failure.detail,
            format!("{first}; {second}; the repaired schedule passes 6 image(s)")
        );
        let gap = report.gaps.iter().find(|g| g.axis == "crash-dst").expect("gap");
        assert_eq!(
            gap.action,
            "Call `cell.flush` after rule `set` of `Synced`, and `cell.flush` after rule `sync` of `Synced`"
        );
        let html = crate::lang::audit::html::render_audit_html(&report, false);
        assert!(html.contains("2 barriers, all required:<ol><li>"));
        assert_eq!(html.matches("<li>`Synced` needs `cell.flush`").count(), 2);
    }

    #[test]
    fn secret_tapes_noninterference_runs_ct_two_run_and_catches_branch_leak() {
        let dir = tempfile::tempdir().expect("tempdir");
        let leaky = r"
machine Leaky {
    tapes { secret: U64, out: U64 }
    rule step() {
        secret: s,
        out: _ => if (s > 0) { 1 } else { 0 },
    }
}
test t { Leaky::init({ secret: 0, out: 0 }) }
";
        std::fs::write(dir.path().join("spec.kayo"), leaky).expect("write");
        std::fs::write(
            dir.path().join("hillclimb.toml"),
            r#"
[spec]
entry = "spec.kayo"

[[subject]]
kind = "core-eval"

[hillclimb]
noninterference = "strict"
secret_tapes = { Leaky = ["secret"] }
"#,
        )
        .expect("write manifest");

        let report = run_audit_with_objects(
            &dir.path().join("hillclimb.toml"),
            &fast_opts(),
            &ObjectOptions::default(),
        )
        .expect("audit");
        assert!(!report.gate_ok);
        let row = report
            .spec_properties
            .iter()
            .find(|r| r.policy == "noninterference" && r.subject.ends_with("Leaky"))
            .expect("noninterference row");
        assert!(!row.holds);
        assert!(
            row.failures.iter().any(|f| f.contains("CT(Q6)") || f.contains("secret")),
            "{:?}",
            row.failures
        );
    }

    #[test]
    fn gated_campaign_freshness_fails_until_fresh_cas_receipt_is_recorded() {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec = r"
fn double(x: Int) -> Int { x + x }
test t { double(2) }
";
        std::fs::write(dir.path().join("spec.kayo"), spec).expect("write spec");
        let manifest = dir.path().join("hillclimb.toml");
        std::fs::write(
            &manifest,
            r#"
[spec]
entry = "spec.kayo"

[[subject]]
kind = "core-eval"

[hillclimb.campaigns]
cliffs = { max_exponent_tenths = 15 }
"#,
        )
        .expect("write manifest");

        let cache = MemoryCache::new();
        let objects = ObjectOptions {
            cache: Some(&cache),
            ..ObjectOptions::default()
        };
        let before = run_audit_with_objects(&manifest, &fast_opts(), &objects).expect("audit before");
        assert!(!before.gate_ok);
        assert!(
            before
                .campaigns
                .iter()
                .any(|c| c.kind == CampaignKind::Cliffs && c.freshness == CampaignFreshness::NeverRun && !c.holds)
        );

        let core = crate::lang::elaborate_spec(spec).expect("elaborate");
        let receipt = CampaignReceipt {
            schema: CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
            kind: CampaignKind::Cliffs,
            spec_world1_digest: core.semantic_digest.clone(),
            subject_or_adapter: None,
            status: CampaignStatus::Clean,
            trials: None,
            steps: None,
            seed: Some(0),
            max_exponent_tenths: Some(10),
            crash_depth: None,
            summary: "1 function(s) measured, 0 cliff(s) [passed]".to_owned(),
            findings_preview: Vec::new(),
            recorded_at_unix: 1_700_000_000,
        };
        record_campaign_receipt(
            &cache,
            detect_external_tools(),
            &canonical_project_id(&manifest),
            &receipt,
        )
        .expect("record receipt");

        let after = run_audit_with_objects(&manifest, &fast_opts(), &objects).expect("audit after");
        let cliffs_row = after
            .campaigns
            .iter()
            .find(|c| c.kind == CampaignKind::Cliffs)
            .expect("cliffs row");
        assert_eq!(cliffs_row.freshness, CampaignFreshness::Fresh);
        assert!(cliffs_row.holds, "{:?}", cliffs_row.violations);
        assert!(after.axes.iter().any(|a| a.key == "campaigns" && a.passed == 1 && a.failed == 0));
    }

    #[test]
    fn gated_fuzz_requires_a_receipt_of_the_declared_adapter() {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec = r"
machine Counter {
    tapes { n: U64 }
    rule tick() { n: v => v + 1 }
}
test t { Counter::init({ n: 0 }) }
";
        std::fs::write(dir.path().join("spec.kayo"), spec).expect("write spec");
        let manifest = dir.path().join("hillclimb.toml");
        let declare = |adapter: &str| {
            let text = format!(
                r#"
[spec]
entry = "spec.kayo"

[[subject]]
kind = "core-eval"

[hillclimb.campaigns]
fuzz = {{ adapter = "{adapter}" }}
"#
            );
            std::fs::write(&manifest, text).expect("write manifest");
        };
        let cache = MemoryCache::new();
        let objects = ObjectOptions {
            cache: Some(&cache),
            ..ObjectOptions::default()
        };
        let audit = || run_audit_with_objects(&manifest, &fast_opts(), &objects).expect("audit");
        let digest = crate::lang::elaborate_spec(spec)
            .expect("elaborate")
            .semantic_digest
            .clone();
        let record = |adapter: &str| {
            let receipt = CampaignReceipt {
                schema: CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
                kind: CampaignKind::Fuzz,
                spec_world1_digest: digest.clone(),
                subject_or_adapter: Some(adapter.to_owned()),
                status: CampaignStatus::Clean,
                trials: Some(1),
                steps: Some(1),
                seed: Some(0),
                max_exponent_tenths: None,
                crash_depth: None,
                summary: "0 findings".to_owned(),
                findings_preview: Vec::new(),
                recorded_at_unix: 1_700_000_000,
            };
            record_campaign_receipt(
                &cache,
                detect_external_tools(),
                &canonical_project_id(&manifest),
                &receipt,
            )
            .expect("record receipt");
        };
        let action = |report: &AuditReport| {
            report
                .gaps
                .iter()
                .find(|g| g.id == "campaign::fuzz")
                .map(|g| g.action.clone())
        };

        declare("wasm");
        record("native");
        let other = audit();
        assert!(!other.gate_ok);
        let run = action(&other).expect("fuzz gap");
        assert!(run.starts_with("Run") && run.contains("--adapter"), "{run}");

        record("wasm");
        let own = audit();
        assert_eq!(action(&own), None);
        assert!(
            own.campaigns
                .iter()
                .any(|c| c.kind == CampaignKind::Fuzz && c.gated && c.holds)
        );

        declare("core-eval");
        let invalid = audit();
        assert!(!invalid.gate_ok);
        let correct = action(&invalid).expect("fuzz gap");
        assert!(
            correct.contains("[hillclimb.campaigns]") && !correct.starts_with("Run"),
            "{correct}"
        );
    }

    #[test]
    fn refinement_adequacy_attaches_when_spec_declares_refinement() {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec = r"
pub abi CounterAbi {
    fn value() -> U64;
    rule tick();
}
pub machine SpecCounter : CounterAbi [] {
    tapes { n: U64 }
    rule tick() { n: v => v + 1 }
    rule value() -> U64 { n: v } where { v }
}
pub machine ImplCounter : CounterAbi [] {
    tapes { n: U64 }
    rule tick() { n: v => v + 1 }
    rule value() -> U64 { n: v } where { v }
}
refinement ImplRefinesSpec : ImplCounter => SpecCounter {
    observes = { value };
}
test t { ImplCounter::init({ n: 0 }) }
";
        let path = dir.path().join("spec.kayo");
        std::fs::write(&path, spec).expect("write spec");
        let report = run_audit_with_objects(&path, &fast_opts(), &ObjectOptions::default())
            .expect("audit");
        assert_eq!(report.refinement_adequacy.len(), 1);
        assert_eq!(report.refinement_adequacy[0].refinement, "ImplRefinesSpec");
        assert!(report.axes.iter().any(|a| a.key == "refinement-adequacy"));
    }
}

