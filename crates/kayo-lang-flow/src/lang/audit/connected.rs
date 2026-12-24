#![forbid(unsafe_code)]
//! Direct connections between `kayo hillclimb` and Kayo's verification subsystems:
//! - In-process refinement adequacy (`Q0`–`Q6`) when a specification declares `refinement`s;
//! - Opt-in deterministic disk-log crash-prefix DST (`[hillclimb] crash_dst = "..."`);
//! - Read-only CAS campaign freshness & optional `[hillclimb.campaigns]` gating (`fuzz`, `cliffs`,
//!   `crash-dst`, `refine`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use kayo_lang_eval::lang::core_eval::crash_dst::{
    CrashStatus, DiskOp, RecoveryTarget, core_eval_check, disk_ops_from_trace, run_crash_images,
    validate_log,
};
use kayo_lang_eval::lang::core_eval::{
    EvalOutcome, eval_program_all_tests, eval_program_all_tests_with_rich_coverage,
};
use kayo_lang_verify::lang::campaign::{
    CampaignFreshness, CampaignKind, CampaignStatus, canonical_project_id,
    inspect_campaign_freshness,
};
use kayo_lang_verify::lang::funnel_v2::{
    CtClaim, GateId, GateResult, MutationScope, StageOutcome, collect_q0_observations,
    run_scoped_mutation_kills,
};
use kayo_lang_verify::lang::hillclimb::is_root_package_decl;
use serde::{Deserialize, Serialize};

use super::adequacy_v2::{AdequacyAuditInputs, non_vacuity_evidence, run_adequacy_v2};
use super::{AuditReport, AxisScore, FlowAuditMetadata, GapItem, GapSeverity};
use crate::lang::cache::{ArtifactCache, ToolchainId};
use crate::lang::core_ir::{CoreMachine, CoreProgram, DeclNamespace, FnDecl, FnOrigin, TypeExpr};
use crate::lang::val::{CodeInterner, Val};

const DISK_OP_TYPE: &str = "DiskOp";
const REFINEMENT_MUTANTS_PER_ORIGIN: usize = 8;
const NO_WAIVERS_DATE: &str = "1970-01-01";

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

/// First failing crash image recorded for one disk log during opt-in `[hillclimb] crash_dst`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrashDstFailureRow {
    /// Test or trace source that produced the disk log.
    pub source: String,
    /// Total `DiskOp` entries in the log.
    pub log_ops: usize,
    /// Number of operations present in the failing crash prefix.
    pub prefix_len: usize,
    /// Exact unsynced write blamed by missing-sync diagnosis, if identified.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub missing_sync: Option<String>,
    /// Failure diagnostic.
    pub detail: String,
}

/// Summary of opt-in deterministic disk-log crash-prefix DST (`[hillclimb] crash_dst`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrashDstAuditSummary {
    /// Configured recovery function or `Machine::AcceptState`.
    pub recovery: String,
    /// `"passed"`, `"failed"`, or `"inconclusive"`.
    pub status: String,
    /// Valid disk logs with at least one crashable write checked.
    pub logs_checked: usize,
    /// Total crash images executed against recovery.
    pub images_checked: usize,
    /// First failing crash image per failing log.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub failures: Vec<CrashDstFailureRow>,
    /// Malformed disk logs refused by `validate_log`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invalid_logs: Vec<String>,
    /// Advisory diagnostics (e.g. writer machines that emitted no disk writes in tests).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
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

fn build_ct_claim(
    core: &CoreProgram,
    impl_machine: &str,
    flow_meta: &FlowAuditMetadata,
) -> Option<CtClaim> {
    let secrets = flow_meta.audit.secret_tapes.get(impl_machine)?;
    if secrets.is_empty() {
        return None;
    }
    let disclosure = core
        .fns
        .iter()
        .find(|f| f.origin == FnOrigin::Source && f.is_transparent)?;
    Some(CtClaim {
        disclosure_fn: disclosure.name.clone(),
        machine: Some(impl_machine.to_owned()),
        secrets: secrets.iter().cloned().collect(),
    })
}

/// Runs in-process refinement adequacy (`Q0`, `Q1`, `Q4`, `Q5`, `Q6`) for every root `refinement`
/// declared in `core` and attaches the `refinement-adequacy` scorecard row and gaps.
#[expect(clippy::too_many_lines, reason = "evaluates refinement adequacy gates and populates scorecard and gaps")]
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

    let mut rows = Vec::with_capacity(root_refs.len());
    let mut passed = 0usize;
    let mut failed = 0usize;

    for r in root_refs {
        let (observations, q0_failure) = match collect_q0_observations(core, &r.name) {
            Ok(samples) => (Some(samples), None),
            Err(f) => (None, Some(f)),
        };
        let mutation = if run_mutations {
            MutationScope::for_refinement(core, &r.name)
                .map(|scope| run_scoped_mutation_kills(core, &scope, REFINEMENT_MUTANTS_PER_ORIGIN))
        } else {
            None
        };
        let impl_name = type_head_name(&r.impl_ty);
        let spec_name = type_head_name(&r.spec_ty);
        let ct = build_ct_claim(core, &impl_name, flow_meta);
        let audit = run_adequacy_v2(&AdequacyAuditInputs {
            core,
            refinement: r.name.clone(),
            observations,
            non_vacuity: Some(non_vacuity.clone()),
            hook_tapes: None,
            interner: CodeInterner::new(),
            ub: None,
            rich: Some(rich),
            fuzz_hits: BTreeSet::new(),
            z3_dead: BTreeMap::new(),
            waivers: Vec::new(),
            today: NO_WAIVERS_DATE.to_owned(),
            mutation,
            ct,
            submission: None,
        });

        let mut gates = Vec::new();
        let mut all_ok = true;
        for (gate, mut result) in audit.report.results {
            // Q2 (hook tapes), Q3 (fn-level UB), and Q7 (comparator harness) require external
            // `kayo refine` / `kayo sign-off` context when omitted in `hillclimb`; Q5 (mutation
            // adequacy) is skipped when mutations are explicitly disabled (`--no-mutations`).
            if matches!(gate, GateId::Q2 | GateId::Q3 | GateId::Q7)
                || (gate == GateId::Q5 && !run_mutations)
            {
                continue;
            }
            if gate == GateId::Q0
                && let Some(f) = &q0_failure
            {
                result = Err(f.clone());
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
                    action: format!("Run `kayo refine {target_display}` and resolve `{}` on `{}`", g.gate, r.name),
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

fn is_recovery_fn(f: &FnDecl) -> bool {
    if f.origin != FnOrigin::Source || !f.type_params.is_empty() || f.params.len() != 2 {
        return false;
    }
    let map_ty = TypeExpr::Map(Box::new(TypeExpr::Str), Box::new(TypeExpr::Bytes));
    let list_ty = TypeExpr::List(Box::new(TypeExpr::U64));
    f.params[0].ty == map_ty && f.params[1].ty == list_ty && f.ret_ty == TypeExpr::Bool
}

fn resolve_recovery_target(core: &CoreProgram, spec: &str) -> Result<RecoveryTarget, String> {
    if let Some((machine, state)) = spec.split_once("::") {
        return Ok(RecoveryTarget::Machine {
            name: machine.to_owned(),
            tapes: BTreeMap::new(),
            accept_state: state.to_owned(),
        });
    }
    if core.fns.iter().any(|f| f.name == spec && is_recovery_fn(f)) {
        return Ok(RecoveryTarget::Function {
            name: spec.to_owned(),
        });
    }
    Err(format!(
        "crash_dst target `{spec}` is neither `Machine::AcceptState` nor a `(Map<Str, Bytes>, List<U64>) -> Bool` function"
    ))
}

fn collect_writer_traces<'a>(
    val: &Val,
    writers: &BTreeSet<&'a str>,
    out: &mut Vec<(&'a str, Vec<Val>)>,
) {
    match val {
        Val::List(items) => {
            if let Some(Val::Step(step)) = items.iter().next()
                && let Some(name) = writers.get(step.machine.as_str())
            {
                out.push((name, items.iter().cloned().collect()));
                return;
            }
            for item in items {
                collect_writer_traces(item, writers, out);
            }
        }
        Val::Tuple(a, b) => {
            collect_writer_traces(a, writers, out);
            collect_writer_traces(b, writers, out);
        }
        Val::Some(v) | Val::Ok(v) | Val::Err(v) => {
            collect_writer_traces(v, writers, out);
        }
        Val::Ctor(cv) => {
            let args = &cv.args;
            for v in args {
                collect_writer_traces(v, writers, out);
            }
        }
        Val::Struct(sv) => {
            for v in sv.fields.values() {
                collect_writer_traces(v, writers, out);
            }
        }
        Val::CtorStruct(csv) => {
            for v in csv.fields.values() {
                collect_writer_traces(v, writers, out);
            }
        }
        _ => {}
    }
}

/// Runs opt-in deterministic disk-log crash-prefix DST when `[hillclimb] crash_dst = "..."` is
/// configured, attaching the `crash-dst` scorecard row, summary, and any soundness failures.
#[expect(clippy::too_many_lines, reason = "extracts test disk logs, executes crash images, and reconciles scorecard/gaps")]
pub(super) fn attach_crash_dst(
    core: &CoreProgram,
    target_display: &str,
    flow_meta: &FlowAuditMetadata,
    report: &mut AuditReport,
) {
    let Some(recovery_spec) = flow_meta.audit.crash_dst.as_deref() else {
        return;
    };
    let disk_op = TypeExpr::Named(DISK_OP_TYPE.to_owned(), Vec::new());
    let writers: Vec<&CoreMachine> = core
        .machines
        .iter()
        .filter(|m| m.emits.as_ref() == Some(&disk_op))
        .collect();
    let mut summary = CrashDstAuditSummary {
        recovery: recovery_spec.to_owned(),
        status: "inconclusive".to_owned(),
        logs_checked: 0,
        images_checked: 0,
        failures: Vec::new(),
        invalid_logs: Vec::new(),
        notes: Vec::new(),
    };
    if writers.is_empty() {
        let msg = format!("crash_dst configured (`{recovery_spec}`) but no machine emits `{DISK_OP_TYPE}`");
        summary.notes.push(msg.clone());
        report.axes.push(AxisScore::build(
            "checks",
            "crash-dst",
            format!("Crash Recovery DST ({recovery_spec})"),
            true,
            0,
            0,
            0,
            1,
            "gaps",
        ));
        report.gate_ok = false;
        report.gate_failures.push(msg.clone());
        report.gaps.push(GapItem {
            severity: GapSeverity::Soundness,
            axis: "crash-dst".to_owned(),
            id: "crash-dst::no-writer".to_owned(),
            file: Some(target_display.to_owned()),
            summary: msg,
            action: "Declare a machine with `emits DiskOp` or remove `[hillclimb] crash_dst`".to_owned(),
        });
        report.crash_dst = Some(Box::new(summary));
        return;
    }

    let target = match resolve_recovery_target(core, recovery_spec) {
        Ok(t) => t,
        Err(err) => {
            "failed".clone_into(&mut summary.status);
            summary.notes.push(err.clone());
            report.axes.push(AxisScore::build(
                "checks",
                "crash-dst",
                format!("Crash Recovery DST ({recovery_spec})"),
                true,
                0,
                1,
                0,
                0,
                "gaps",
            ));
            report.soundness_ok = false;
            report.soundness_failures.push(err.clone());
            report.gate_ok = false;
            report.gate_failures.push(err.clone());
            report.gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: "crash-dst".to_owned(),
                id: "crash-dst::invalid-recovery".to_owned(),
                file: Some(target_display.to_owned()),
                summary: err,
                action: "Fix `[hillclimb] crash_dst` to name a valid recovery function or `Machine::State`".to_owned(),
            });
            report.crash_dst = Some(Box::new(summary));
            return;
        }
    };

    let writer_names: BTreeSet<&str> = writers.iter().map(|m| m.name.as_str()).collect();
    let mut logs: Vec<(&str, String, Vec<DiskOp>)> = Vec::new();
    for (test_name, outcome) in eval_program_all_tests(core) {
        if let EvalOutcome::Finished(val) = outcome {
            let mut found = Vec::new();
            collect_writer_traces(&val, &writer_names, &mut found);
            for (idx, (writer, trace)) in found.into_iter().enumerate() {
                let source = if idx == 0 {
                    format!("test {test_name}")
                } else {
                    format!("test {test_name}#{idx}")
                };
                match disk_ops_from_trace(&trace) {
                    Ok(ops) => logs.push((writer, source, ops)),
                    Err(e) => summary.invalid_logs.push(format!("{source}: {e}")),
                }
            }
        }
    }

    let mut seen: Vec<Vec<DiskOp>> = Vec::new();
    let mut covered: BTreeSet<&str> = BTreeSet::new();
    for (writer, source, log) in logs {
        if let Err(e) = validate_log(&log) {
            covered.insert(writer);
            summary.invalid_logs.push(format!("{source}: {e}"));
            continue;
        }
        if seen.contains(&log) {
            covered.insert(writer);
            continue;
        }
        match core_eval_check(core, &target).and_then(|check| run_crash_images(&log, check)) {
            Ok(cr) => {
                let st = cr.status();
                if !cr.no_crashable_writes {
                    summary.logs_checked += 1;
                }
                summary.images_checked += cr.images;
                if let Some(first) = cr.failures.first() {
                    summary.failures.push(CrashDstFailureRow {
                        source: source.clone(),
                        log_ops: log.len(),
                        prefix_len: first.image.crash_point,
                        missing_sync: first.missing_syncs.first().map(|ms| {
                            format!("write #{} (`{}`)", ms.write_id, ms.key)
                        }),
                        detail: first.reason.clone(),
                    });
                }
                if st != CrashStatus::Inconclusive {
                    covered.insert(writer);
                }
                seen.push(log);
            }
            Err(e) => {
                summary.invalid_logs.push(format!("{source}: {e}"));
            }
        }
    }

    for w in &writers {
        if !covered.contains(w.name.as_str()) {
            summary.notes.push(format!(
                "writer machine `{}` produced no test trace with crashable DiskOp writes",
                w.name
            ));
        }
    }

    let fail_cnt = summary.failures.len() + summary.invalid_logs.len();
    let uncovered = usize::from(summary.logs_checked == 0 && fail_cnt == 0);
    summary.status = if fail_cnt > 0 {
        "failed".to_owned()
    } else if uncovered > 0 || !summary.notes.is_empty() {
        "inconclusive".to_owned()
    } else {
        "passed".to_owned()
    };

    let passed = summary.images_checked.saturating_sub(summary.failures.len());
    report.axes.push(AxisScore::build(
        "checks",
        "crash-dst",
        format!("Crash Recovery DST ({recovery_spec})"),
        true,
        passed,
        fail_cnt,
        0,
        uncovered,
        "gaps",
    ));

    for f in &summary.failures {
        let blame = f
            .missing_sync
            .as_deref()
            .map_or_else(String::new, |m| format!(" (missing sync on {m})"));
        let msg = format!(
            "Crash recovery failed on `{}` at prefix {}/{}{blame}: {}",
            f.source, f.prefix_len, f.log_ops, f.detail
        );
        report.soundness_ok = false;
        report.soundness_failures.push(msg.clone());
        report.gate_ok = false;
        report.gate_failures.push(msg.clone());
        report.gaps.push(GapItem {
            severity: GapSeverity::Soundness,
            axis: "crash-dst".to_owned(),
            id: format!("crash-dst::{}", f.source),
            file: Some(target_display.to_owned()),
            summary: msg,
            action: format!("Add the missing `DiskOp::Sync` or harden `{recovery_spec}`, then re-run `kayo fuzz {target_display} --crash-dst`"),
        });
    }
    for inv in &summary.invalid_logs {
        let msg = format!("Malformed disk log in crash_dst: {inv}");
        report.soundness_ok = false;
        report.soundness_failures.push(msg.clone());
        report.gate_ok = false;
        report.gate_failures.push(msg.clone());
        report.gaps.push(GapItem {
            severity: GapSeverity::Soundness,
            axis: "crash-dst".to_owned(),
            id: "crash-dst::invalid-log".to_owned(),
            file: Some(target_display.to_owned()),
            summary: msg,
            action: "Fix the writer machine's DiskOp log invariants".to_owned(),
        });
    }
    if uncovered > 0 {
        let msg = format!("crash_dst `{recovery_spec}` checked 0 disk logs with crashable writes");
        report.gate_ok = false;
        report.gate_failures.push(msg.clone());
        report.gaps.push(GapItem {
            severity: GapSeverity::Coverage,
            axis: "crash-dst".to_owned(),
            id: "crash-dst::no-writes".to_owned(),
            file: Some(target_display.to_owned()),
            summary: msg,
            action: "Add a `test` returning a trace of the `DiskOp` writer machine".to_owned(),
        });
    }
    report.crash_dst = Some(Box::new(summary));
}

/// Computes which exploratory campaigns apply to `core` and attaches read-only CAS freshness rows
/// (plus a strict `campaigns` scorecard row when `[hillclimb.campaigns]` gates any campaign).
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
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
    let disk_op = TypeExpr::Named(DISK_OP_TYPE.to_owned(), Vec::new());
    let has_disk_writer = core
        .machines
        .iter()
        .any(|m| m.emits.as_ref() == Some(&disk_op));
    if has_disk_writer || flow_meta.audit.crash_dst.is_some() {
        applicable.push((
            CampaignKind::CrashDst,
            "machine emits `DiskOp` events".to_owned(),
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
                action: format!("Run `{}` to record a fresh CAS receipt", row.command_hint),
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

    const WAL_SPEC_BASE: &str = r#"
enum DiskOp {
    Write { id: U64, key: Str, bytes: Bytes },
    Sync { up_to_write: U64 },
    Ack { write_id: U64 },
}

machine Writer emits DiskOp {
    states { Init, Logged, Synced, DataWritten, DataSynced, terminal Done }
    tapes { n: U64 }
    rule write_wal: Init -> Logged { n: v => v } where {
        emit DiskOp::Write { id: 0, key: "wal", bytes: Bytes::from_list([1]) };
    }
    __SYNC_RULE__
    rule write_data: Synced -> DataWritten { n: v => v + 1 } where {
        emit DiskOp::Write { id: 1, key: "a", bytes: Bytes::from_list([1]) };
    }
    rule sync_data: DataWritten -> DataSynced { n: v => v } where {
        emit DiskOp::Sync { up_to_write: 1 };
    }
    rule ack_wal: DataSynced -> Done { n: v => v } where {
        emit DiskOp::Ack { write_id: 0 };
    }
}

fn recover(files: Map<Str, Bytes>, acked: List<U64>) -> Bool {
    match ((Map::get(files, "wal"), Map::get(files, "a"))) {
        (Option::None, Option::Some(_)) => false,
        (Option::None, Option::None) => List::len(acked) == 0,
        _ => true,
    }
}

test wal_run { Writer::run({ n: 0 }) }
"#;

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
    fn opt_in_crash_dst_catches_missing_wal_sync_and_passes_when_synced() {
        let dir = tempfile::tempdir().expect("tempdir");
        let bad_src = WAL_SPEC_BASE.replace(
            "__SYNC_RULE__",
            "rule skip_sync: Logged -> Synced { n: v => v }",
        );
        std::fs::write(dir.path().join("spec.kayo"), bad_src).expect("write spec");
        std::fs::write(
            dir.path().join("hillclimb.toml"),
            r#"
[spec]
entry = "spec.kayo"

[[subject]]
kind = "core-eval"

[hillclimb]
crash_dst = "recover"
"#,
        )
        .expect("write manifest");

        let bad = run_audit_with_objects(
            &dir.path().join("hillclimb.toml"),
            &fast_opts(),
            &ObjectOptions::default(),
        )
        .expect("audit bad");
        let cd = bad.crash_dst.as_ref().expect("crash_dst");
        assert_eq!(cd.status, "failed");
        assert!(!cd.failures.is_empty());
        assert!(cd.failures[0].missing_sync.is_some());
        assert!(!bad.soundness_ok);

        let good_src = WAL_SPEC_BASE.replace(
            "__SYNC_RULE__",
            "rule sync_wal: Logged -> Synced { n: v => v } where { emit DiskOp::Sync { up_to_write: 0 }; }",
        );
        std::fs::write(dir.path().join("spec.kayo"), good_src).expect("write good spec");
        let good = run_audit_with_objects(
            &dir.path().join("hillclimb.toml"),
            &fast_opts(),
            &ObjectOptions::default(),
        )
        .expect("audit good");
        let cd = good.crash_dst.as_ref().expect("crash_dst");
        assert_eq!(cd.status, "passed", "{cd:?}");
        assert!(cd.failures.is_empty());
        assert!(good.soundness_ok);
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

