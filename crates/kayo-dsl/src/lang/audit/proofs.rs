#![forbid(unsafe_code)]
//! Z3 formal law / overlap / bounds verification and Lean / grammar class proof collection.

use std::path::PathBuf;

use super::grammar_analysis::{GrammarClassRequirement, analyze_grammar};
use super::{ProofAuditSummary, ProofBoundsRow, ProofLawRow, ProofLeanRow, ProofOverlapRow};
use crate::lang::backend::Backend as _;
use crate::lang::backend::lean::LeanBackend;
use crate::lang::check::check_and_elaborate;
use crate::lang::compare::{CanonicalOutcome, CompareReport, LegVerdict};
use crate::lang::parser::parse_program;
use crate::lang::prove::{
    LawProofStatus, OverlapZ3Status, ProveReport, prove_core_laws_with_z3, z3_available,
};

pub(super) fn run_corpus_proofs(
    cases: &[(String, PathBuf, String)],
    compare: &CompareReport,
    grammar_req: GrammarClassRequirement,
) -> ProofAuditSummary {
    let mut summary = ProofAuditSummary {
        z3_available: z3_available(),
        ..ProofAuditSummary::default()
    };
    for ((id, _, src), cmp) in cases.iter().zip(compare.cases.iter()) {
        if matches!(cmp.reference, CanonicalOutcome::Refused { .. }) {
            continue;
        }
        let Ok(prog) = parse_program(src) else {
            continue;
        };
        let Ok(core) = check_and_elaborate(&prog) else {
            continue;
        };
        let lean_live_ok = matches!(cmp.legs.get("lean"), Some(LegVerdict::Agree));
        collect_lean_and_grammar_proofs(id, &core, lean_live_ok, grammar_req, &mut summary);

        if summary.z3_available
            && (!core.laws.is_empty() || !core.machines.is_empty())
            && let Ok(rep) = prove_core_laws_with_z3(&core)
        {
            fold_prove_report(id, &rep, &mut summary);
        }
    }
    summary
}

pub(super) fn run_single_core_proof(
    label: &str,
    core: &crate::lang::core_ir::CoreProgram,
    lean_live_ok: bool,
    grammar_req: GrammarClassRequirement,
) -> ProofAuditSummary {
    let mut summary = ProofAuditSummary {
        z3_available: z3_available(),
        ..ProofAuditSummary::default()
    };
    collect_lean_and_grammar_proofs(label, core, lean_live_ok, grammar_req, &mut summary);
    if summary.z3_available
        && let Ok(rep) = prove_core_laws_with_z3(core)
    {
        fold_prove_report(label, &rep, &mut summary);
    }
    summary
}

pub(super) fn collect_lean_and_grammar_proofs(
    case_id: &str,
    core: &crate::lang::core_ir::CoreProgram,
    lean_live_ok: bool,
    grammar_req: GrammarClassRequirement,
    out: &mut ProofAuditSummary,
) {
    // 1. Formal grammar class & unambiguity analysis for every `grammar` block
    for g in &core.grammars {
        out.grammars.push(analyze_grammar(case_id, g, grammar_req));
    }

    // 2. Extract emitted Lean 4 `*_roundtrip` and `*_step_sound` zero-`sorry` theorems
    if core.mappings.is_empty() && core.machines.is_empty() {
        return;
    }
    if let Ok(lean_out) = LeanBackend.emit(core) {
        let combined: String = lean_out
            .files
            .iter()
            .map(|f| f.contents.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let zero_sorry = !combined.contains("sorry")
            && !combined.contains("\naxiom ")
            && !combined.contains("native_decide");
        let status = if !zero_sorry {
            "unverified"
        } else if lean_live_ok {
            "proved"
        } else {
            "emitted-zero-sorry"
        };
        for line in combined.lines() {
            let trimmed = line.trim_start();
            if let Some(rest) = trimmed.strip_prefix("theorem ")
                && let Some(name) = rest.split_whitespace().next()
            {
                let kind = if name.ends_with("_roundtrip") {
                    "codec-roundtrip"
                } else if name.ends_with("_step_sound") {
                    "step-soundness"
                } else {
                    continue;
                };
                out.lean_theorems.push(ProofLeanRow {
                    case_id: case_id.to_owned(),
                    theorem_name: name.to_owned(),
                    kind: kind.to_owned(),
                    status: status.to_owned(),
                    zero_sorry,
                });
            }
        }
    }
}

pub(super) fn fold_prove_report(case_id: &str, rep: &ProveReport, out: &mut ProofAuditSummary) {
    for law in &rep.laws {
        out.laws_total += 1;
        let status = match law.status {
            LawProofStatus::Proved => {
                out.laws_proved += 1;
                "proved"
            }
            LawProofStatus::Refuted => {
                out.laws_refuted += 1;
                "refuted"
            }
            LawProofStatus::Unknown => {
                out.laws_unknown += 1;
                "unknown"
            }
        };
        out.laws.push(ProofLawRow {
            case_id: case_id.to_owned(),
            law_name: law.name.clone(),
            status: status.to_owned(),
            detail: law.detail.clone().unwrap_or_default(),
        });
    }
    for ov in &rep.overlaps {
        let status = match ov.status {
            OverlapZ3Status::Disjoint => {
                out.overlaps_disjoint += 1;
                "disjoint"
            }
            OverlapZ3Status::Overlapping => {
                out.overlaps_found += 1;
                "overlapping"
            }
            OverlapZ3Status::Unknown => {
                out.overlaps_unknown += 1;
                "unknown"
            }
        };
        out.overlaps.push(ProofOverlapRow {
            case_id: case_id.to_owned(),
            machine: ov.machine.clone(),
            pair: format!("{} vs {}", ov.rule_a, ov.rule_b),
            status: status.to_owned(),
            detail: ov.detail.clone().unwrap_or_default(),
        });
    }
    out.bounds_safe += rep.bounds_safe;
    for bw in &rep.bounds_warnings {
        out.bounds_warnings.push(ProofBoundsRow {
            case_id: case_id.to_owned(),
            location: bw.location.clone(),
            op: bw.op.clone(),
            counterexample: bw.counterexample.clone(),
        });
    }
}
