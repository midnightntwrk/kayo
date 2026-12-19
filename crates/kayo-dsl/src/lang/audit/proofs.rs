#![forbid(unsafe_code)]
//! Z3 formal law / overlap / bounds verification and Lean / grammar class proof collection.

use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::Path;

use super::grammar_analysis::{GrammarClassRequirement, analyze_grammar};
use super::{ProofAuditSummary, ProofBoundsRow, ProofLawRow, ProofLeanRow, ProofOverlapRow};
use crate::lang::backend::Backend as _;
use crate::lang::backend::lean::LeanBackend;
use crate::lang::prove::{
    LawProofStatus, OverlapZ3Status, ProveReport, prove_core_laws_with_z3, z3_available,
};

pub(super) fn collect_core_proofs(
    id: &str,
    core: &crate::lang::core_ir::CoreProgram,
    lean_live_ok: bool,
    grammar_req: GrammarClassRequirement,
    grammar_overrides: &BTreeMap<String, GrammarClassRequirement>,
    summary: &mut ProofAuditSummary,
) {
    let grammar_start = summary.grammars.len();
    collect_lean_and_grammar_proofs(
        id,
        core,
        lean_live_ok,
        grammar_req,
        grammar_overrides,
        summary,
    );
    if summary.z3_available {
        let rep = match prove_core_laws_with_z3(core) {
            Ok(rep) => rep,
            Err(err) => {
                summary.laws_total += 1;
                summary.laws_unknown += 1;
                summary.laws.push(ProofLawRow {
                    case_id: id.to_owned(),
                    law_name: "<z3-prover>".to_owned(),
                    status: "tool-error".to_owned(),
                    discharge: None,
                    detail: format!("Z3 invocation failed: {err}"),
                });
                return;
            }
        };
        summary.checked_specs.insert(id.into());
        fold_prove_report(id, &rep, summary);
        if rep.unknown > 0
            && let Ok(checks) = crate::lang::backend::lean::obligations::run(core, &rep)
        {
            for (name, check) in checks {
                summary.lean_checks.insert(format!("{id}::{name}"), check);
            }
        }
    }

    // Tier B joint proof: verify every scanner-backed grammar's World-1 scanner machine has
    // Z3-proved disjoint rules (if any pair overlaps or is inconclusive, flag the grammar!).
    if summary.z3_available {
        for g_row in &mut summary.grammars[grammar_start..] {
            let Some(scanner_name) = g_row.scanner_machine.clone() else {
                continue;
            };
            let mut bad_pairs = Vec::new();
            for ov in &summary.overlaps {
                if ov.case_id == id && ov.machine == scanner_name && ov.status != "disjoint" {
                    bad_pairs.push(format!(
                        "Tier B scanner `{scanner_name}` rule pair `{}` is {} ({})",
                        ov.pair, ov.status, ov.detail
                    ));
                }
            }
            if bad_pairs.is_empty() {
                g_row.scanner_disjoint_proved = Some(true);
            } else {
                g_row.scanner_disjoint_proved = Some(false);
                g_row.conflicts.extend(bad_pairs);
                g_row.proved_unambiguous = false;
                if matches!(
                    g_row.required_class,
                    GrammarClassRequirement::Ll1
                        | GrammarClassRequirement::Lr1
                        | GrammarClassRequirement::Unambiguous
                ) {
                    g_row.meets_requirement = false;
                }
            }
        }
    }
}

pub(super) fn run_single_core_proof(
    label: &str,
    core: &crate::lang::core_ir::CoreProgram,
    lean_live_ok: bool,
    grammar_req: GrammarClassRequirement,
    grammar_overrides: &BTreeMap<String, GrammarClassRequirement>,
) -> ProofAuditSummary {
    let mut summary = ProofAuditSummary {
        z3_available: z3_available(),
        ..ProofAuditSummary::default()
    };
    collect_core_proofs(
        label,
        core,
        lean_live_ok,
        grammar_req,
        grammar_overrides,
        &mut summary,
    );
    summary
}

pub(super) fn collect_lean_and_grammar_proofs(
    case_id: &str,
    core: &crate::lang::core_ir::CoreProgram,
    lean_live_ok: bool,
    grammar_req: GrammarClassRequirement,
    grammar_overrides: &BTreeMap<String, GrammarClassRequirement>,
    out: &mut ProofAuditSummary,
) {
    // 1. Formal grammar class & unambiguity analysis for every `grammar` block
    for g in &core.grammars {
        let eff_req = grammar_overrides
            .get(&g.name)
            .copied()
            .unwrap_or(grammar_req);
        out.grammars.push(analyze_grammar(case_id, g, eff_req));
    }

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
        let status = if lean_live_ok { "compiled" } else { "emitted" };
        for line in combined.lines() {
            let trimmed = line.trim_start();
            if let Some(rest) = trimmed.strip_prefix("theorem ")
                && let Some(name) = rest.split_whitespace().next()
            {
                let Some((_, kind)) = [
                    ("_encode_decode_canonical", "codec-canonical"),
                    ("_roundtrip", "codec-roundtrip"),
                    ("_readonly_input", "readonly-input"),
                    ("_readonly_step", "readonly-step"),
                    ("_readonly_star", "readonly-star"),
                    ("_step_sound", "step-soundness"),
                    ("_step_complete", "step-completeness"),
                    ("_deterministic", "determinism"),
                ]
                .into_iter()
                .find(|(suffix, _)| name.ends_with(suffix)) else {
                    continue;
                };
                let domain = if kind == "codec-roundtrip" {
                    name.strip_suffix("_decode_encode_roundtrip")
                        .and_then(|mapping| {
                            let prefix = format!("def {mapping}_well_formed ");
                            let predicate =
                                combined.split_once(&prefix)?.1.split_once("theorem ")?.0;
                            Some(
                                predicate
                                    .lines()
                                    .filter(|line| line.trim_start().starts_with('|'))
                                    .map(|line| {
                                        let label = if line.ends_with("=> False") {
                                            "Excluded constructor"
                                        } else {
                                            "Domain"
                                        };
                                        format!("{label} {}", line.trim())
                                    })
                                    .collect(),
                            )
                        })
                        .unwrap_or_default()
                } else {
                    vec![]
                };
                out.lean_theorems.push(ProofLeanRow {
                    domain,
                    case_id: case_id.to_owned(),
                    theorem_name: name.to_owned(),
                    kind: kind.to_owned(),
                    status: status.to_owned(),
                    zero_sorry: false,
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
            LawProofStatus::ToolError => {
                out.laws_refuted += 1;
                "tool-error"
            }
        };
        out.laws.push(ProofLawRow {
            case_id: case_id.to_owned(),
            law_name: law.name.clone(),
            discharge: None,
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

#[derive(Default, Deserialize)]
#[serde(default)]
struct ProofBenchmark {
    frozen_theorems: Option<usize>,
    axioms: Vec<String>,
    current: Option<ProofMeasurement>,
    iteration: Vec<ProofMeasurement>,
}

#[derive(Default, Deserialize)]
struct ProofMeasurement {
    theorems: Option<usize>,
    warm_ms: Option<u64>,
    audit_passed: Option<bool>,
    freeze_check_passed: Option<bool>,
}

pub(super) fn package_dir(target: &Path, configured: Option<&Path>) -> Option<std::path::PathBuf> {
    let base = if target.is_dir() {
        target
    } else {
        target.parent()?
    };
    let dir = if let Some(path) = configured {
        base.join(path)
    } else {
        ["lean-proofs", "lean", "proofs"]
            .into_iter()
            .map(|name| base.join(name))
            .find(|dir| {
                ["BENCHMARK.toml", "lakefile.lean", "lakefile.toml"]
                    .iter()
                    .any(|f| dir.join(f).is_file())
            })?
    };
    Some(dir)
}

pub(super) fn proof_package(
    target: &Path,
    configured: Option<&Path>,
) -> Option<super::LeanProofPackageAudit> {
    let dir = package_dir(target, configured)?;
    let mut benchmark: ProofBenchmark = std::fs::read_to_string(dir.join("BENCHMARK.toml"))
        .ok()
        .and_then(|text| toml::from_str(&text).ok())
        .unwrap_or_default();
    let latest = benchmark
        .current
        .or_else(|| benchmark.iteration.pop())
        .unwrap_or_default();
    let frozen = std::fs::read_to_string(dir.join("freeze.txt"))
        .ok()
        .filter(|s| s.starts_with("kayo-freeze/v3\n") || s.starts_with("kayo-freeze/v2\n"))
        .map(|s| s.lines().skip(3).filter(|l| !l.is_empty()).count());
    Some(super::LeanProofPackageAudit {
        path: configured.unwrap_or(&dir).display().to_string(),
        theorems: latest.theorems,
        frozen_theorems: frozen.or(benchmark.frozen_theorems),
        freeze_check_passed: latest.freeze_check_passed,
        audit_passed: latest.audit_passed,
        axioms: benchmark.axioms,
        warm_ms: latest.warm_ms,
    })
}
