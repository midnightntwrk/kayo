#![forbid(unsafe_code)]
//! Z3 formal law / overlap / bounds verification and Lean / grammar class proof collection.

use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::Path;

use super::grammar_analysis::{
    GrammarClassRequirement, ScannerDisjointness, analyze_grammar, upgrade_scanner_row,
};
use super::law_search::search_laws;
use super::{SOUNDNESS_FAULT, ProofAuditSummary, ProofBoundsRow, ProofLawRow, ProofLeanRow, ProofOverlapRow};
use crate::lang::backend::Backend as _;
use crate::lang::backend::lean::{LeanBackend, obligations};
use crate::lang::cache::ArtifactCache;
use crate::lang::prove::{
    LawProofStatus, OverlapZ3Status, ProveReport, prove_core_laws_with_z3,
    prove_core_laws_with_z3_cached, z3_available,
};

pub(super) fn collect_core_proofs(
    id: &str,
    core: &crate::lang::core_ir::CoreProgram,
    lean_live_ok: bool,
    grammar_req: GrammarClassRequirement,
    grammar_overrides: &BTreeMap<String, GrammarClassRequirement>,
    cache: Option<&dyn ArtifactCache>,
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
    let z3_run = if summary.z3_available {
        let timer = crate::lang::Profile::start("proof.z3");
        let prove_res = if let Some(c) = cache {
            let tc = crate::lang::cache::detect_external_tools();
            prove_core_laws_with_z3_cached(core, c, &tc)
        } else {
            prove_core_laws_with_z3(core)
        };
        drop(timer);
        match prove_res {
            Ok(rep) => {
                let overlap_start = summary.overlaps.len();
                summary.checked_specs.insert(id.into());
                fold_prove_report(id, &rep, summary);
                let expected_unknown: Vec<&str> = match obligations::pending_laws(core, &rep) {
                    Ok(laws) => laws.into_iter().map(|law| law.name.as_str()).collect(),
                    Err(err) => {
                        summary.lean_checks.insert(
                            format!("{id}::<pending-laws>"),
                            crate::lang::backend::lean::obligations::Check::Error {
                                message: err.to_string(),
                            },
                        );
                        Vec::new()
                    }
                };
                if !expected_unknown.is_empty() {
                    let timer = crate::lang::Profile::start("proof.law-search");
                    let checks = search_laws(core, &expected_unknown);
                    drop(timer);
                    record_law_checks(id, &expected_unknown, checks, summary);
                }
                Z3Run::Ran { overlap_start }
            }
            Err(err) => {
                let detail = format!("Z3 invocation failed: {err}");
                summary.laws_total += 1;
                summary.laws_tool_error += 1;
                summary.laws.push(ProofLawRow {
                    case_id: id.to_owned(),
                    law_name: "<z3-prover>".to_owned(),
                    status: "tool-error".to_owned(),
                    discharge: None,
                    detail: detail.clone(),
                });
                Z3Run::ToolError(detail)
            }
        }
    } else {
        Z3Run::Unavailable
    };

    // Tier B joint proof: a scanner-backed grammar is upgraded only when Z3 ran and reported
    // every enumerated rule pair of its scanner machine as disjoint.
    resolve_scanner_rows(core, &z3_run, grammar_start, summary);
}

/// Outcome of the Z3 run for one specification.
enum Z3Run {
    Unavailable,
    ToolError(String),
    /// Z3 ran; its overlap rows start at this index of `ProofAuditSummary::overlaps`.
    Ran { overlap_start: usize },
}

fn resolve_scanner_rows(
    core: &crate::lang::core_ir::CoreProgram,
    z3_run: &Z3Run,
    grammar_start: usize,
    summary: &mut ProofAuditSummary,
) {
    let ProofAuditSummary {
        grammars, overlaps, ..
    } = summary;
    for g_row in grammars.iter_mut().skip(grammar_start) {
        let Some(scanner_name) = g_row.scanner_machine.clone() else {
            continue;
        };
        let evidence = match z3_run {
            Z3Run::Unavailable => ScannerDisjointness::Z3Unavailable,
            Z3Run::ToolError(detail) => ScannerDisjointness::Z3ToolError(detail.clone()),
            Z3Run::Ran { overlap_start } => {
                let (smt_plan, _) = crate::lang::smt_ir::Plan::lower(core);
                ScannerDisjointness::Checked {
                    expected_pairs: smt_plan
                        .pairs
                        .iter()
                        .filter(|pair| pair.machine == scanner_name)
                        .count(),
                    rows: overlaps
                        .iter()
                        .skip(*overlap_start)
                        .filter(|ov| ov.machine == scanner_name)
                        .map(|ov| (ov.pair.clone(), ov.status.clone(), ov.detail.clone()))
                        .collect(),
                }
            }
        };
        upgrade_scanner_row(g_row, &evidence);
    }
}

fn record_law_checks(
    id: &str,
    expected_unknown: &[&str],
    checks: Result<
        BTreeMap<String, crate::lang::backend::lean::obligations::Check>,
        crate::lang::LangError,
    >,
    summary: &mut ProofAuditSummary,
) {
    use crate::lang::backend::lean::obligations::Check;
    match checks {
        Ok(map) => {
            for (name, check) in &map {
                summary
                    .lean_checks
                    .insert(format!("{id}::{name}"), check.clone());
            }
            for &expected in expected_unknown {
                if !map.contains_key(expected) {
                    summary.lean_checks.insert(
                        format!("{id}::{expected}"),
                        Check::Error {
                            message: format!(
                                "law search omitted pending law `{expected}`"
                            ),
                        },
                    );
                }
            }
        }
        Err(err) => {
            let message = format!("law search failed: {err}");
            for &expected in expected_unknown {
                summary.lean_checks.insert(
                    format!("{id}::{expected}"),
                    Check::Error {
                        message: message.clone(),
                    },
                );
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
    cache: Option<&dyn ArtifactCache>,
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
        cache,
        &mut summary,
    );
    summary
}

pub(super) fn collect_grammar_proofs(
    case_id: &str,
    core: &crate::lang::core_ir::CoreProgram,
    grammar_req: GrammarClassRequirement,
    grammar_overrides: &BTreeMap<String, GrammarClassRequirement>,
    out: &mut ProofAuditSummary,
) {
    let timer = crate::lang::Profile::start("proof.grammar");
    let scope = super::root_scope::RootScope::new(core);
    for g in core.grammars.iter().filter(|g| scope.owns_grammar(&g.name)) {
        let eff_req = grammar_overrides
            .get(&g.name)
            .copied()
            .unwrap_or(grammar_req);
        out.grammars.push(analyze_grammar(case_id, g, eff_req));
    }
    drop(timer);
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
    collect_grammar_proofs(case_id, core, grammar_req, grammar_overrides, out);

    if core.mappings.is_empty() && core.machines.is_empty() && core.fns.is_empty() {
        return;
    }
    let timer = crate::lang::Profile::start("proof.emit");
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
                    ("_fuel_mono", "fuel-monotonicity"),
                ]
                .into_iter()
                .find(|(suffix, _)| name.ends_with(suffix)) else {
                    continue;
                };
                if kind == "fuel-monotonicity" && is_fuel_mono_alias(rest) {
                    continue;
                }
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
    drop(timer);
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
                out.laws_tool_error += 1;
                "tool-error"
            }
            LawProofStatus::SoundnessFault => {
                out.laws_tool_error += 1;
                SOUNDNESS_FAULT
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
    current: Option<ProofMeasurement>,
    iteration: Vec<ProofMeasurement>,
}

#[derive(Default, Deserialize)]
struct ProofMeasurement {
    theorems: Option<usize>,
    warm_ms: Option<u64>,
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
                ["lakefile.lean", "lakefile.toml"]
                    .iter()
                    .any(|f| dir.join(f).is_file())
            })?
    };
    Some(dir)
}

fn advisory_theorems(dir: &Path) -> Vec<String> {
    if let Ok(freeze) = std::fs::read_to_string(dir.join("freeze.txt"))
        && let Some(roots) = freeze.lines().find_map(|line| line.strip_prefix("roots "))
    {
        let names = roots
            .split('/')
            .filter(|root| !root.is_empty())
            .filter_map(|root| {
                let parts = serde_json::Deserializer::from_str(root)
                    .into_iter::<String>()
                    .collect::<Result<Vec<_>, _>>()
                    .ok()?;
                (!parts.is_empty()).then(|| parts.join("."))
            })
            .collect::<std::collections::BTreeSet<_>>();
        if !names.is_empty() {
            return names.into_iter().collect();
        }
    }
    crate::lang::backend::lean::audit::discover_package_theorems(dir)
        .unwrap_or_default()
        .into_iter()
        .collect()
}

pub(super) fn proof_package(
    target: &Path,
    configured: Option<&Path>,
) -> Option<super::LeanProofPackageAudit> {
    let dir = package_dir(target, configured)?;
    // BENCHMARK.toml is strictly informational timing metadata, never verification evidence.
    let mut benchmark: ProofBenchmark = std::fs::read_to_string(dir.join("BENCHMARK.toml"))
        .ok()
        .and_then(|text| toml::from_str(&text).ok())
        .unwrap_or_default();
    let latest = benchmark
        .current
        .or_else(|| benchmark.iteration.pop())
        .unwrap_or_default();
    Some(super::LeanProofPackageAudit {
        path: configured.unwrap_or(&dir).display().to_string(),
        theorems: latest.theorems,
        verified_theorems: None,
        audit_passed: None,
        theorem_names: advisory_theorems(&dir),
        audit_detail: None,
        sandboxed: None,
        axioms: Vec::new(),
        warm_ms: latest.warm_ms,
    })
}

fn is_fuel_mono_alias(theorem: &str) -> bool {
    theorem.rsplit_once(" := ").is_some_and(|(_, proof)| {
        proof.ends_with("_fuel_mono")
            && proof
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '\'' | '@'))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::backend::lean::obligations::Check;

    #[test]
    fn fuel_mono_member_alias_is_not_a_second_theorem() {
        assert!(is_fuel_mono_alias(
            "kayo_odd_fuel_mono : FuelMono (runFuel kayo_odd_step) := kayo_even_fuel_mono"
        ));
        assert!(!is_fuel_mono_alias(
            "kayo_even_fuel_mono : FuelMono (runFuel kayo_even_step) :="
        ));
        assert!(!is_fuel_mono_alias(
            "eval_fuel_mono : FuelMono run := by exact fuel_bind kayo_even_fuel_mono"
        ));
    }

    #[test]
    fn tool_error_law_not_counted_refuted() {
        let law = |name: &str, status| crate::lang::prove::LawProofEntry {
            name: name.to_owned(),
            status,
            detail: None,
        };
        let report = ProveReport {
            total: 2,
            proved: 1,
            refuted: 0,
            unknown: 0,
            tool_errors: 1,
            cache_hits: 0,
            laws: vec![
                law("ok", LawProofStatus::Proved),
                law("crashed", LawProofStatus::ToolError),
            ],
            overlaps: Vec::new(),
            bounds_safe: 0,
            bounds_warnings: Vec::new(),
            unsupported_bounds: Vec::new(),
            non_vacuous: std::collections::BTreeMap::new(),
        };
        let mut summary = ProofAuditSummary::default();
        fold_prove_report("spec", &report, &mut summary);
        assert_eq!(summary.laws_total, 2);
        assert_eq!(summary.laws_proved, 1);
        assert_eq!(summary.laws_refuted, 0);
        assert_eq!(summary.laws_tool_error, 1);
        assert_eq!(summary.laws[1].status, "tool-error");
    }

    #[test]
    fn record_law_checks_fails_closed_on_runner_error_or_omitted_law() {
        let mut summary = ProofAuditSummary::default();
        record_law_checks(
            "spec",
            &["law_a", "law_b"],
            Err(crate::lang::LangError::Backend {
                backend: "lean",
                detail: "runner crashed".to_owned(),
            }),
            &mut summary,
        );
        assert!(matches!(
            summary.lean_checks.get("spec::law_a"),
            Some(Check::Error { message }) if message.contains("runner crashed")
        ));
        assert!(matches!(
            summary.lean_checks.get("spec::law_b"),
            Some(Check::Error { message }) if message.contains("runner crashed")
        ));

        let mut summary2 = ProofAuditSummary::default();
        let mut partial = BTreeMap::new();
        partial.insert("law_a".to_owned(), Check::Passed { tests: 500 });
        record_law_checks("spec", &["law_a", "law_b"], Ok(partial), &mut summary2);
        assert_eq!(
            summary2.lean_checks.get("spec::law_a"),
            Some(&Check::Passed { tests: 500 })
        );
        assert!(matches!(
            summary2.lean_checks.get("spec::law_b"),
            Some(Check::Error { message }) if message.contains("omitted pending law")
        ));
    }
    #[test]
    fn unknown_laws_are_searched_in_process() {
        if !z3_available() {
            return;
        }
        let core = crate::lang::elaborate_spec(
            "law too_short: forall xs: List<Int>. List::len(xs) < 3;
             law same: forall xs: List<Int>. List::len(List::concat(xs, [])) == List::len(xs);
             law known: forall x: Int. x == x;",
        )
        .expect("spec");
        let summary = run_single_core_proof(
            "spec",
            &core,
            false,
            GrammarClassRequirement::default(),
            &BTreeMap::new(),
            None,
        );
        assert_eq!((summary.laws_unknown, summary.laws_proved), (2, 1));
        assert_eq!(summary.lean_checks.len(), 2);
        assert!(matches!(
            &summary.lean_checks["spec::too_short"],
            Check::Falsified { witness, .. } if witness == "[0, 0, 0]"
        ));
        assert_eq!(
            summary.lean_checks["spec::same"],
            Check::Passed { tests: 500 }
        );
    }

    #[test]
    fn audit_sources_never_run_the_lean_obligations_package() {
        let runner = ["obligations::", "run"].concat();
        for source in [include_str!("proofs.rs"), include_str!("law_search.rs")] {
            assert!(!source.contains(&runner));
        }
    }
}
