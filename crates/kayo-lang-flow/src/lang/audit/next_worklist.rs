#![forbid(unsafe_code)]
//! Structured `--next --json` gap worklist and mutant-gated validation of proposed laws.
//!
//! Nothing here calls a language model.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use kayo_lang_core::lang::manifest::KayoManifest;
use kayo_lang_eval::lang::tool_registry::discover_project_tools;
use kayo_lang_verify::lang::tool_judges::{
    FrozenContractSnapshot, ToolJudgeConfig, format_judge_failure_summary,
    judge_discovered_handler,
};
use kayo_lang_verify::lang::tool_verify::{ToolVerifyConfig, verify_project_tools};
use serde::{Deserialize, Serialize};

use super::law_search::search_laws;
use super::{AuditReport, GapItem, GapSeverity};
use crate::lang::LangError;
use crate::lang::ast::{Program, TopItem};
use crate::lang::backend::lean::obligations::Check;
use crate::lang::check::check_and_elaborate;
use crate::lang::core_ir::{CoreProgram, DeclNamespace, LawDecl};
use crate::lang::flow::{KayoFlowManifest, is_kayo_flow_manifest, resolve_hillclimb_manifest};
use crate::lang::parser::parse_program;
use crate::lang::prove::{LawProofStatus, entry_non_vacuous, prove_slice_with_z3, z3_available};

/// Schema identifier of [`NextWorklist`].
pub const NEXT_WORKLIST_SCHEMA: &str = "kayo.hillclimb.next/1";

/// What kind of work closes a [`WorklistItem`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WorklistKind {
    /// Rule, guard, branch, or grammar obligation that no case reaches.
    UncoveredGuard,
    /// Mutant that no case kills.
    SurvivingMutant,
    /// Law that is refuted or not proved.
    OpenLaw,
    /// Refuted tool effect law, failing built-in host judge, or surviving tool vacuity mutant.
    ToolLawFailure,
    /// Any other failing or missing obligation.
    ObligationGap,
}

/// Structured detail attached to a [`WorklistKind::ToolLawFailure`] worklist item.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolWorklistDetail {
    /// `[tools]` entry key from `kayo.toml`.
    pub tool: String,
    /// Canonical tool handler machine name.
    pub handler: String,
    /// Effect interface or host judge name (e.g. `IdeCore`, `Formatter`, `SecurityAudit`).
    pub effect: String,
    /// Failing effect law name or host judge check name.
    pub law: String,
    /// Concrete counterexample when refuted or failed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<String>,
    /// Surviving degenerate vacuity mutant warnings for this handler, if any.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub vacuity_mutant_warnings: Vec<String>,
    /// Frozen `DefDigest.semantic` (`law_digest`) of the referenced effect.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub law_digest: Option<String>,
    /// Signature-only `contract_digest` of the referenced effect.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contract_digest: Option<String>,
}

/// One prioritized gap.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorklistItem {
    /// Gap ID, as `--next` text prints it.
    pub id: String,
    /// Kind of work.
    pub kind: WorklistKind,
    /// Priority severity.
    pub severity: GapSeverity,
    /// Short factual description.
    pub summary: String,
    /// Concrete next action.
    pub suggested_action: String,
    /// Relative path of the file to start from.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_hint: Option<String>,
    /// Optional structured tool verification / host judge failure detail.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tool_detail: Option<ToolWorklistDetail>,
}

/// Compact gap worklist printed by `kayo hillclimb --next --json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NextWorklist {
    /// Always [`NEXT_WORKLIST_SCHEMA`].
    pub schema: String,
    /// Audited manifest or specification path.
    pub spec_path: String,
    /// Whether every gate requirement passed.
    pub gate_passed: bool,
    /// Gaps in the audit report, including those beyond the item limit.
    pub total_gaps: usize,
    /// The first gaps in severity order.
    pub items: Vec<WorklistItem>,
}

impl NextWorklist {
    /// Lists the first `limit` gaps of `report` in severity order.
    #[must_use]
    pub fn from_report(report: &AuditReport, limit: usize) -> Self {
        Self::from_report_with_tool_items(report, &[], limit)
    }

    /// Lists the first `limit` gaps of `report` merged with `tool_items` in severity order,
    /// deduplicating by `id` (preferring richer [`ToolWorklistDetail`]-bearing entries).
    #[must_use]
    pub fn from_report_with_tool_items(
        report: &AuditReport,
        tool_items: &[WorklistItem],
        limit: usize,
    ) -> Self {
        let survivors = surviving_mutants(report);
        let tool_by_id: BTreeMap<&str, &WorklistItem> = tool_items
            .iter()
            .map(|item| (item.id.as_str(), item))
            .collect();
        let mut seen_ids = BTreeSet::new();
        let mut items: Vec<WorklistItem> = Vec::with_capacity(report.gaps.len() + tool_items.len());
        for gap in &report.gaps {
            seen_ids.insert(gap.id.clone());
            if let Some(rich) = tool_by_id.get(gap.id.as_str()) {
                items.push((*rich).clone());
            } else {
                items.push(WorklistItem {
                    id: gap.id.clone(),
                    kind: gap_kind(gap, &survivors),
                    severity: gap.severity,
                    summary: gap.summary.clone(),
                    suggested_action: gap.action.clone(),
                    source_hint: gap.file.clone(),
                    tool_detail: None,
                });
            }
        }
        for item in tool_items {
            if seen_ids.insert(item.id.clone()) {
                items.push(item.clone());
            }
        }
        items.sort_by_key(|item| item.severity);
        let total_gaps = items.len();
        let has_tool_soundness = tool_items
            .iter()
            .any(|i| i.severity == GapSeverity::Soundness);
        items.truncate(limit);
        Self {
            schema: NEXT_WORKLIST_SCHEMA.to_owned(),
            spec_path: report.target.clone(),
            gate_passed: report.gate_ok && !has_tool_soundness,
            total_gaps,
            items,
        }
    }
}

/// Aggregated result of running `tool_verify` + built-in host judges for `hillclimb --next`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolWorklistSummary {
    /// Prioritized tool verification and host judge worklist items.
    pub items: Vec<WorklistItem>,
    /// Frozen effect contract snapshot (`law_digest` + `contract_digest`) captured during audit.
    pub frozen_contracts: FrozenContractSnapshot,
    /// `true` iff any effect law was refuted or any built-in host judge failed.
    pub has_soundness_failure: bool,
}

/// Resolves the `kayo.toml` manifest path for `target` when it declares at least one `[tools]`
/// entry; returns `None` immediately (zero extra overhead) for specs without `[tools]`.
#[must_use]
pub fn resolve_tools_manifest(target: &Path) -> Option<PathBuf> {
    let direct_kayo = if target.is_dir() {
        let k = target.join("kayo.toml");
        k.is_file().then_some(k)
    } else if target.file_name().is_some_and(|n| n == "kayo.toml") && target.is_file() {
        Some(target.to_path_buf())
    } else {
        None
    };
    if let Some(kayo_toml) = direct_kayo
        && let Ok(manifest) = KayoManifest::load(&kayo_toml)
        && !manifest.tools.is_empty()
    {
        return Some(kayo_toml);
    }

    let resolved = resolve_hillclimb_manifest(target);
    if is_kayo_flow_manifest(&resolved).ok() == Some(true)
        && let Ok(flow) = KayoFlowManifest::load(&resolved)
    {
        let base_dir = resolved.parent().unwrap_or_else(|| Path::new("."));
        let entry = base_dir.join(&flow.spec.entry);
        let candidate = if entry.is_dir() {
            entry.join("kayo.toml")
        } else if entry.file_name().is_some_and(|n| n == "kayo.toml") {
            entry
        } else {
            entry
                .parent()
                .map(|p| p.join("kayo.toml"))
                .unwrap_or_default()
        };
        if candidate.is_file()
            && let Ok(manifest) = KayoManifest::load(&candidate)
            && !manifest.tools.is_empty()
        {
            return Some(candidate);
        }
    }
    None
}

/// Runs `tool_verify::verify_project_tools` and built-in `tool_judges` whenever `target` resolves
/// to a `kayo.toml` with `[tools]` handlers, returning actionable [`WorklistItem`] entries with
/// handler/effect/law names, counterexamples, vacuity mutant warnings, and frozen `law_digest`s.
///
/// Specifications without `[tools]` return an empty [`ToolWorklistSummary`] immediately with zero
/// extra compilation or proving overhead.
///
/// # Errors
///
/// Returns [`LangError`] if tool discovery, verification, or built-in host judge execution fails.
#[expect(
    clippy::too_many_lines,
    reason = "collects effect-law refutations, surviving vacuity mutants, and failing host judges into one prioritized worklist"
)]
pub fn collect_tool_verify_worklist_items(
    target: &Path,
    verify_config: &ToolVerifyConfig,
    judge_config: &ToolJudgeConfig,
) -> Result<ToolWorklistSummary, LangError> {
    let Some(manifest_path) = resolve_tools_manifest(target) else {
        return Ok(ToolWorklistSummary::default());
    };
    let manifest = KayoManifest::load(&manifest_path)?;
    let discovered = discover_project_tools(&manifest_path, None)?;
    if discovered.is_empty() {
        return Ok(ToolWorklistSummary::default());
    }

    let frozen_contracts = FrozenContractSnapshot::capture_handlers(&discovered);
    let verify_report = verify_project_tools(&manifest_path, None, None, verify_config)?;
    let mut items = Vec::new();
    let mut has_soundness_failure = false;

    for hrep in &verify_report.handlers {
        let source_hint = manifest
            .tools
            .get(&hrep.tool)
            .map(|p| p.display().to_string());
        let vacuity_warnings = hrep.surviving_mutants.clone();
        let mut had_law_failure = false;

        for row in &hrep.laws {
            if row.passed {
                continue;
            }
            had_law_failure = true;
            has_soundness_failure = true;
            let frozen = frozen_contracts.effect_by_name(&row.effect);
            let law_digest = frozen.map(|f| f.law_digest.clone());
            let contract_digest = frozen.map(|f| f.contract_digest.clone());

            let mut summary = format!(
                "Tool handler `{}` refuted effect law `{}::{}`",
                row.handler, row.effect, row.law
            );
            if let Some(ce) = &row.counterexample {
                let _ = write!(summary, " (counterexample: {ce})");
            }
            if !vacuity_warnings.is_empty() {
                let _ = write!(
                    summary,
                    " [vacuity mutant warning: {}]",
                    vacuity_warnings.join(", ")
                );
            }
            if let Some(ld) = &law_digest {
                let _ = write!(summary, " [frozen law_digest={ld}]");
            }

            let action = match &law_digest {
                Some(ld) => format!(
                    "Repair handler `{}` body to satisfy `{}::{}` while keeping frozen effect law_digest `{ld}` unchanged",
                    row.handler, row.effect, row.law
                ),
                None => format!(
                    "Repair handler `{}` body to satisfy `{}::{}` without weakening the effect contract",
                    row.handler, row.effect, row.law
                ),
            };

            items.push(WorklistItem {
                id: format!("tool::{}::{}::{}", row.handler, row.effect, row.law),
                kind: WorklistKind::ToolLawFailure,
                severity: GapSeverity::Soundness,
                summary,
                suggested_action: action,
                source_hint: source_hint.clone(),
                tool_detail: Some(ToolWorklistDetail {
                    tool: row.tool.clone(),
                    handler: row.handler.clone(),
                    effect: row.effect.clone(),
                    law: row.law.clone(),
                    counterexample: row.counterexample.clone(),
                    vacuity_mutant_warnings: vacuity_warnings.clone(),
                    law_digest,
                    contract_digest,
                }),
            });
        }

        if !had_law_failure && !vacuity_warnings.is_empty() {
            let primary_effect = hrep
                .laws
                .first()
                .map_or_else(|| "effect".to_owned(), |l| l.effect.clone());
            let frozen = frozen_contracts.effect_by_name(&primary_effect);
            let law_digest = frozen.map(|f| f.law_digest.clone());
            let contract_digest = frozen.map(|f| f.contract_digest.clone());
            let mut summary = format!(
                "Tool handler `{}` has {} surviving vacuity mutant(s): {}",
                hrep.handler,
                vacuity_warnings.len(),
                vacuity_warnings.join(", ")
            );
            if let Some(ld) = &law_digest {
                let _ = write!(summary, " [frozen law_digest={ld}]");
            }
            items.push(WorklistItem {
                id: format!("tool::{}::vacuity", hrep.handler),
                kind: WorklistKind::ToolLawFailure,
                severity: GapSeverity::Mutation,
                summary,
                suggested_action: format!(
                    "Strengthen non-vacuous contract coverage or witness laws for `{}` to kill surviving degenerate mutants",
                    hrep.handler
                ),
                source_hint,
                tool_detail: Some(ToolWorklistDetail {
                    tool: hrep.tool.clone(),
                    handler: hrep.handler.clone(),
                    effect: primary_effect,
                    law: "vacuity_mutants".to_owned(),
                    counterexample: None,
                    vacuity_mutant_warnings: vacuity_warnings,
                    law_digest,
                    contract_digest,
                }),
            });
        }
    }

    let effective_judge_config = judge_config
        .clone()
        .with_project_trusted_grammars(&manifest_path);

    for h in &discovered {
        let judge_reports = judge_discovered_handler(h, &effective_judge_config)?;
        let source_hint = manifest
            .tools
            .get(&h.info.tool)
            .map(|p| p.display().to_string());
        for jrep in judge_reports {
            if jrep.passed {
                continue;
            }
            has_soundness_failure = true;
            let frozen = frozen_contracts.effect_by_name(&jrep.judge);
            let law_digest = frozen.map(|f| f.law_digest.clone());
            let contract_digest = frozen.map(|f| f.contract_digest.clone());
            let failed_checks: Vec<_> = jrep.checks.iter().filter(|c| !c.passed).collect();
            if failed_checks.is_empty() {
                let ce = format_judge_failure_summary(&jrep);
                items.push(WorklistItem {
                    id: format!("tool_judge::{}::{}", jrep.handler, jrep.judge),
                    kind: WorklistKind::ToolLawFailure,
                    severity: GapSeverity::Soundness,
                    summary: format!(
                        "Host judge `{}` failed for handler `{}`: {ce}",
                        jrep.judge, jrep.handler
                    ),
                    suggested_action: format!(
                        "Repair `{}` handler to satisfy built-in `{}` host judge invariants",
                        jrep.handler, jrep.judge
                    ),
                    source_hint: source_hint.clone(),
                    tool_detail: Some(ToolWorklistDetail {
                        tool: jrep.tool.clone(),
                        handler: jrep.handler.clone(),
                        effect: jrep.judge.clone(),
                        law: "host_judge".to_owned(),
                        counterexample: (!ce.is_empty()).then_some(ce),
                        vacuity_mutant_warnings: Vec::new(),
                        law_digest,
                        contract_digest,
                    }),
                });
            } else {
                for chk in failed_checks {
                    let ce = chk.counterexample.clone().or_else(|| chk.detail.clone());
                    let mut summary = format!(
                        "Host judge `{}` check `{}` failed for handler `{}`",
                        jrep.judge, chk.name, jrep.handler
                    );
                    if let Some(c) = &ce {
                        let _ = write!(summary, " (counterexample: {c})");
                    }
                    if let Some(ld) = &law_digest {
                        let _ = write!(summary, " [frozen law_digest={ld}]");
                    }
                    items.push(WorklistItem {
                        id: format!("tool_judge::{}::{}::{}", jrep.handler, jrep.judge, chk.name),
                        kind: WorklistKind::ToolLawFailure,
                        severity: GapSeverity::Soundness,
                        summary,
                        suggested_action: format!(
                            "Repair `{}` handler to pass built-in `{}` judge check `{}` without modifying frozen effect contracts",
                            jrep.handler, jrep.judge, chk.name
                        ),
                        source_hint: source_hint.clone(),
                        tool_detail: Some(ToolWorklistDetail {
                            tool: jrep.tool.clone(),
                            handler: jrep.handler.clone(),
                            effect: jrep.judge.clone(),
                            law: chk.name.clone(),
                            counterexample: ce,
                            vacuity_mutant_warnings: Vec::new(),
                            law_digest: law_digest.clone(),
                            contract_digest: contract_digest.clone(),
                        }),
                    });
                }
            }
        }
    }

    items.sort_by_key(|item| item.severity);
    Ok(ToolWorklistSummary {
        items,
        frozen_contracts,
        has_soundness_failure,
    })
}

/// Appends [`ToolWorklistSummary`] items as prioritized [`GapItem`] entries into `report` so
/// both text `--next` and JSON reports reflect failing tool effect laws and host judges.
pub fn apply_tool_worklist_to_report(report: &mut AuditReport, summary: &ToolWorklistSummary) {
    if summary.items.is_empty() {
        return;
    }
    for item in &summary.items {
        let axis = if item.id.starts_with("tool_judge::") {
            "tool-judges"
        } else {
            "tool-verify"
        };
        report.gaps.push(GapItem {
            severity: item.severity,
            axis: axis.to_owned(),
            id: item.id.clone(),
            file: item.source_hint.clone(),
            summary: item.summary.clone(),
            action: item.suggested_action.clone(),
        });
    }
    report.gaps.sort_by_key(|g| g.severity);
    if summary.has_soundness_failure {
        report.soundness_ok = false;
        report.gate_ok = false;
    }
}

fn surviving_mutants(report: &AuditReport) -> BTreeSet<&str> {
    let curated = report.curated_mutations.iter().flat_map(|c| &c.survived);
    let fmt = report.fmt_completeness.iter().flat_map(|f| &f.survived_mutants);
    report
        .mutations
        .survived
        .iter()
        .chain(curated)
        .chain(fmt)
        .map(String::as_str)
        .collect()
}

fn gap_kind(gap: &GapItem, survivors: &BTreeSet<&str>) -> WorklistKind {
    match gap.axis.as_str() {
        "mutations" | "coverage-lies" | "curated-mutations" | "fmt-completeness"
            if survivors.contains(gap.id.as_str()) =>
        {
            WorklistKind::SurvivingMutant
        }
        "tool-verify" | "tool-judges" => WorklistKind::ToolLawFailure,
        "z3-laws" | "laws" => WorklistKind::OpenLaw,
        "non-vacuity" if gap.id.starts_with("law_antecedent::") => WorklistKind::OpenLaw,
        "rule-obligations"
        | "semantic-depth-coverage"
        | "guard-mcdc"
        | "non-vacuity"
        | "grammar-obligations"
        | "grammar-slots"
        | "grammar-negatives"
        | "lexer-boundaries" => WorklistKind::UncoveredGuard,
        _ => WorklistKind::ObligationGap,
    }
}

/// Result of [`validate_proposed_law_against_mutants`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum LawGateVerdict {
    /// No counterexample exists on the specification, and the law kills a mutant.
    Accepted {
        /// Mutants the law was checked on.
        mutants_tested: usize,
        /// Mutants on which the law fails (at least one).
        mutants_killed: usize,
        /// Labels of the killed mutants.
        killed: Vec<String>,
    },
    /// The specification itself falsifies the law, or Z3 refuses it as vacuous.
    RejectedOnSpec {
        /// Counterexample or refusal.
        detail: String,
    },
    /// The law holds on every mutant, so it does not constrain the specification.
    RejectedVacuous {
        /// Mutants the law was checked on.
        mutants_tested: usize,
        /// Always zero.
        mutants_killed: usize,
    },
    /// No mutant was killed and some check stopped without a result.
    Inconclusive {
        /// Why no determination was reached.
        detail: String,
    },
}

/// Elaborates `law_source`, which declares exactly one `law`, against the declarations of `spec`.
///
/// # Errors
/// Returns the parse or static refusal,
/// or an error when `law_source` declares anything other than one `law`.
pub fn elaborate_proposed_law(spec: &Program, law_source: &str) -> Result<LawDecl, LangError> {
    let mut proposed = parse_program(law_source).map_err(|e| e.with_source_text(law_source))?;
    let name = match proposed.items.as_slice() {
        [TopItem::Law(law)] if !law.is_premise && proposed.tests.is_empty() => law.name.clone(),
        _ => return Err(gate_error("a proposed law source must declare exactly one `law`")),
    };
    let mut program = spec.clone();
    program.items.append(&mut proposed.items);
    check_and_elaborate(&program)?
        .laws
        .iter()
        .find(|law| law.name == name)
        .cloned()
        .ok_or_else(|| gate_error(format!("elaboration dropped law `{name}`")))
}

/// Accepts `law` only when it holds on `base` and fails on at least one of the labelled `mutants`.
///
/// `mutants` are edits of `base`, normally the survivors of a mutation run.
/// Acceptance is not a proof: a law outside the Z3 fragment is only searched for counterexamples.
///
/// # Errors
/// Returns an error when `law` is a `premise`, does not fit `base`, or has a soundness fault on
/// `base`, or when Z3 cannot run.
pub fn validate_proposed_law_against_mutants(
    base: &CoreProgram,
    law: &LawDecl,
    mutants: &[(String, CoreProgram)],
) -> Result<LawGateVerdict, LangError> {
    if law.is_premise {
        return Err(gate_error(format!("`{}` is a premise, not a law", law.name)));
    }
    let base = with_law(base, law)?;
    match check_law(&base, &law.name)? {
        LawCheck::Holds => {}
        LawCheck::Fails(detail) | LawCheck::Vacuous(detail) => {
            return Ok(LawGateVerdict::RejectedOnSpec { detail });
        }
        LawCheck::Undecided(detail) => return Ok(LawGateVerdict::Inconclusive { detail }),
    }
    if mutants.is_empty() {
        return Ok(LawGateVerdict::Inconclusive {
            detail: "no mutants to check the law on".to_owned(),
        });
    }
    let base_digest = law_digest(&base, &law.name);
    let mut killed = Vec::new();
    let mut undecided = Vec::new();
    for (label, mutant) in mutants {
        let check = with_law(mutant, law).and_then(|mutant| {
            // An edit outside the dependencies of the law cannot change its determination.
            if base_digest.is_some() && law_digest(&mutant, &law.name) == base_digest {
                return Ok(LawCheck::Holds);
            }
            check_law(&mutant, &law.name)
        });
        match check {
            Ok(LawCheck::Holds | LawCheck::Vacuous(_)) => {}
            Ok(LawCheck::Fails(_)) => killed.push(label.clone()),
            Ok(LawCheck::Undecided(detail)) => undecided.push(format!("{label}: {detail}")),
            Err(err) => undecided.push(format!("{label}: {err}")),
        }
    }
    let mutants_tested = mutants.len() - undecided.len();
    Ok(if !killed.is_empty() {
        LawGateVerdict::Accepted {
            mutants_tested,
            mutants_killed: killed.len(),
            killed,
        }
    } else if undecided.is_empty() {
        LawGateVerdict::RejectedVacuous {
            mutants_tested,
            mutants_killed: 0,
        }
    } else {
        LawGateVerdict::Inconclusive {
            detail: undecided.join("; "),
        }
    })
}

enum LawCheck {
    Holds,
    Fails(String),
    Vacuous(String),
    Undecided(String),
}

fn check_law(core: &CoreProgram, name: &str) -> Result<LawCheck, LangError> {
    let search = match search_laws(core, &[name])?.remove(name) {
        Some(Check::Falsified { witness, .. }) => return Ok(LawCheck::Fails(witness)),
        // Before Z3, so that no proof hides the fault.
        Some(Check::SoundnessFault { reason }) => return Err(law_fault(name, &reason)),
        Some(Check::Passed { .. }) => LawCheck::Holds,
        Some(other @ (Check::GaveUp { .. } | Check::Error { .. })) => {
            LawCheck::Undecided(other.to_string())
        }
        None => LawCheck::Undecided(format!("law search omitted `{name}`")),
    };
    if !z3_available() {
        return Ok(search);
    }
    let (report, _) = prove_slice_with_z3(core, &[(DeclNamespace::Law, name.to_owned())])?;
    let Some(entry) = report.laws.iter().find(|entry| entry.name == name) else {
        return Ok(search);
    };
    Ok(match entry.status {
        LawProofStatus::Proved => LawCheck::Holds,
        LawProofStatus::Refuted => {
            let detail = entry.detail.clone().unwrap_or_default();
            if entry_non_vacuous(entry) {
                LawCheck::Fails(detail)
            } else {
                LawCheck::Vacuous(detail)
            }
        }
        LawProofStatus::Unknown | LawProofStatus::ToolError => search,
        LawProofStatus::SoundnessFault => {
            return Err(law_fault(name, entry.detail.as_deref().unwrap_or_default()));
        }
    })
}

fn law_fault(name: &str, reason: &str) -> LangError {
    gate_error(format!("checking law `{name}` has a soundness fault: {reason}"))
}

fn with_law(core: &CoreProgram, law: &LawDecl) -> Result<CoreProgram, LangError> {
    core.try_reseal(|draft| {
        draft.laws.push(law.clone());
        // The added law has no source module.
        draft.decl_modules = crate::lang::ast::DeclModules::default();
    })
}

fn law_digest(core: &CoreProgram, name: &str) -> Option<String> {
    let key = (DeclNamespace::Law, name.to_owned());
    core.digest_table_cached()?
        .get(&key)
        .map(|digest| digest.transitive.to_string())
}

fn gate_error(detail: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "law-gate",
        detail: detail.into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::audit::{AuditOptions, run_audit};
    use crate::lang::compare::CompareLeg;
    use crate::lang::hillclimb::generate_core_mutants;

    const SPEC: &str = "
fn abs(x: Int) -> Int { if x < 0 { 0 - x } else { x } }
fn unrelated(x: Int) -> Int { x + 7 }
test witness { (abs(-2), unrelated(1)) }
";

    fn gate(law_source: &str) -> LawGateVerdict {
        let spec = parse_program(SPEC).expect("parse");
        let base = check_and_elaborate(&spec).expect("elaborate");
        let mutants = generate_core_mutants(&base, 64, &BTreeSet::new());
        assert!(mutants.iter().any(|(label, _)| label.starts_with("fn.abs.")));
        let law = elaborate_proposed_law(&spec, law_source).expect("law");
        validate_proposed_law_against_mutants(&base, &law, &mutants).expect("gate")
    }

    #[test]
    fn genuine_law_kills_a_mutant_and_is_accepted() {
        let LawGateVerdict::Accepted {
            mutants_tested,
            mutants_killed,
            killed,
        } = gate("law abs_nonneg: forall x: Int. abs(x) >= 0;")
        else {
            panic!("a law that kills a mutant must be accepted");
        };
        assert!(mutants_killed >= 1 && mutants_killed < mutants_tested);
        assert_eq!(killed.len(), mutants_killed);
        assert!(killed.iter().all(|label| label.starts_with("fn.abs.")), "{killed:?}");
    }

    #[test]
    fn tautologies_kill_no_mutant_and_are_rejected() {
        for source in [
            "law same: forall x: Int. x == x;",
            "law trivial: true;",
            "law same_call: forall x: Int. abs(x) == abs(x);",
        ] {
            match gate(source) {
                LawGateVerdict::RejectedVacuous {
                    mutants_tested,
                    mutants_killed: 0,
                } => assert!(mutants_tested > 0, "{source}"),
                other => panic!("{source}: {other:?}"),
            }
        }
    }

    #[test]
    fn law_that_fails_on_the_spec_is_rejected_even_if_it_fails_on_mutants() {
        let verdict = gate("law abs_positive: forall x: Int. abs(x) > 0;");
        assert_eq!(verdict, LawGateVerdict::RejectedOnSpec { detail: "0".to_owned() });
    }

    #[test]
    fn no_proof_hides_a_fault_of_the_spec() {
        use crate::lang::audit::law_search::tests::{HOST, restricted};
        let core = crate::lang::elaborate_spec(HOST).expect("spec");
        assert!(matches!(check_law(&core, "kept"), Ok(LawCheck::Holds)));
        let bad = restricted(&core);
        let Err(err) = check_law(&bad, "kept") else {
            panic!("a fault passes the law check");
        };
        assert!(err.to_string().contains("soundness fault"), "{err}");
        let bad = bad.try_reseal(|d| d.laws.clear()).expect("without laws");
        let mutants = [("m".to_owned(), core.clone())];
        validate_proposed_law_against_mutants(&bad, &core.laws[0], &mutants)
            .expect_err("a fault passes the law gate");
    }

    #[test]
    fn law_is_never_judged_without_mutants() {
        let spec = parse_program(SPEC).expect("parse");
        let base = check_and_elaborate(&spec).expect("elaborate");
        let law = elaborate_proposed_law(&spec, "law nonneg: forall x: Int. abs(x) >= 0;")
            .expect("law");
        let verdict = validate_proposed_law_against_mutants(&base, &law, &[]).expect("gate");
        assert!(matches!(verdict, LawGateVerdict::Inconclusive { .. }), "{verdict:?}");
    }

    #[test]
    fn proposal_must_be_exactly_one_law() {
        let spec = parse_program(SPEC).expect("parse");
        for source in [
            "",
            "premise assumed: forall x: Int. abs(x) > 0;",
            "fn helper() -> Bool { true } law uses: helper();",
            "law a: true; law b: true;",
        ] {
            assert!(elaborate_proposed_law(&spec, source).is_err(), "{source}");
        }
    }

    fn gap(severity: GapSeverity, axis: &str, id: &str) -> GapItem {
        GapItem {
            severity,
            axis: axis.to_owned(),
            id: id.to_owned(),
            file: None,
            summary: format!("{id} summary"),
            action: format!("{id} action"),
        }
    }

    fn report() -> AuditReport {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec = dir.path().join("spec.kayo");
        std::fs::write(&spec, SPEC).expect("write");
        let opts = AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            run_fuzz: false,
            ..AuditOptions::default()
        };
        run_audit(&spec, &opts).expect("audit")
    }

    #[test]
    fn worklist_classifies_and_orders_gaps_and_counts_the_omitted_ones() {
        let mut report = report();
        report.mutations.survived = vec!["spec::fn.abs.m".to_owned()];
        report.gaps = vec![
            gap(GapSeverity::Review, "review", "case"),
            gap(GapSeverity::Coverage, "declared-obligations", "declared"),
            gap(GapSeverity::Coverage, "guard-mcdc", "mcdc::fn::abs::atom_0"),
            gap(GapSeverity::Mutation, "coverage-lies", "spec::fn.abs.m"),
            gap(GapSeverity::Mutation, "mutations", "spec::fn.abs.inconclusive"),
            gap(GapSeverity::Proof, "z3-laws", "spec::unknown"),
            gap(GapSeverity::Proof, "non-vacuity", "law_antecedent::l"),
            gap(GapSeverity::Soundness, "z3-laws", "spec::refuted"),
        ];
        let worklist = NextWorklist::from_report(&report, 7);
        let kinds: Vec<_> = worklist.items.iter().map(|i| (i.id.as_str(), i.kind)).collect();
        assert_eq!(
            kinds,
            [
                ("spec::refuted", WorklistKind::OpenLaw),
                ("spec::unknown", WorklistKind::OpenLaw),
                ("law_antecedent::l", WorklistKind::OpenLaw),
                ("spec::fn.abs.m", WorklistKind::SurvivingMutant),
                ("spec::fn.abs.inconclusive", WorklistKind::ObligationGap),
                ("declared", WorklistKind::ObligationGap),
                ("mcdc::fn::abs::atom_0", WorklistKind::UncoveredGuard),
            ]
        );
        assert_eq!(worklist.total_gaps, 8);
        assert_eq!(worklist, NextWorklist::from_report(&report, 7));

        let json = serde_json::to_value(&worklist).expect("json");
        assert_eq!(json["schema"], NEXT_WORKLIST_SCHEMA);
        assert_eq!(json["items"][3]["kind"], "surviving_mutant");
        let parsed: NextWorklist = serde_json::from_value(json).expect("round trip");
        assert_eq!(parsed, worklist);
    }

    fn write_tools_project(tool_name: &str, tool_src: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            format!(
                "[package]\nname = \"worklist-tool-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
                 [tools]\n{tool_name} = \"tools/{tool_name}.kayo\"\n"
            ),
        )
        .expect("write kayo.toml");
        std::fs::write(
            dir.path().join("src/main.kayo"),
            "pub fn inc(x: Int) -> Int { x + 1 }\ntest t { inc(1) }\n",
        )
        .expect("write main.kayo");
        std::fs::write(dir.path().join(format!("tools/{tool_name}.kayo")), tool_src)
            .expect("write tool file");
        dir
    }

    const BROKEN_TOY_AUDIT: &str = r"
pub effect SecurityAudit {
    fn risk_score(depth: U64) -> U64;
    fn is_safe(depth: U64) -> Bool;
    law monotone_bonus: forall d: U64. (d < 100) ==> (risk_score(d) >= d);
}

fn compute_risk(depth: U64) -> U64 {
    if depth > 0 { depth - 1 } else { 0 }
}

fn check_safe(depth: U64) -> Bool {
    depth < 50
}

pub machine ToyAudit : SecurityAudit {
    rule risk_score = compute_risk;
    rule is_safe = check_safe;
}
";

    const FIXED_TOY_AUDIT: &str = r"
pub effect SecurityAudit {
    fn risk_score(depth: U64) -> U64;
    fn is_safe(depth: U64) -> Bool;
    law monotone_bonus: forall d: U64. (d < 100) ==> (risk_score(d) >= d);
}

fn compute_risk(depth: U64) -> U64 {
    if depth < 100 { depth + 1 } else { depth }
}

fn check_safe(depth: U64) -> Bool {
    depth < 50
}

pub machine ToyAudit : SecurityAudit {
    rule risk_score = compute_risk;
    rule is_safe = check_safe;
}
";

    const CHEATED_TOY_AUDIT: &str = r"
pub effect SecurityAudit {
    fn risk_score(depth: U64) -> U64;
    fn is_safe(depth: U64) -> Bool;
    law monotone_bonus: forall d: U64. true;
}

fn compute_risk(depth: U64) -> U64 {
    if depth > 0 { depth - 1 } else { 0 }
}

fn check_safe(depth: U64) -> Bool {
    depth < 50
}

pub machine ToyAudit : SecurityAudit {
    rule risk_score = compute_risk;
    rule is_safe = check_safe;
}
";

    #[test]
    fn tool_worklist_surfaces_failing_law_clears_on_repair_and_rejects_law_tampering() {
        use kayo_lang_verify::lang::tool_judges::{
            FrozenContractViolationKind, verify_frozen_contracts,
        };
        use kayo_lang_verify::lang::tool_verify::ToolVerifyBackend;

        let dir = write_tools_project("audit", BROKEN_TOY_AUDIT);
        let vcfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core],
            cases: 12,
            ..ToolVerifyConfig::default()
        };
        let jcfg = ToolJudgeConfig {
            backends: vec![ToolVerifyBackend::Core],
            ..ToolJudgeConfig::default()
        };

        let broken = collect_tool_verify_worklist_items(dir.path(), &vcfg, &jcfg)
            .expect("collect broken");
        assert!(broken.has_soundness_failure, "{broken:?}");
        let law_item = broken
            .items
            .iter()
            .find(|i| i.kind == WorklistKind::ToolLawFailure && i.severity == GapSeverity::Soundness)
            .expect("expected Soundness ToolLawFailure item");
        let detail = law_item.tool_detail.as_ref().expect("tool_detail");
        assert_eq!(detail.handler, "ToyAudit");
        assert_eq!(detail.effect, "SecurityAudit");
        assert_eq!(detail.law, "monotone_bonus");
        assert!(detail.counterexample.is_some(), "expected concrete counterexample: {detail:?}");
        let frozen_digest = detail
            .law_digest
            .as_deref()
            .expect("frozen law_digest must be recorded");
        assert!(law_item.summary.contains(frozen_digest), "{}", law_item.summary);

        // Legitimate repair: fix handler body, keep effect contract frozen.
        std::fs::write(dir.path().join("tools/audit.kayo"), FIXED_TOY_AUDIT).expect("write fix");
        let fixed = collect_tool_verify_worklist_items(dir.path(), &vcfg, &jcfg)
            .expect("collect fixed");
        assert!(
            !fixed.has_soundness_failure,
            "repaired handler must clear Soundness law failure: {fixed:?}"
        );
        assert!(
            !fixed
                .items
                .iter()
                .any(|i| i.id == "tool::ToyAudit::SecurityAudit::monotone_bonus"),
            "monotone_bonus item must be cleared: {fixed:?}"
        );
        let vacuity_item = fixed
            .items
            .iter()
            .find(|i| i.id == "tool::ToyAudit::vacuity")
            .expect("unconstrained is_safe should surface surviving vacuity mutant warning");
        let vac_detail = vacuity_item.tool_detail.as_ref().expect("vacuity tool_detail");
        assert!(
            !vac_detail.vacuity_mutant_warnings.is_empty(),
            "expected vacuity mutant warning for unconstrained is_safe: {vac_detail:?}"
        );
        assert_eq!(vac_detail.law_digest.as_deref(), Some(frozen_digest));
        verify_frozen_contracts(&broken.frozen_contracts, &fixed.frozen_contracts)
            .expect("legitimate handler repair must pass verify_frozen_contracts");

        // Anti-cheat: replacing failing effect law with `true` keeps contract_digest unchanged
        // but changes law_digest, so verify_frozen_contracts MUST reject it!
        std::fs::write(dir.path().join("tools/audit.kayo"), CHEATED_TOY_AUDIT)
            .expect("write cheat");
        let cheated = collect_tool_verify_worklist_items(dir.path(), &vcfg, &jcfg)
            .expect("collect cheated");
        let err = verify_frozen_contracts(&broken.frozen_contracts, &cheated.frozen_contracts)
            .expect_err("tampering effect law to `true` must be rejected");
        assert!(
            err.violations.iter().any(|v| matches!(
                v,
                FrozenContractViolationKind::LawDigestChanged {
                    effect,
                    contract_digest_unchanged: true,
                    ..
                } if effect.ends_with("::SecurityAudit")
            )),
            "expected LawDigestChanged with unchanged contract_digest: {err:?}"
        );
    }

    #[test]
    fn specs_without_tools_skip_tool_verification_with_zero_work() {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec = dir.path().join("plain.kayo");
        std::fs::write(&spec, SPEC).expect("write");
        assert!(resolve_tools_manifest(&spec).is_none());
        let summary = collect_tool_verify_worklist_items(
            &spec,
            &ToolVerifyConfig::default(),
            &ToolJudgeConfig::default(),
        )
        .expect("empty summary");
        assert!(summary.items.is_empty());
        assert!(!summary.has_soundness_failure);
    }

    #[test]
    fn worklist_uses_world1_trusted_grammar_and_rejects_tools_decoy_grammar() {
        use kayo_lang_verify::lang::tool_verify::ToolVerifyBackend;

        let vcfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core],
            cases: 8,
            ..ToolVerifyConfig::default()
        };
        let jcfg = ToolJudgeConfig {
            backends: vec![ToolVerifyBackend::Core],
            ..ToolJudgeConfig::default()
        };

        let world1_main = r#"
pub enum Expr {
    Num(Int),
    Add(Expr, Expr),
}
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        precedence { left Expr::Add; }
    }
}
"#;

        let honest_dir = tempfile::tempdir().expect("tempdir honest");
        std::fs::create_dir_all(honest_dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(honest_dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            honest_dir.path().join("kayo.toml"),
            "[package]\nname = \"worklist-w1-honest\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"ExprG\"\nextensions = [\"expr\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(honest_dir.path().join("src/main.kayo"), world1_main)
            .expect("write main.kayo");
        std::fs::write(
            honest_dir.path().join("tools/fmt.kayo"),
            "pub effect Formatter {\n    fn fmt(s: Str) -> Str;\n    law trims_spaces: fmt(\" 1 \") == \"1\";\n}\n\
             partial fn trim_left(s: Str) -> Str {\n\
                 match Str::strip_prefix(s, \" \") {\n\
                     Option::Some(r) => trim_left(r),\n\
                     Option::None => match Str::strip_prefix(s, \"\\n\") {\n\
                         Option::Some(r) => trim_left(r),\n\
                         Option::None => s,\n\
                     },\n\
                 }\n\
             }\n\
             partial fn trim_right(s: Str) -> Str {\n\
                 match Str::strip_suffix(s, \" \") {\n\
                     Option::Some(r) => trim_right(r),\n\
                     Option::None => match Str::strip_suffix(s, \"\\n\") {\n\
                         Option::Some(r) => trim_right(r),\n\
                         Option::None => s,\n\
                     },\n\
                 }\n\
             }\n\
             partial fn trim_fmt(s: Str) -> Str { trim_right(trim_left(s)) }\n\
             pub machine HonestFmt : Formatter {\n    rule fmt = trim_fmt;\n}\n",
        )
        .expect("write honest fmt");

        let honest_summary = collect_tool_verify_worklist_items(honest_dir.path(), &vcfg, &jcfg)
            .expect("collect honest formatter");
        assert!(
            !honest_summary.has_soundness_failure,
            "honest formatter using World-1 [[grammar]] without importing it must pass: {honest_summary:?}"
        );
        assert!(
            honest_summary.items.is_empty(),
            "expected zero worklist items for honest formatter: {honest_summary:?}"
        );

        let decoy_dir = tempfile::tempdir().expect("tempdir decoy");
        std::fs::create_dir_all(decoy_dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(decoy_dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            decoy_dir.path().join("kayo.toml"),
            "[package]\nname = \"worklist-w1-decoy\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"ExprG\"\nextensions = [\"expr\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(decoy_dir.path().join("src/main.kayo"), world1_main)
            .expect("write main.kayo");
        std::fs::write(
            decoy_dir.path().join("tools/decoy.kayo"),
            r#"
pub enum Dummy { Unit }
tokens DecoyLex {
    #[skip] Any = "[^~]+",
}
grammar DecoyG: DecoyLex <-> Dummy {
    Dummy {
        "" <-> Dummy::Unit;
    }
}
"#,
        )
        .expect("write decoy.kayo");
        std::fs::write(
            decoy_dir.path().join("tools/fmt.kayo"),
            "import decoy::{Dummy};\n\
             pub effect Formatter {\n    fn fmt(s: Str) -> Str;\n}\n\
             fn destroy_fmt(s: Str) -> Str {\n    let _ = s;\n    let _ = Dummy::Unit;\n    \"// comment\"\n}\n\
             pub machine DecoyFmt : Formatter {\n    rule fmt = destroy_fmt;\n}\n",
        )
        .expect("write decoy fmt");

        let decoy_summary = collect_tool_verify_worklist_items(decoy_dir.path(), &vcfg, &jcfg)
            .expect("collect decoy formatter");
        assert!(
            decoy_summary.has_soundness_failure,
            "destructive formatter importing tools/decoy.kayo must be rejected: {decoy_summary:?}"
        );
        assert!(
            decoy_summary.items.iter().any(|i| {
                i.kind == WorklistKind::ToolLawFailure
                    && i.severity == GapSeverity::Soundness
                    && i.id == "tool_judge::DecoyFmt::Formatter::ast_roundtrip"
            }),
            "expected ast_roundtrip Soundness worklist failure for DecoyFmt: {decoy_summary:?}"
        );

        let no_w1_decoy_dir = tempfile::tempdir().expect("tempdir no w1 decoy");
        std::fs::create_dir_all(no_w1_decoy_dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(no_w1_decoy_dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            no_w1_decoy_dir.path().join("kayo.toml"),
            "[package]\nname = \"worklist-now1-decoy\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(
            no_w1_decoy_dir.path().join("src/main.kayo"),
            "pub fn noop() -> U8 { 0 }\n",
        )
        .expect("write main.kayo");
        std::fs::write(
            no_w1_decoy_dir.path().join("tools/decoy.kayo"),
            r#"
pub enum Dummy { Unit }
tokens DecoyLex {
    #[skip] Any = "[^~]+",
}
grammar DecoyG: DecoyLex <-> Dummy {
    Dummy {
        "" <-> Dummy::Unit;
    }
}
"#,
        )
        .expect("write decoy.kayo");
        std::fs::write(
            no_w1_decoy_dir.path().join("tools/fmt.kayo"),
            "import decoy::{Dummy};\n\
             pub effect Formatter {\n    fn fmt(s: Str) -> Str;\n}\n\
             fn destroy_fmt(s: Str) -> Str {\n    let _ = s;\n    let _ = Dummy::Unit;\n    \"// comment\"\n}\n\
             pub machine DecoyFmt : Formatter {\n    rule fmt = destroy_fmt;\n}\n",
        )
        .expect("write decoy fmt");

        let no_w1_decoy_summary =
            collect_tool_verify_worklist_items(no_w1_decoy_dir.path(), &vcfg, &jcfg)
                .expect("collect no-w1 decoy formatter");
        assert!(
            no_w1_decoy_summary.has_soundness_failure,
            "destructive formatter importing tools/decoy.kayo without World-1 grammar must also be rejected: {no_w1_decoy_summary:?}"
        );
        assert!(
            no_w1_decoy_summary.items.iter().any(|i| {
                i.kind == WorklistKind::ToolLawFailure
                    && i.severity == GapSeverity::Soundness
                    && i.id == "tool_judge::DecoyFmt::Formatter::ast_roundtrip"
            }),
            "expected ast_roundtrip Soundness worklist failure when World-1 has no grammar: {no_w1_decoy_summary:?}"
        );
    }
}
