#![forbid(unsafe_code)]
//! Structured `--next --json` gap worklist and mutant-gated validation of proposed laws.
//!
//! Nothing here calls a language model.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use super::law_search::search_laws;
use super::{AuditReport, GapItem, GapSeverity};
use crate::lang::LangError;
use crate::lang::ast::{Program, TopItem};
use crate::lang::backend::lean::obligations::Check;
use crate::lang::check::check_and_elaborate;
use crate::lang::core_ir::{CoreProgram, DeclNamespace, LawDecl};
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
    /// Any other failing or missing obligation.
    ObligationGap,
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
        let survivors = surviving_mutants(report);
        let mut gaps: Vec<&GapItem> = report.gaps.iter().collect();
        gaps.sort_by_key(|gap| gap.severity);
        Self {
            schema: NEXT_WORKLIST_SCHEMA.to_owned(),
            spec_path: report.target.clone(),
            gate_passed: report.gate_ok,
            total_gaps: gaps.len(),
            items: gaps
                .into_iter()
                .take(limit)
                .map(|gap| WorklistItem {
                    id: gap.id.clone(),
                    kind: gap_kind(gap, &survivors),
                    severity: gap.severity,
                    summary: gap.summary.clone(),
                    suggested_action: gap.action.clone(),
                    source_hint: gap.file.clone(),
                })
                .collect(),
        }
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
}
