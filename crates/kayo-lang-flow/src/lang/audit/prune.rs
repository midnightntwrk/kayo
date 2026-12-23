#![forbid(unsafe_code)]
//! Corpus-pruning report (`kayo hillclimb --prune`).
//!
//! The report is advisory: nothing in this module writes or deletes a file.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};

use super::patterns::{CorpusMinimizationSummary, UniqueWitnessRow};
use super::{AuditOptions, CaseAuditEntry, EffectiveExecutionPlan};
use crate::lang::LangError;
use crate::lang::flow::KayoFlowManifest;

const WITNESS_ROWS: usize = 20;
const WITNESS_SAMPLE: usize = 3;
const ALL_DOMAIN: &str = "all";

/// One case whose obligations are all covered by the spanning subset.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PruneCandidate {
    /// Corpus case ID.
    pub case_id: String,
    /// Path of the case file.
    pub path: String,
    /// Owning `[[corpus]]`, or `None` for an explicit `[[case]]` without one.
    pub corpus: Option<String>,
}

/// Actionable corpus-pruning report over one domain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CorpusPruneReport {
    /// Analyzed domain, always intersected with `[coverage].domain`.
    pub domain: String,
    /// Credit-eligible cases of the domain.
    pub total_holding_cases: usize,
    /// Distinct obligations that those cases witness.
    pub total_covered_obligations: usize,
    /// Greedy subset that covers every witnessed obligation.
    pub minimal_spanning_cases: Vec<String>,
    /// Sole witnesses, by descending number of protected obligations.
    pub unique_witness_cases: Vec<UniqueWitnessRow>,
    /// Cases outside the spanning subset, by case ID.
    pub zero_marginal_cases: Vec<PruneCandidate>,
    /// Cases of the domain that were not analyzed because they are outside `[coverage].domain`.
    pub outside_coverage: usize,
    /// Declared evidence that this run did not collect; zero-marginal cases may still witness it.
    pub uncollected_evidence: Vec<String>,
}

/// The domain that a pruning report covers, resolved before the audit runs.
pub(super) struct PruneScope {
    label: String,
    /// Case IDs of an explicitly requested domain.
    members: Option<BTreeSet<String>>,
    corpora: BTreeMap<String, String>,
    object_legs: Vec<crate::lang::compare::CompareLeg>,
}

fn unknown(detail: String) -> LangError {
    LangError::Backend {
        backend: "prune-domain",
        detail,
    }
}

impl PruneScope {
    /// `None` when `opts` does not request a pruning report.
    pub(super) fn resolve(
        manifest: &KayoFlowManifest,
        opts: &AuditOptions,
    ) -> Result<Option<Self>, LangError> {
        use crate::lang::flow::manifest_v2::DomainExpr;
        if !opts.reports_pruning() {
            return Ok(None);
        }
        let members = opts
            .prune_domain
            .as_deref()
            .map(|name| manifest.domain_cases(name).map_err(unknown))
            .transpose()?;
        let label = match (&opts.prune_domain, &manifest.coverage.domain) {
            (Some(name), _) | (None, DomainExpr::Named(name)) => name.clone(),
            (None, expr @ DomainExpr::Predicate(_)) => expr.to_string(),
        };
        Ok(Some(Self {
            label,
            members,
            corpora: manifest
                .cases
                .iter()
                .filter_map(|c| Some((c.id.clone(), c.corpus.clone()?)))
                .collect(),
            object_legs: manifest.object_legs(),
        }))
    }

    /// The scope of a target without domains, where only `"all"` exists.
    pub(super) fn whole_corpus(opts: &AuditOptions) -> Result<Option<Self>, LangError> {
        if let Some(name) = opts.prune_domain.as_deref().filter(|name| *name != ALL_DOMAIN) {
            return Err(unknown(format!(
                "unknown domain `{name}` (expected one of: {ALL_DOMAIN})"
            )));
        }
        Ok(opts.reports_pruning().then(|| Self {
            label: ALL_DOMAIN.to_owned(),
            members: None,
            corpora: BTreeMap::new(),
            object_legs: Vec::new(),
        }))
    }

    /// `outside_coverage` extended by the cases outside a requested domain.
    pub(super) fn excluded(
        &self,
        cases: &[CaseAuditEntry],
        outside_coverage: &BTreeSet<String>,
    ) -> BTreeSet<String> {
        let mut out = outside_coverage.clone();
        if let Some(members) = &self.members {
            out.extend(cases.iter().map(|c| &c.id).filter(|id| !members.contains(*id)).cloned());
        }
        out
    }

    pub(super) fn report(
        self,
        summary: CorpusMinimizationSummary,
        cases: &[CaseAuditEntry],
        outside_coverage: &BTreeSet<String>,
        plan: &EffectiveExecutionPlan,
    ) -> CorpusPruneReport {
        let paths: BTreeMap<&str, &str> =
            cases.iter().map(|c| (c.id.as_str(), c.path.as_str())).collect();
        let mut uncollected_evidence = Vec::new();
        if !plan.mutations.value {
            uncollected_evidence.push("mutations".to_owned());
        }
        uncollected_evidence.extend(
            self.object_legs
                .iter()
                .filter(|leg| !plan.object_legs.value.contains(leg))
                .map(|leg| format!("object_leg::{}", leg.as_str())),
        );
        CorpusPruneReport {
            domain: self.label,
            total_holding_cases: summary.total_holding_cases,
            total_covered_obligations: summary.total_covered_obligations,
            minimal_spanning_cases: summary.minimal_spanning_cases,
            unique_witness_cases: summary.unique_witness_cases,
            zero_marginal_cases: summary
                .zero_marginal_cases
                .into_iter()
                .map(|case_id| PruneCandidate {
                    path: paths.get(case_id.as_str()).copied().unwrap_or_default().to_owned(),
                    corpus: self.corpora.get(&case_id).cloned(),
                    case_id,
                })
                .collect(),
            outside_coverage: self
                .members
                .as_ref()
                .map_or(0, |members| members.intersection(outside_coverage).count()),
            uncollected_evidence,
        }
    }
}

/// Renders the human-readable `--prune` report.
#[must_use]
pub fn render_prune_text(report: &CorpusPruneReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Corpus prune report [domain={}]: spanning={}/{} cases ({} obligations) | unique_witness={} | zero_marginal={}",
        report.domain,
        report.minimal_spanning_cases.len(),
        report.total_holding_cases,
        report.total_covered_obligations,
        report.unique_witness_cases.len(),
        report.zero_marginal_cases.len(),
    );
    if report.outside_coverage > 0 {
        let _ = writeln!(
            out,
            "Not analyzed: {} case(s) of this domain are outside [coverage].domain",
            report.outside_coverage
        );
    }
    if !report.uncollected_evidence.is_empty() {
        let _ = writeln!(
            out,
            "Incomplete evidence: this run did not collect {}; zero-marginal cases may still witness it",
            report.uncollected_evidence.join(", ")
        );
    }

    out.push_str("\nZero-marginal cases — candidates for removal or missing-obligation audit:\n");
    if report.zero_marginal_cases.is_empty() {
        out.push_str("  (none)\n");
    }
    for case in &report.zero_marginal_cases {
        let _ = writeln!(
            out,
            "  {}  ({}, corpus={})",
            case.case_id,
            case.path,
            case.corpus.as_deref().unwrap_or("-")
        );
    }

    let _ = writeln!(
        out,
        "\nLoad-bearing unique witnesses: {}",
        report.unique_witness_cases.len()
    );
    for row in report.unique_witness_cases.iter().take(WITNESS_ROWS) {
        let count = row.unique_obligations.len();
        let mut sample = row
            .unique_obligations
            .iter()
            .take(WITNESS_SAMPLE)
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join(", ");
        if count > WITNESS_SAMPLE {
            let _ = write!(sample, ", … +{} more", count - WITNESS_SAMPLE);
        }
        let _ = writeln!(out, "  {} ({count} unique: {sample})", row.case_id);
    }
    if report.unique_witness_cases.len() > WITNESS_ROWS {
        let _ = writeln!(
            out,
            "  … +{} more cases (`--json` lists all)",
            report.unique_witness_cases.len() - WITNESS_ROWS
        );
    }
    out
}
