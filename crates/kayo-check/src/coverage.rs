//! Typed dense `u32` rule coverage model, layered dependency delegation,
//! assumption enforcement, and deterministic summary export.

use std::collections::{BTreeMap, BTreeSet};

use kayo_symbolic::EvalTrace;
use serde::{Deserialize, Serialize};

use crate::model::CheckError;

/// Current schema identifier for [`CoverageReport::summary_json`].
pub const COVERAGE_SUMMARY_SCHEMA: &str = "kayo-coverage-summary";

/// Current schema version for [`CoverageReport::summary_json`].
pub const COVERAGE_SUMMARY_SCHEMA_VERSION: u32 = 1;

/// Semantic classification of a rule in the compiled definition.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RuleKind {
    /// Ordinary executable or simplification rule.
    #[default]
    Normal,
    /// Rule depending on an assumed totality annotation.
    AssumedTotal,
    /// Rule marked as underspecified.
    Underspecified,
}

/// Static metadata describing a dense rule index in a compiled specification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuleMetadata {
    /// Dense rule index matching [`EvalTrace::hit_rules`].
    pub rule_index: u32,
    /// Owning package name.
    pub package: String,
    /// Owning module name.
    pub module: String,
    /// Optional source rule label.
    pub label: Option<String>,
    /// Semantic classification of the rule.
    pub kind: RuleKind,
    /// Whether this rule is reachable from the checked entry points.
    pub reachable: bool,
}

/// Layered coverage delegation policy (`delegate_packages` and `delegate_modules`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DelegationPolicy {
    /// Packages whose coverage is delegated to their own test suites.
    pub delegate_packages: BTreeSet<String>,
    /// Modules whose coverage is delegated to their own test suites.
    pub delegate_modules: BTreeSet<String>,
}

impl DelegationPolicy {
    /// Returns `true` when rules in `(package, module)` are delegated to a dependency.
    #[must_use]
    pub fn is_delegated(&self, package: &str, module: &str) -> bool {
        self.delegate_packages.contains(package) || self.delegate_modules.contains(module)
    }
}

/// Effective coverage status for a single rule after applying delegation and assumption rules.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RuleStatus {
    /// Rule was hit at least once during execution.
    Covered,
    /// Rule was not hit and is neither delegated nor assumed/underspecified.
    Uncovered,
    /// Rule belongs to a delegated dependency package or module.
    DelegatedDependency {
        /// Owning package name.
        package: String,
        /// Owning module name.
        module: String,
    },
    /// Rule relies on an assumed totality annotation.
    AssumedTotal,
    /// Rule is marked underspecified.
    Underspecified,
}

/// Compact serializable dense hit-table snapshot persisted in the content-addressed store.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageSnapshot {
    /// Number of dense rule slots tracked.
    pub rule_slots: u32,
    /// Exact hit count per dense rule index.
    pub hit_counts: Vec<u64>,
    /// Packed 64-bit bitset of hit rule indices.
    pub hit_bitset: Vec<u64>,
}

/// Per-rule entry in a [`CoverageReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuleCoverageEntry {
    /// Dense rule index.
    pub rule_index: u32,
    /// Owning package name.
    pub package: String,
    /// Owning module name.
    pub module: String,
    /// Optional rule label.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    /// Recorded hit count for this rule.
    pub hits: u64,
    /// Whether this rule is reachable from the checked entry points.
    pub reachable: bool,
    /// Effective coverage status.
    pub status: RuleStatus,
}

/// Aggregated coverage counts for one package in [`CoverageReport::by_package`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageCoverageSummary {
    /// Total rules belonging to this package.
    pub total: u64,
    /// Covered rules in this package.
    pub covered: u64,
    /// Uncovered rules in this package.
    pub uncovered: u64,
    /// Rules classified as delegated dependencies.
    pub delegated_dependency: u64,
    /// Reachable assumed-total rules in this package.
    pub assumed_totals: u64,
    /// Reachable underspecified rules in this package.
    pub underspecified: u64,
}

/// Kind of assumption violation flagged when `--deny-assumed` is active.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AssumptionViolationKind {
    /// Reachable rule relies on an assumed totality annotation.
    AssumedTotal,
    /// Reachable rule is underspecified.
    Underspecified,
}

/// Typed policy violation for a single reachable assumed-total or underspecified rule.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoveragePolicyViolation {
    /// Dense rule index.
    pub rule_index: u32,
    /// Owning package name.
    pub package: String,
    /// Owning module name.
    pub module: String,
    /// Optional rule label.
    pub label: Option<String>,
    /// Violation classification.
    pub kind: AssumptionViolationKind,
}

/// Complete typed coverage report with per-package breakdown and deterministic JSON export.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageReport {
    /// Machine-readable schema identifier.
    pub schema: String,
    /// Machine-readable schema version.
    pub schema_version: u32,
    /// Total rules evaluated.
    pub total_rules: u64,
    /// Total covered rules.
    pub covered_rules: u64,
    /// Total uncovered non-delegated rules.
    pub uncovered_rules: u64,
    /// Total rules classified as delegated dependencies.
    pub delegated_rules: u64,
    /// Count of reachable assumed-total rules.
    pub reachable_assumed_totals: u64,
    /// Count of reachable underspecified rules.
    pub reachable_underspecified: u64,
    /// Per-package breakdown ordered lexicographically by package name.
    pub by_package: BTreeMap<String, PackageCoverageSummary>,
    /// Per-rule entries ordered by dense rule index.
    pub rules: Vec<RuleCoverageEntry>,
}

impl CoverageReport {
    /// Enforces `--deny-assumed` policy against reachable assumed-total and underspecified rules.
    ///
    /// # Errors
    /// Returns the list of typed [`CoveragePolicyViolation`] entries when `deny_assumed` is `true`
    /// and at least one reachable rule is `AssumedTotal` or `Underspecified`.
    pub fn enforce_policy(&self, deny_assumed: bool) -> Result<(), Vec<CoveragePolicyViolation>> {
        if !deny_assumed {
            return Ok(());
        }
        let violations: Vec<CoveragePolicyViolation> = self
            .rules
            .iter()
            .filter(|entry| entry.reachable)
            .filter_map(|entry| {
                let kind = match entry.status {
                    RuleStatus::AssumedTotal => AssumptionViolationKind::AssumedTotal,
                    RuleStatus::Underspecified => AssumptionViolationKind::Underspecified,
                    RuleStatus::Covered
                    | RuleStatus::Uncovered
                    | RuleStatus::DelegatedDependency { .. } => return None,
                };
                Some(CoveragePolicyViolation {
                    rule_index: entry.rule_index,
                    package: entry.package.clone(),
                    module: entry.module.clone(),
                    label: entry.label.clone(),
                    kind,
                })
            })
            .collect();

        if violations.is_empty() {
            Ok(())
        } else {
            Err(violations)
        }
    }

    /// Serializes this coverage report to deterministic pretty-printed JSON.
    ///
    /// # Errors
    /// Returns an error if JSON serialization fails.
    pub fn summary_json(&self) -> Result<String, CheckError> {
        serde_json::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("coverage summary JSON: {err}")))
    }
}

/// Dense `u32`-indexed rule coverage accumulator backed by hit counters and a 64-bit bitset.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CoverageModel {
    rules: Vec<RuleMetadata>,
    hit_counts: Vec<u64>,
    hit_bitset: Vec<u64>,
}

impl CoverageModel {
    /// Creates a new dense coverage model for `rules`, sorted deterministically by `rule_index`.
    #[must_use]
    pub fn new(mut rules: Vec<RuleMetadata>) -> Self {
        rules.sort_by_key(|rule| rule.rule_index);
        let slot_count = rules
            .last()
            .and_then(|rule| usize::try_from(rule.rule_index).ok())
            .map_or(0, |max_idx| max_idx.saturating_add(1));
        let word_count = slot_count.div_ceil(64);
        Self {
            rules,
            hit_counts: vec![0; slot_count],
            hit_bitset: vec![0; word_count],
        }
    }

    /// Records a single execution hit for dense `rule_index`.
    pub fn record_hit(&mut self, rule_index: u32) {
        let Ok(idx) = usize::try_from(rule_index) else {
            return;
        };
        if idx >= self.hit_counts.len() {
            let new_len = idx.saturating_add(1);
            self.hit_counts.resize(new_len, 0);
            self.hit_bitset.resize(new_len.div_ceil(64), 0);
        }
        self.hit_counts[idx] = self.hit_counts[idx].saturating_add(1);
        let word = idx / 64;
        let bit = idx % 64;
        self.hit_bitset[word] |= 1_u64 << bit;
    }

    /// Records hits for every rule index in `rule_indices`.
    pub fn record_hits(&mut self, rule_indices: &[u32]) {
        for &rule_index in rule_indices {
            self.record_hit(rule_index);
        }
    }

    /// Incorporates dense rule hits from a symbolic execution [`EvalTrace`].
    pub fn record_eval_trace(&mut self, trace: &EvalTrace) {
        self.record_hits(&trace.hit_rules);
    }

    /// Returns `true` when `rule_index` has been hit at least once.
    #[must_use]
    pub fn is_hit(&self, rule_index: u32) -> bool {
        let Ok(idx) = usize::try_from(rule_index) else {
            return false;
        };
        let word = idx / 64;
        let bit = idx % 64;
        self.hit_bitset
            .get(word)
            .is_some_and(|bits| (bits & (1_u64 << bit)) != 0)
    }

    /// Returns the total recorded hit count for `rule_index`.
    #[must_use]
    pub fn hit_count(&self, rule_index: u32) -> u64 {
        let Ok(idx) = usize::try_from(rule_index) else {
            return 0;
        };
        self.hit_counts.get(idx).copied().unwrap_or(0)
    }

    /// Returns the packed 64-bit bitset of hit rule indices.
    #[must_use]
    pub fn hit_bitset(&self) -> &[u64] {
        &self.hit_bitset
    }

    /// Captures a compact serializable [`CoverageSnapshot`] for CAS persistence.
    #[must_use]
    pub fn snapshot(&self) -> CoverageSnapshot {
        CoverageSnapshot {
            rule_slots: u32::try_from(self.hit_counts.len()).unwrap_or(u32::MAX),
            hit_counts: self.hit_counts.clone(),
            hit_bitset: self.hit_bitset.clone(),
        }
    }

    /// Builds a typed [`CoverageReport`] applying `delegation` policy.
    #[must_use]
    pub fn report(&self, delegation: &DelegationPolicy) -> CoverageReport {
        let mut by_package: BTreeMap<String, PackageCoverageSummary> = BTreeMap::new();
        let mut entries = Vec::with_capacity(self.rules.len());
        let mut covered_rules = 0_u64;
        let mut uncovered_rules = 0_u64;
        let mut delegated_rules = 0_u64;
        let mut reachable_assumed_totals = 0_u64;
        let mut reachable_underspecified = 0_u64;

        for rule in &self.rules {
            let hits = self.hit_count(rule.rule_index);
            let status = match rule.kind {
                RuleKind::AssumedTotal => RuleStatus::AssumedTotal,
                RuleKind::Underspecified => RuleStatus::Underspecified,
                RuleKind::Normal => {
                    if delegation.is_delegated(&rule.package, &rule.module) {
                        RuleStatus::DelegatedDependency {
                            package: rule.package.clone(),
                            module: rule.module.clone(),
                        }
                    } else if hits > 0 {
                        RuleStatus::Covered
                    } else {
                        RuleStatus::Uncovered
                    }
                }
            };

            let pkg = by_package.entry(rule.package.clone()).or_default();
            pkg.total += 1;
            match &status {
                RuleStatus::Covered => {
                    covered_rules += 1;
                    pkg.covered += 1;
                }
                RuleStatus::Uncovered => {
                    uncovered_rules += 1;
                    pkg.uncovered += 1;
                }
                RuleStatus::DelegatedDependency { .. } => {
                    delegated_rules += 1;
                    pkg.delegated_dependency += 1;
                }
                RuleStatus::AssumedTotal => {
                    if rule.reachable {
                        reachable_assumed_totals += 1;
                        pkg.assumed_totals += 1;
                    }
                }
                RuleStatus::Underspecified => {
                    if rule.reachable {
                        reachable_underspecified += 1;
                        pkg.underspecified += 1;
                    }
                }
            }

            entries.push(RuleCoverageEntry {
                rule_index: rule.rule_index,
                package: rule.package.clone(),
                module: rule.module.clone(),
                label: rule.label.clone(),
                hits,
                reachable: rule.reachable,
                status,
            });
        }

        CoverageReport {
            schema: COVERAGE_SUMMARY_SCHEMA.to_owned(),
            schema_version: COVERAGE_SUMMARY_SCHEMA_VERSION,
            total_rules: u64::try_from(entries.len()).unwrap_or(u64::MAX),
            covered_rules,
            uncovered_rules,
            delegated_rules,
            reachable_assumed_totals,
            reachable_underspecified,
            by_package,
            rules: entries,
        }
    }

    /// Evaluates the report under `delegation` and enforces `--deny-assumed` policy.
    ///
    /// # Errors
    /// Returns typed [`CoveragePolicyViolation`] items when `deny_assumed` is `true`
    /// and reachable assumed-total or underspecified rules exist.
    pub fn enforce_policy(
        &self,
        delegation: &DelegationPolicy,
        deny_assumed: bool,
    ) -> Result<(), Vec<CoveragePolicyViolation>> {
        self.report(delegation).enforce_policy(deny_assumed)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::{
        AssumptionViolationKind, CoverageModel, DelegationPolicy, RuleKind, RuleMetadata,
        RuleStatus,
    };

    fn sample_rules() -> Vec<RuleMetadata> {
        vec![
            RuleMetadata {
                rule_index: 0,
                package: "core".to_owned(),
                module: "EVAL".to_owned(),
                label: Some("step-add".to_owned()),
                kind: RuleKind::Normal,
                reachable: true,
            },
            RuleMetadata {
                rule_index: 1,
                package: "stdlib".to_owned(),
                module: "INT-EXT".to_owned(),
                label: Some("int-mod".to_owned()),
                kind: RuleKind::Normal,
                reachable: true,
            },
            RuleMetadata {
                rule_index: 2,
                package: "core".to_owned(),
                module: "EVAL".to_owned(),
                label: Some("assumed-total-fn".to_owned()),
                kind: RuleKind::AssumedTotal,
                reachable: true,
            },
            RuleMetadata {
                rule_index: 3,
                package: "core".to_owned(),
                module: "EVAL".to_owned(),
                label: Some("dead-underspec".to_owned()),
                kind: RuleKind::Underspecified,
                reachable: false,
            },
            RuleMetadata {
                rule_index: 4,
                package: "core".to_owned(),
                module: "EVAL".to_owned(),
                label: Some("live-underspec".to_owned()),
                kind: RuleKind::Underspecified,
                reachable: true,
            },
        ]
    }

    #[test]
    fn delegation_and_deny_assumed_enforcement() {
        let mut model = CoverageModel::new(sample_rules());
        model.record_hits(&[0, 0]);
        assert!(model.is_hit(0));
        assert_eq!(model.hit_count(0), 2);
        assert!(!model.is_hit(1));

        let delegation = DelegationPolicy {
            delegate_packages: BTreeSet::from(["stdlib".to_owned()]),
            delegate_modules: BTreeSet::new(),
        };

        let report = model.report(&delegation);
        assert_eq!(report.covered_rules, 1);
        assert_eq!(report.uncovered_rules, 0);
        assert_eq!(report.delegated_rules, 1);
        assert_eq!(report.reachable_assumed_totals, 1);
        assert_eq!(report.reachable_underspecified, 1);
        assert_eq!(
            report.rules[1].status,
            RuleStatus::DelegatedDependency {
                package: "stdlib".to_owned(),
                module: "INT-EXT".to_owned(),
            }
        );

        let stdlib_pkg = report.by_package.get("stdlib").expect("stdlib package");
        assert_eq!(stdlib_pkg.delegated_dependency, 1);

        assert!(report.enforce_policy(false).is_ok());

        let violations = report
            .enforce_policy(true)
            .expect_err("reachable assumed/underspecified rules must fail --deny-assumed");
        assert_eq!(violations.len(), 2);
        assert_eq!(violations[0].rule_index, 2);
        assert_eq!(violations[0].kind, AssumptionViolationKind::AssumedTotal);
        assert_eq!(violations[1].rule_index, 4);
        assert_eq!(violations[1].kind, AssumptionViolationKind::Underspecified);

        let json = report.summary_json().expect("serialize coverage summary");
        assert!(json.contains("\"kayo-coverage-summary\""));
        assert!(json.contains("\"by_package\""));
    }

    #[test]
    fn deny_assumed_passes_when_only_unreachable_assumptions_exist() {
        let rules = vec![
            RuleMetadata {
                rule_index: 0,
                package: "core".to_owned(),
                module: "MAIN".to_owned(),
                label: None,
                kind: RuleKind::Normal,
                reachable: true,
            },
            RuleMetadata {
                rule_index: 1,
                package: "core".to_owned(),
                module: "MAIN".to_owned(),
                label: Some("unreachable-total".to_owned()),
                kind: RuleKind::AssumedTotal,
                reachable: false,
            },
        ];
        let mut model = CoverageModel::new(rules);
        model.record_hit(0);
        assert!(model.enforce_policy(&DelegationPolicy::default(), true).is_ok());
    }
}
