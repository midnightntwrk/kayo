#![forbid(unsafe_code)]
//! Unified, zero-hardcoding audit report engine (`kayo hillclimb`) for **any** Kayo flow.
//!
//! Strictly uses Kayo's canonical `terminology.toml` vocabulary:
//! - `flow` (`FLOW.toml`), `corpus`, `case`
//! - `subject` (`specification`, `implementation`, `mutant`), `identity` (BLAKE3)
//! - `projection`, `domain`, `check`, `determination` (`Holds`, `DoesNotHold`, `Inconclusive`)
//! - `obligation`, `coverage`, `mutation`, `kill`, `waiver`, `proof`, `sign-off`, `report`
//!
//! Zero language-specific strings live in this module. Project-owned `[[obligation]]`,
//! `[[group]]`, `[[projection]]`, and `[audit]` settings live directly in `FLOW.toml`.

pub mod adequacy_v2;
pub mod buckets;
pub mod cliffs;
pub mod compiler_cases;
pub mod connected;
pub use compiler_cases::CompilerCase;
mod finalize;
mod fmt_audit;
mod grammar_fuzz;
pub use grammar_fuzz::GrammarFuzzSummary;
mod object;
pub use object::ObjectOptions;
pub mod grammar_analysis;
pub mod html;
mod law_antecedents;
pub mod law_search;
pub mod mutant_dominators;
pub mod next_worklist;
pub mod patterns;
pub mod promote;
mod plan;
pub use plan::{Axis, EffectiveExecutionPlan, ManifestPlanInputs, PlanRequest, PlanSource};
pub use patterns::{
    CorpusMinimizationSummary, FmtPatternSpec, FmtTokenMatcher, HubEdges, ObligationLegRow,
    UniqueWitnessRow, WaiverAuditRow, WaiverScope, WaiverSpec, WaiverStanding,
};
mod proofs;
mod prune;
pub use prune::{CorpusPruneReport, PruneCandidate, render_prune_text};
mod properties;
pub use properties::*;
pub mod review;
mod root_scope;
mod spec_flow;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::lang::LangError;
use crate::lang::compare::{CompareLeg, LegVerdict, NotRunReason};
use crate::lang::flow::{
    find_sibling_mutations_toml, is_kayo_flow_manifest, resolve_hillclimb_manifest,
};
use crate::lang::hillclimb::MutationKillReport;

use grammar_analysis::{GrammarClassRequirement, GrammarProofRow};
use review::{
    CaseReviewInfo, find_git_root, git_rev_short, load_review_ledger, review_ledger_path,
};
use spec_flow::{rel_display, run_external_driver_audit, run_kayo_corpus_audit};

/// Optional `[audit]` settings read directly from `FLOW.toml`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "TOML manifest boolean flags in [hillclimb] / [audit]"
)]
pub struct AuditSettings {
    /// Required determinism policy.
    #[serde(default)]
    pub determinism: DeterminismRequirement,
    /// Per-declaration determinism requirements.
    #[serde(default)]
    pub determinism_overrides: BTreeMap<String, DeterminismRequirement>,
    /// Required progress policy.
    #[serde(default)]
    pub progress: ProgressRequirement,
    /// Per-declaration progress requirements.
    #[serde(default)]
    pub progress_overrides: BTreeMap<String, ProgressRequirement>,
    /// Required totality policy.
    #[serde(default)]
    pub totality: TotalityRequirement,
    /// Required step complexity policy.
    #[serde(default)]
    pub step_complexity: StepComplexityRequirement,
    /// Per-declaration step complexity requirements.
    #[serde(default)]
    pub step_complexity_overrides: BTreeMap<String, StepComplexityRequirement>,
    /// Required codec policy.
    #[serde(default)]
    pub codec_policy: CodecPolicyRequirement,
    /// Per-declaration codec policy requirements.
    #[serde(default)]
    pub codec_policy_overrides: BTreeMap<String, CodecPolicyRequirement>,
    /// Required bounds policy.
    #[serde(default)]
    pub bounds: BoundsRequirement,
    /// Required Lean proof policy.
    #[serde(default)]
    pub lean_proofs: LeanProofsRequirement,
    /// Library roots of the Lean package whose modules may import `KoreLean`.
    /// The specification and proof roots are refused.
    #[serde(default, deserialize_with = "kore_equiv_roots")]
    pub lean_kore_equiv_roots: Vec<String>,
    /// Required laws policy.
    #[serde(default)]
    pub laws: LawsRequirement,
    /// Required noninterference policy.
    #[serde(default)]
    pub noninterference: NoninterferenceRequirement,
    /// External effect namespaces permitted by this specification.
    #[serde(default)]
    pub allowed_effects: Option<Vec<String>>,
    /// Secret tapes indexed by machine name.
    #[serde(default)]
    pub secret_tapes: BTreeMap<String, Vec<String>>,
    /// Optional human-friendly flow title shown in reports.
    #[serde(default)]
    pub title: Option<String>,
    /// Require 100% of cases to have a current BLAKE3 sign-off in `REVIEW.toml`.
    #[serde(default)]
    pub require_signed_off: bool,
    /// Fail `--gate` if Z3 reports any reachable checked-arithmetic overflow/underflow warning.
    #[serde(default)]
    pub fail_on_bounds_warnings: bool,
    /// Fail `--gate` while any case is still at its declared `gap`.
    #[serde(default)]
    pub fail_on_gaps: bool,
    /// Optional grammar class assertion (`any`, `data_dependent`, `glr`, `unambiguous`, `lr1`, `ll1`).
    /// Advisory by default (`any`); policy/assertion ONLY (never gates language features).
    #[serde(default)]
    pub grammar_class: GrammarClassRequirement,
    /// Per-grammar class overrides (`grammar_class_overrides = { XmlGrammar = "data_dependent" }`).
    /// Policy/assertion ONLY — lets a spec assert `grammar_class = "lr1"` globally while explicitly
    /// permitting specific named Tier C or GLR grammars.
    #[serde(default)]
    pub grammar_class_overrides: BTreeMap<String, GrammarClassRequirement>,
    /// Require every `[spec]` `.kayo` file to be canonically formatted (`kayo fmt --check`).
    #[serde(default)]
    pub require_fmt: bool,
    /// Require full 5-axis formatter & lint completeness (`constructs`, `slots/directives`,
    /// `token pairs`, two-sided `lints`, and `100%` formatter mutation killing) for any
    /// `[[projection]] kind = "fmt"` (works for both `kayo-lang` and any user-DSL `grammar`).
    #[serde(default)]
    pub require_fmt_completeness: bool,
    /// Require every static refusal code registered in `DIAGNOSTIC_CATALOG` to be exercised by at
    /// least one corpus case in this `hillclimb.toml`.
    #[serde(default)]
    pub require_compiler_diagnostics: bool,
    /// Pinned refusals at compiler boundaries outside the source evaluator.
    #[serde(default)]
    pub compiler_cases: Vec<CompilerCase>,
    /// Optional CAS-backed freshness gates for exploratory campaigns (`fuzz`, `cliffs`,
    /// `crash_dst`, `refine`).
    #[serde(default)]
    pub campaigns: crate::lang::campaign::CampaignRequirements,
}

fn kore_equiv_roots<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<String>, D::Error> {
    let roots = Vec::deserialize(d)?;
    crate::lang::backend::lean::audit::validate_kore_lean_roots(&roots)
        .map_err(|e| serde::de::Error::custom(format!("lean_kore_equiv_roots: {e}")))?;
    Ok(roots)
}

/// Metamorphic relation for user-declared `[[property]]` entries in `FLOW.toml`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PropertyRelation {
    /// Every listed case must produce an identical projected result.
    EquivalentOutputs,
    /// Every pair of listed cases must produce pairwise distinct projected results.
    DistinctOutputs,
    /// Every listed case must be a formatting fixed point (`blake3(fmt(src)) == blake3(src)`).
    FixedPoint,
}

/// User-declared cross-case metamorphic `[[property]]` in `FLOW.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FlowPropertySpec {
    /// Unique property name.
    pub name: String,
    /// Optional plain-English explanation of what this property checks.
    #[serde(default)]
    pub description: String,
    /// Projection name (defaults to flow's active projection).
    #[serde(default)]
    pub projection: String,
    /// Metamorphic relation (`equivalent_outputs` or `distinct_outputs`).
    pub relation: PropertyRelation,
    /// Case IDs participating in this property group (at least 2).
    pub cases: Vec<String>,
    /// Optional reason accepting that the property does not hold yet.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub waive: Option<String>,
}

/// Reconciled determination for one user-declared `[[property]]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowPropertyResult {
    /// Property name.
    pub name: String,
    /// Description from `FLOW.toml`.
    pub description: String,
    /// Projection name.
    pub projection: String,
    /// Relation (`equivalent_outputs` or `distinct_outputs`).
    pub relation: PropertyRelation,
    /// Case IDs checked.
    pub cases: Vec<String>,
    /// `true` iff the property determination is `Holds`.
    pub holds: bool,
    /// The property does not hold under a `waive` reason.
    #[serde(default)]
    pub waived: bool,
    /// The property holds on `Holds` cases although `waive` declares that it does not.
    #[serde(default)]
    pub xpass: bool,
    /// Failure witnesses when `holds == false`.
    pub failures: Vec<String>,
}

/// Projection declaration parsed from `[[projection]]` in `FLOW.toml`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowProjectionSpec {
    /// Projection name (e.g. `"result"`).
    #[serde(default)]
    pub name: String,
    /// Projection kind (e.g. `"end"`, `"canonical"`, `"cell"`).
    #[serde(default)]
    pub kind: String,
}

/// Project-owned audit metadata parsed directly from `FLOW.toml` (zero separate `AUDIT.toml`!).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowAuditMetadata {
    /// `[hillclimb]` (or legacy `[audit]`) gate settings and title.
    #[serde(default, alias = "hillclimb")]
    pub audit: AuditSettings,
    /// `[[projection]]` declarations from `FLOW.toml`.
    #[serde(default)]
    pub projection: Vec<FlowProjectionSpec>,
    /// Optional `[[group]]` case-grouping rules for UI filtering.
    #[serde(default)]
    pub group: Vec<CaseGroupRule>,
    /// Optional `[[obligation]]` declarations (domain obligations, refusal checklists, spec chapters).
    #[serde(default)]
    pub obligation: Vec<ObligationSpec>,
    /// Optional user-declared metamorphic `[[property]]` checks across cases.
    #[serde(default)]
    pub property: Vec<FlowPropertySpec>,
    /// Optional `[coverage]` depth-1/depth-2 & intra-fn branch policy.
    #[serde(default, deserialize_with = "deserialize_coverage")]
    pub coverage: crate::lang::coverage::CoverageConfig,
    /// Optional unified `[[waiver]]` entries (single-item and hub-scoped).
    #[serde(default)]
    pub waiver: Vec<patterns::WaiverSpec>,
    /// Optional host-side `[[fmt_pattern]]` obligations over `SyntaxArena`.
    #[serde(default)]
    pub fmt_pattern: Vec<patterns::FmtPatternSpec>,
}

/// Reads `[coverage]` without its `domain` key, which the flow manifest resolves.
fn deserialize_coverage<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<crate::lang::coverage::CoverageConfig, D::Error> {
    let mut table = toml::Table::deserialize(deserializer)?;
    table.remove("domain");
    table.try_into().map_err(serde::de::Error::custom)
}

/// Optional case-grouping rule declared via `[[group]]` in `FLOW.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaseGroupRule {
    /// Short machine key.
    pub key: String,
    /// Display label.
    pub label: String,
    /// Match case IDs starting with any of these prefixes.
    #[serde(default)]
    pub prefixes: Vec<String>,
    /// Match case IDs containing any of these substrings.
    #[serde(default)]
    pub contains: Vec<String>,
    /// Match explicit case IDs.
    #[serde(default)]
    pub cases: Vec<String>,
}

/// Single declared `[[obligation]]` in `FLOW.toml` (a production, rule, refusal code, or feature
/// the corpus is expected to reach).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObligationSpec {
    /// Unique obligation identifier (e.g. `"refusal:linear-field-borrow"`).
    pub id: String,
    /// Obligation category (e.g. `"Static Refusals"`, `"Compose & SOACs"`).
    pub category: String,
    /// Concise description of what the corpus must reach.
    #[serde(default)]
    pub description: String,
    /// Reached if listed case IDs exist and their check determination is `Holds`.
    #[serde(default)]
    pub cases: Vec<String>,
    /// Reached if listed static/runtime refusal codes are observed in the corpus.
    #[serde(default)]
    pub refusals: Vec<String>,
    /// Reached if listed `"Machine::rule"` / `"Compose::step"` obligations fire dynamically.
    #[serde(default)]
    pub rules: Vec<String>,
    /// Optional harness-bound World-2 `query` name (`query(source) -> Bool` or `query(Trace<M>) -> Bool`).
    #[serde(default)]
    pub query: Option<String>,
    /// Optional projection name for `query` obligations.
    #[serde(default)]
    pub projection: Option<String>,
    /// Minimum distinct `Holds` cases matching `query` or `fmt_pattern` (default `1`).
    #[serde(default)]
    pub min_hits: Option<usize>,
    /// Optional reference to a declared `[[fmt_pattern]]` ID.
    #[serde(default)]
    pub fmt_pattern: Option<String>,
    /// Optional tool or campaign identifier that discovered this obligation (e.g. `"kayo fuzz"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub found_by: Option<String>,
    /// Optional rationale explaining why this obligation exists so future edits preserve it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rationale: Option<String>,
}

/// Which selection takes precedence over the flow manifest.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum LegsSource {
    /// Use project defaults.
    #[default]
    Default,
    /// Use the explicit CLI selection.
    Cli,
    /// Only compare corpus cases on the reference.
    Fast,
}

/// Execution options for [`run_audit`].
#[derive(Debug, Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent `kayo hillclimb` switches (mutations, proofs, gate, paranoid kernels)"
)]
pub struct AuditOptions {
    /// Origin of the leg selection.
    pub legs_source: LegsSource,
    /// Backend legs to evaluate.
    pub legs: Vec<CompareLeg>,
    /// Run surface AST + Core-IR semantic mutations and differential anti-hardcoding probes.
    pub run_mutations: bool,
    /// Per-program surface mutant cap (default `8`).
    pub mutation_cap: usize,
    /// Run live Z3 proofs (laws, overlaps, bounds).
    pub run_prove: bool,
    /// Run deterministic generated differential & grammar parity fuzzing (`--no-fuzz` disables).
    pub run_fuzz: bool,
    /// Maximum number of gaps emitted by `--next`.
    pub next_limit: usize,
    /// Enforce soundness and configured gate requirements.
    pub gate: bool,
    /// Replay Lean proof packages through every bundled external kernel checker
    /// (`lake check --paranoid`, `lake comparator --paranoid`).
    pub paranoid: bool,
    /// Attach a [`CorpusPruneReport`] to the audit report.
    pub prune: bool,
    /// Domain of the pruning report (defaults to `[coverage].domain`); implies `prune`.
    pub prune_domain: Option<String>,
}

impl AuditOptions {
    /// Whether the audit builds a [`CorpusPruneReport`].
    #[must_use]
    pub const fn reports_pruning(&self) -> bool {
        self.prune || self.prune_domain.is_some()
    }

    /// Lowers these options and the object-leg override into an unresolved [`PlanRequest`].
    #[must_use]
    pub fn plan_request(&self, object_legs: Option<&[CompareLeg]>) -> PlanRequest {
        PlanRequest {
            fast: self.legs_source == LegsSource::Fast,
            subject_legs: (self.legs_source == LegsSource::Cli).then(|| self.legs.clone()),
            object_legs: object_legs.map(<[CompareLeg]>::to_vec),
            prove: (!self.run_prove).then_some(false),
            mutations: (!self.run_mutations).then_some(false),
            fuzz: (!self.run_fuzz).then_some(false),
        }
    }

    fn resolve_plan(
        &self,
        object_legs: Option<&[CompareLeg]>,
        flow_meta: &FlowAuditMetadata,
        manifest: ManifestPlanInputs<'_>,
    ) -> EffectiveExecutionPlan {
        EffectiveExecutionPlan::resolve(
            &self.plan_request(object_legs),
            &ManifestPlanInputs {
                needs_proofs: flow_meta.audit.needs_proofs() || manifest.needs_proofs,
                ..manifest
            },
        )
    }
}

impl Default for AuditOptions {
    fn default() -> Self {
        Self {
            legs_source: LegsSource::Default,
            legs: CompareLeg::CANONICAL
                .into_iter()
                .chain([CompareLeg::Tooling])
                .collect(),
            run_mutations: true,
            mutation_cap: 8,
            run_prove: true,
            run_fuzz: true,
            next_limit: 15,
            gate: false,
            paranoid: false,
            prune: false,
            prune_domain: None,
        }
    }
}

/// Zero-lies status for any scorecard row.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AxisStatus {
    /// Exact 100% (`passed == total`, every other bucket empty).
    Pass,
    /// Zero failures/uncovered, but explicit waivers exist (never hidden as pure green).
    PassWithWaivers,
    /// Row below 100% without failures (`gaps > 0` or `uncovered > 0`).
    Warn,
    /// Any hard failure (`failed > 0`) or strict row with `uncovered > 0`.
    Fail,
}

/// Exact, disjoint 5-bucket scorecard row.
///
/// Invariants:
/// - `total == passed + failed + gaps + waived + uncovered`
/// - `floor_pct_tenths` is strictly floored (`0..=1000`) and NEVER reaches `1000` (`100%`) unless
///   `passed == total` and every other bucket is empty.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AxisScore {
    /// Section grouping (`parity`, `coverage`, `hillclimb`, `proofs`, `review`).
    pub section: String,
    /// Machine-readable row key.
    pub key: String,
    /// Clear, unmistakable row headline.
    pub label: String,
    /// Whether ANY failure/incomplete is a hard soundness error.
    pub strict: bool,
    /// Exact passing count.
    pub passed: usize,
    /// Exact failing count.
    pub failed: usize,
    /// Exact count of cases at their declared `gap` (never folded into `passed`).
    #[serde(default)]
    pub gaps: usize,
    /// Exact explicitly waived count (never folded into `passed`).
    pub waived: usize,
    /// Exact uncovered / survived / unknown / unreviewed count.
    pub uncovered: usize,
    /// Exact total (`passed + failed + gaps + waived + uncovered`).
    pub total: usize,
    /// Strictly floored percentage in tenths (`0..=1000`, e.g. `3999/4000 -> 999` = `99.9%`).
    pub floor_pct_tenths: u16,
    /// Formatted strictly-floored percentage (`"99.9%"` or `"100%"`).
    pub pct_display: String,
    /// Exact remaining deficit (`total - passed`).
    pub remaining_gaps: usize,
    /// Zero-lies status.
    pub status: AxisStatus,
    /// Target tab ID in the HTML UI.
    pub drill_tab: String,
}

impl AxisScore {
    /// Construct a scorecard row enforcing exact disjoint accounting and floor-only percentages.
    ///
    /// The row starts with zero declared gaps; see [`Self::with_gaps`].
    #[must_use]
    #[expect(clippy::too_many_arguments, reason = "explicit disjoint bucket constructor")]
    pub fn build(
        section: impl Into<String>,
        key: impl Into<String>,
        label: impl Into<String>,
        strict: bool,
        passed: usize,
        failed: usize,
        waived: usize,
        uncovered: usize,
        drill_tab: impl Into<String>,
    ) -> Self {
        Self {
            section: section.into(),
            key: key.into(),
            label: label.into(),
            strict,
            passed,
            failed,
            gaps: 0,
            waived,
            uncovered,
            total: 0,
            floor_pct_tenths: 0,
            pct_display: String::new(),
            remaining_gaps: 0,
            status: AxisStatus::Pass,
            drill_tab: drill_tab.into(),
        }
        .with_gaps(0)
    }

    /// Sets the declared-gap bucket and recomputes the total, percentage, and status.
    #[must_use]
    pub fn with_gaps(mut self, gaps: usize) -> Self {
        self.gaps = gaps;
        self.total = self.passed + self.failed + gaps + self.waived + self.uncovered;
        self.remaining_gaps = self.total - self.passed;
        self.floor_pct_tenths = compute_floor_pct_tenths(self.passed, self.total);
        self.pct_display = format_floor_pct(self.floor_pct_tenths);
        self.status = if self.failed > 0 || (self.strict && self.uncovered > 0) {
            AxisStatus::Fail
        } else if gaps > 0 || self.uncovered > 0 {
            AxisStatus::Warn
        } else if self.waived > 0 {
            AxisStatus::PassWithWaivers
        } else {
            AxisStatus::Pass
        };
        self
    }
}

/// Strictly floored percentage in tenths (`0..=1000`).
/// Guarantees `passed < total` NEVER rounds up to `1000` (`100%`)!
#[must_use]
pub fn compute_floor_pct_tenths(passed: usize, total: usize) -> u16 {
    if total == 0 || passed >= total {
        return 1000;
    }
    let raw = ((passed as u128).saturating_mul(1000)) / (total as u128);
    let capped = raw.min(999);
    u16::try_from(capped).unwrap_or(999)
}

/// Render a tenths-of-a-percent value cleanly (`1000 -> "100%"`, `999 -> "99.9%"`).
#[must_use]
pub fn format_floor_pct(tenths: u16) -> String {
    if tenths >= 1000 {
        "100%".to_owned()
    } else {
        format!("{}.{}%", tenths / 10, tenths % 10)
    }
}

/// Execution status independent of the determination.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum LegRunStatus {
    /// Execution was attempted.
    #[default]
    Ran,
    /// Execution was skipped.
    NotRun(NotRunReason),
}

/// One canonical subject in the corpus scorecard.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LegHeader {
    /// Stable leg identifier.
    pub name: String,
    /// Execution status.
    pub run_status: LegRunStatus,
    /// Matching determinations.
    pub holds: usize,
    /// Cases in the comparison domain.
    pub domain: usize,
    /// Display reason when skipped.
    pub not_run_reason: Option<String>,
}

/// Status label of a law or case with a soundness fault.
pub(crate) const SOUNDNESS_FAULT: &str = "soundness-fault";

/// Independent determination for a single leg.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum LegCellStatus {
    /// Matching result.
    Agree,
    /// Matching parse or checker refusal.
    StaticRefusalAgree,
    /// Matching the outcome declared by the case's `gap` pin.
    Gap,
    /// Unexpected result.
    Disagree,
    /// Execution failed.
    Error,
    /// The leg or its reference contradicted what the checker established.
    SoundnessFault,
    /// Execution stopped before a result.
    Incomplete,
    /// Outside the leg's domain.
    NotApplicable,
    /// Skipped before execution.
    NotRun,
}

/// Projected output and evidence for one determination.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LegCell {
    /// Determination.
    pub status: LegCellStatus,
    /// Observed projected value, when available.
    pub output: Option<String>,
    /// Failure or skip explanation.
    pub detail: Option<String>,
}

impl LegCell {
    /// Preserve individual verdicts even when another leg fails the case.
    #[must_use]
    pub fn from_verdict(verdict: &LegVerdict, output: Option<String>) -> Self {
        use LegCellStatus as Status;
        let (status, detail) = match verdict {
            LegVerdict::Agree => (Status::Agree, None),
            LegVerdict::StaticRefusalAgree => (Status::StaticRefusalAgree, None),
            LegVerdict::GapAgree => (Status::Gap, None),
            LegVerdict::NotApplicable => (Status::NotApplicable, None),
            LegVerdict::NotRun { reason } => (Status::NotRun, Some(reason.to_string())),
            LegVerdict::Incomplete { reason } => (Status::Incomplete, Some(reason.clone())),
            LegVerdict::Error { message } => (Status::Error, Some(message.clone())),
            LegVerdict::SoundnessFault { reason } => {
                (Status::SoundnessFault, Some(format!("soundness fault: {reason}")))
            }
            LegVerdict::Disagree { expected, actual } => (
                Status::Disagree,
                Some(format!("expected {expected:?}, got {actual:?}")),
            ),
        };
        let output = match status {
            Status::Agree | Status::StaticRefusalAgree | Status::Gap | Status::Disagree => output,
            _ => None,
        };
        Self {
            status,
            output,
            detail,
        }
    }

    fn failed(&self) -> bool {
        matches!(
            self.status,
            LegCellStatus::Disagree
                | LegCellStatus::Error
                | LegCellStatus::SoundnessFault
                | LegCellStatus::Incomplete
        )
    }
}

/// Structured per-subject check row (canonical `terminology.toml` terms: `subject`, `projection`,
/// `domain`, and `determination` = `Holds` / `DoesNotHold` / `Inconclusive`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct SubjectRow {
    /// Backend identifier, absent for the oracle.
    pub leg: Option<String>,
    /// Whether the subject ran on the corpus.
    pub run_status: LegRunStatus,
    /// Subject name (`core-eval`, `native`, `symbolic`, `lean`, `tooling`, `wasmtime`, …).
    pub name: String,
    /// Subject kind (`specification` or `implementation`).
    pub kind: String,
    /// Active projection applied to this subject's results (e.g. `result (end)`, `WasmResult`).
    pub projection: String,
    /// Runtime cases in domain whose determination is `Holds`.
    pub runtime_holds: usize,
    /// Runtime cases in domain.
    pub runtime_domain: usize,
    /// Static refusal cases in domain whose determination is `Holds`.
    pub static_refusal_holds: usize,
    /// Static refusal cases in domain.
    pub static_refusal_domain: usize,
    /// Cases whose determination is `DoesNotHold` (disagreement or error).
    pub does_not_hold: usize,
    /// Cases on which the subject agrees with the declared `gap`.
    #[serde(default)]
    pub gaps: usize,
    /// Cases with an active `[[waiver]]`.
    pub waived: usize,
    /// Cases whose determination is `Inconclusive`.
    pub inconclusive: usize,
    /// Cases outside this subject's projection `domain`.
    pub outside_domain: usize,
    /// Structured inconclusive blocker reasons -> count.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub blockers: BTreeMap<String, usize>,
}

/// Dynamic rule/step execution obligation hit record from `core_eval`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuleCoverageRow {
    /// Case ID (or spec name) declaring the rule/step.
    pub scope: String,
    /// Fully-qualified rule/step name (`Machine::rule` or `Compose::step`).
    pub rule: String,
    /// Number of times this obligation fired dynamically during execution (`0` = unreached!).
    pub hits: usize,
}

/// Reconciled status of a declared `[[obligation]]` from `FLOW.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObligationRow {
    /// Obligation ID.
    pub id: String,
    /// Category from `FLOW.toml`.
    pub category: String,
    /// Description from `FLOW.toml`.
    pub description: String,
    /// Whether every criterion (cases / refusals / rules) is reached.
    pub reached: bool,
    /// Exact witnesses reaching this obligation (display strings).
    pub matched: Vec<String>,
    /// Exact missing items when `reached == false`.
    pub missing: Vec<String>,
    /// Cases and reasons of the soundness faults of the `query` of this obligation.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub soundness_faults: Vec<String>,
    /// Structured corpus witness case IDs (populated directly during evaluation so
    /// `Obligation × Leg` never string-parses formatted display strings!).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_cases: Vec<String>,
    /// True when corpus minimization must pin every witness case individually (e.g. conjunctive
    /// `query` with explicit `cases = [...]` or `min_hits >= 2`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub pin_all_witnesses: bool,
    /// Optional tool or campaign identifier that discovered this obligation (e.g. `"kayo fuzz"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub found_by: Option<String>,
    /// Optional rationale explaining why this obligation exists so future edits preserve it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rationale: Option<String>,
}

/// One graded entry from a sibling `MUTATIONS.toml` catalog.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CuratedMutationRow {
    /// Mutation identifier from `MUTATIONS.toml`.
    pub id: String,
    /// Human-readable description of the semantic misunderstanding.
    #[serde(default)]
    pub description: String,
    /// `killed`, `survived`, `static_refused`, `soundness-fault`, `incomplete`, `error`, or
    /// `not_run`.
    pub status: String,
    /// Whether the observed result matched expectation.
    pub holds: bool,
    /// First corpus case that killed the mutant (when killed).
    pub killer_case: Option<String>,
    /// All corpus cases known to kill the mutant (from the in-cone kill matrix).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub killer_cases: Vec<String>,
    /// `true` iff every in-cone candidate vector was evaluated for this mutant.
    #[serde(default)]
    pub kill_matrix_complete: bool,
    /// Case and reason of the soundness fault of the mutant.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub soundness_fault: Option<String>,
}

/// Summary of an optional sibling curated `MUTATIONS.toml` catalog.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CuratedMutationSummary {
    /// Path to `MUTATIONS.toml`.
    pub path: String,
    /// Total catalog entries parsed.
    pub total: usize,
    /// Entries killed (when executed by flow mutation runner).
    pub killed: usize,
    /// Entries survived (when executed).
    pub survived: Vec<String>,
    /// Per-entry graded outcomes (when executed).
    #[serde(default)]
    pub entries: Vec<CuratedMutationRow>,
    /// Whether this catalog was executed vs inventory-only (e.g. K-syntax catalog).
    pub executed: bool,
}

/// Structured coverage report (projection from corpus to obligations reached).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecCoverageReport {
    /// Dynamic `Machine::rule` / spec function execution obligations from `core_eval`.
    pub rules: Vec<RuleCoverageRow>,
    /// Dynamic per-production `grammar` coverage from `core_eval` (`grammar::G::Nt -> ...`).
    #[serde(default)]
    pub grammar_productions: Vec<RuleCoverageRow>,
    /// Declared `[[obligation]]` entries reconciled from `FLOW.toml`.
    pub obligations: Vec<ObligationRow>,
    /// Static refusal codes observed across the corpus (`code -> case IDs`).
    pub static_refusal_codes: BTreeMap<String, Vec<String>>,
    /// Runtime refusal codes observed across the corpus (`code -> case IDs`).
    pub runtime_refusal_codes: BTreeMap<String, Vec<String>>,
    /// Dense depth-1 + depth-2 semantic coverage summary (also feeds coverage-guided fuzzing).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rich: Option<Box<crate::lang::coverage::RichCaseCoverage>>,
    /// Reconciled unified `[[waiver]]` rows (single-item + hub-scoped).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub waivers: Vec<patterns::WaiverAuditRow>,
    /// `Obligation × Leg` differential coverage parity matrix.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub obligation_leg_matrix: Vec<patterns::ObligationLegRow>,
    /// Differential blind spots: obligations covered on `core-eval` with 0 `Agree` hits on another active leg.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub obligation_leg_blind_spots: Vec<patterns::ObligationLegBlindSpot>,
    /// Zero-cost greedy set-cover corpus minimization & sole-witness attribution.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub corpus_minimization: Option<patterns::CorpusMinimizationSummary>,
    /// Uncovered semantic obligations from the active `[coverage]` universe (neither hit, proved dead, nor waived).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub uncovered_semantic: Vec<String>,
    /// Unhit function branches formally proved unreachable (`unsat`) by Z3.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proved_dead_branches: Vec<String>,
}

pub use crate::lang::prove::{ProofLawRow, ProofLeanRow};

/// Single Z3 rule-overlap check row.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofOverlapRow {
    /// Case ID or spec name.
    pub case_id: String,
    /// Machine name.
    pub machine: String,
    /// Rule pair (`rule_a vs rule_b`).
    pub pair: String,
    /// Status (`disjoint`, `overlapping`, `unknown`).
    pub status: String,
    /// Optional counterexample witness.
    pub detail: String,
}

/// Single Z3 checked-arithmetic bounds warning row.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofBoundsRow {
    /// Case ID or spec name.
    pub case_id: String,
    /// Rule or function location.
    pub location: String,
    /// Checked operation (`U64::Add`, etc.).
    pub op: String,
    /// Concrete Z3 counterexample model triggering overflow/underflow.
    pub counterexample: String,
}

/// Evidence and informational benchmark timings for a sibling Lean proof package.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanProofPackageAudit {
    /// Package directory.
    pub path: String,
    /// Handwritten theorems recorded in informational `BENCHMARK.toml` (not verification evidence).
    pub theorems: Option<usize>,
    /// Exported package theorems verified live by `lake check` / `leanexport`.
    pub verified_theorems: Option<usize>,
    /// Whether live `lake check` / `lake comparator` passed.
    pub audit_passed: Option<bool>,
    /// Sorted package theorem names, verified only when the kernel audit passed.
    #[serde(default)]
    pub theorem_names: Vec<String>,
    /// Exact diagnostic from a failed package audit.
    #[serde(default)]
    pub audit_detail: Option<String>,
    /// Whether `lake check` executed inside its `bwrap` sandbox.
    pub sandboxed: Option<bool>,
    /// Live axiom dependencies reported by `lake check`.
    pub axioms: Vec<String>,
    /// Informational warm build duration from `BENCHMARK.toml` (not verification evidence).
    pub warm_ms: Option<u64>,
}

/// Complete formal proof obligations breakdown across Z3, Lean 4, and Grammar Unambiguity.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofAuditSummary {
    /// Specifications with a completed live solver report.
    #[serde(default)]
    pub checked_specs: std::collections::BTreeSet<String>,
    /// Required Lean version.
    pub lean_pinned: String,
    /// Installed Lean version.
    pub lean_detected: Option<String>,
    /// Lean selection and availability for the corpus.
    pub lean_status: LegRunStatus,
    /// Unresolved SMT obligations.
    pub lean_pending_laws: Vec<String>,
    /// Executable pre-proof diagnostics keyed by case and law.
    #[serde(default)]
    pub lean_checks: BTreeMap<String, super::backend::lean::obligations::Check>,
    /// Package measurements, independent of live checks.
    pub lean_proof_package: Option<LeanProofPackageAudit>,
    /// Whether live `z3` binary was available.
    pub z3_available: bool,
    /// Total explicit `law` obligations checked.
    pub laws_total: usize,
    /// Laws proved valid.
    pub laws_proved: usize,
    /// Laws refuted with counterexamples (hard soundness failure!).
    pub laws_refuted: usize,
    /// Laws returning `unknown` / inconclusive.
    pub laws_unknown: usize,
    /// Laws whose prover invocation failed (inconclusive, never counted as refuted).
    #[serde(default)]
    pub laws_tool_error: usize,
    /// Per-law details.
    pub laws: Vec<ProofLawRow>,
    /// Rule pairs proved disjoint by Z3.
    pub overlaps_disjoint: usize,
    /// Rule pairs with concrete Z3 overlap witness.
    pub overlaps_found: usize,
    /// Rule pairs returning Z3 `unknown`.
    pub overlaps_unknown: usize,
    /// Per-overlap-pair details.
    pub overlaps: Vec<ProofOverlapRow>,
    /// Automatically emitted mapping and machine theorems.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lean_theorems: Vec<ProofLeanRow>,
    /// Grammar class & unambiguity checks (`LL(1)`, `LR(1)`, bounded ambiguity witness).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub grammars: Vec<GrammarProofRow>,
    /// Checked arithmetic sites proven overflow-free by Z3.
    pub bounds_safe: usize,
    /// Checked arithmetic sites with reachable overflow/underflow counterexamples.
    pub bounds_warnings: Vec<ProofBoundsRow>,
}

/// Priority severity for deficit-first [`GapItem`] entries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum GapSeverity {
    /// Hard soundness failure (disagreement, error, refuted law, property failure, stale waiver).
    Soundness,
    /// Case still at its declared `gap`.
    Gap,
    /// Unproved / unknown law, rule overlap, or arithmetic bounds warning.
    Proof,
    /// Surviving semantic mutant.
    Mutation,
    /// Uncovered rule/step or unsatisfied declared obligation.
    Coverage,
    /// Advisory flow hygiene reminder (missing `MUTATIONS.toml`, `[[obligation]]`, or `grammar_class`).
    Hygiene,
    /// Pending human sign-off (`New` or `Changed` in `REVIEW.toml`).
    Review,
}

/// Single prioritized actionable gap emitted in `--next` and the HTML gaps table.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GapItem {
    /// Priority severity.
    pub severity: GapSeverity,
    /// Scorecard row key (`parity`, `rule-coverage`, `requirements`, `mutations`, `laws`, `review`, …).
    pub axis: String,
    /// Case ID, mutant ID, law name, rule name, or requirement ID.
    pub id: String,
    /// Relative source path, if applicable.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    /// Short factual description of the gap.
    pub summary: String,
    /// Concrete next action for an agent or human reviewer.
    pub action: String,
}

/// Per-case combined audit entry (parity + mutations + dynamic rule hits + review + inline diff).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseAuditEntry {
    /// Corpus case ID.
    pub id: String,
    /// Relative path to the case file.
    pub path: String,
    /// Group key (from `AUDIT.toml` `[[group]]` or parent folder name).
    pub group_key: String,
    /// Group display label.
    pub group_label: String,
    /// First-line comment summary extracted from the file.
    pub description: String,
    /// Canonical outcome kind (`finished`, `refused:<code>`, `error`), or a manifest pin label
    /// (`gap`, `waived`, `xpass`) read through [`Self::determination_kind`].
    pub outcome_kind: String,
    /// Canonical verified result or refusal string.
    pub outcome_summary: String,
    /// Per-comparator verdicts (`comparator_name -> verdict`).
    pub legs: BTreeMap<String, LegCell>,
    /// Whether every applicable comparator agreed with zero failures/incomplete.
    pub parity_ok: bool,
    /// Mutants killed specifically by this case.
    pub mutants_killed: Vec<String>,
    /// Mutants that survived on this case.
    pub mutants_survived: Vec<String>,
    /// Dynamic rules fired during this case (`Machine::rule` -> hits).
    pub rule_hits: BTreeMap<String, usize>,
    /// Review reconciliation against `REVIEW.toml` (BLAKE3, status, inline diff).
    pub review: CaseReviewInfo,
    /// Full source code of the case.
    pub source: String,
}

/// Mutually exclusive determination of one corpus case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CaseKind {
    /// Parity holds and no non-oracle leg ran.
    Skipped,
    /// Parity fails with at least one `Error`/`Disagree` leg, or with no `Incomplete` leg.
    Failed,
    /// Parity fails only through `Incomplete` legs.
    Incomplete,
    /// Parity is accepted through an explicit manifest waiver.
    Waived,
    /// Every leg agrees on the declared `gap`.
    Gap,
    /// The case matches its expectation although `gap` or `waive` declares that it does not.
    XPass,
    /// Parity holds and at least one non-oracle leg ran.
    Holds,
}

impl CaseKind {
    /// The `outcome_kind` label of a manifest pin.
    pub(super) const fn pin_label(self) -> Option<&'static str> {
        match self {
            Self::Gap => Some("gap"),
            Self::Waived => Some("waived"),
            Self::XPass => Some("xpass"),
            Self::Skipped | Self::Failed | Self::Incomplete | Self::Holds => None,
        }
    }
}

impl CaseAuditEntry {
    /// The manifest pin recorded in `outcome_kind`, independent of later leg failures.
    pub(super) fn pin_kind(&self) -> Option<CaseKind> {
        [CaseKind::Gap, CaseKind::Waived, CaseKind::XPass]
            .into_iter()
            .find(|kind| kind.pin_label() == Some(self.outcome_kind.as_str()))
    }

    /// The disjoint determination of this case.
    #[must_use]
    pub fn determination_kind(&self) -> CaseKind {
        let pin = self.pin_kind();
        if self.parity_ok {
            return pin.unwrap_or_else(|| {
                let ran = self.legs.iter().any(|(name, cell)| {
                    !name.starts_with("oracle:")
                        && !matches!(
                            cell.status,
                            LegCellStatus::NotRun | LegCellStatus::NotApplicable
                        )
                });
                if ran { CaseKind::Holds } else { CaseKind::Skipped }
            });
        }
        let has = |of: fn(LegCellStatus) -> bool| self.legs.values().any(|l| of(l.status));
        if has(|s| {
            matches!(
                s,
                LegCellStatus::Error | LegCellStatus::Disagree | LegCellStatus::SoundnessFault
            )
        }) {
            CaseKind::Failed
        } else if has(|s| s == LegCellStatus::Incomplete) {
            CaseKind::Incomplete
        } else if pin == Some(CaseKind::XPass) {
            CaseKind::XPass
        } else {
            CaseKind::Failed
        }
    }

    /// Whether this case may earn coverage, obligation, refusal, mutation, or property credit.
    #[must_use]
    pub fn is_credit_eligible(&self) -> bool {
        self.parity_ok && matches!(self.determination_kind(), CaseKind::Holds)
    }
}

/// Summary of native content-addressing transform & witness invariants.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TransformAuditSummary {
    /// Total World-1 declarations hashed into `CoreDigestTable`.
    pub world1_decls_hashed: usize,
    /// Number of per-case `CaseDepSet` witnesses recorded for conic mutation filtering.
    pub case_depsets_recorded: usize,
    /// Number of built-in digest/blast-radius invariant checks that passed.
    pub checks_passed: usize,
    /// Total built-in digest/blast-radius invariant checks executed.
    pub checks_total: usize,
    /// Explicit failure details when any invariant check fails.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub failures: Vec<String>,
}

/// Main-thread phase times sum to `total_ms`. Concurrent worker time overlaps these phases.
#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct PhaseTimingsMs {
    /// Flow legs, object comparisons, transforms, setup and reporting.
    pub flow_ms: u64,
    /// Coverage collection, obligations and witness analysis. Joint Native execution belongs to flow.
    pub coverage_ms: u64,
    /// Curated mutation catalog.
    pub curated_mutations_ms: u64,
    /// Automatic mutations.
    pub auto_mutations_ms: u64,
    /// Generated differential fuzzing.
    pub fuzz_ms: u64,
    /// Main-thread proof work, including residual wait and post-checks after concurrent execution.
    pub proofs_ms: u64,
    /// Elapsed time inside the concurrent Lean audit worker, zero when absent.
    /// This overlaps the main-thread phases and must be excluded from their sum.
    pub proof_worker_ms: u64,
    /// Formatter projections, patterns and lint checks.
    pub fmt_ms: u64,
    /// Elapsed audit time including setup and finalization.
    pub total_ms: u64,
}

struct PhaseClock {
    start: std::time::Instant,
    times: PhaseTimingsMs,
}

impl PhaseClock {
    fn new() -> Self {
        Self {
            start: std::time::Instant::now(),
            times: PhaseTimingsMs::default(),
        }
    }

    fn record_proof_worker(&mut self, elapsed: std::time::Duration) {
        self.times.proof_worker_ms = u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX);
    }

    fn record(&mut self, phase: impl FnOnce(&mut PhaseTimingsMs) -> &mut u64) {
        let elapsed = u64::try_from(self.start.elapsed().as_millis()).unwrap_or(u64::MAX);
        let delta = elapsed - self.times.total_ms;
        *phase(&mut self.times) += delta;
        self.times.total_ms = elapsed;
    }
}

/// Complete zero-lies audit report for any Kayo `FLOW.toml` or `.kayo` specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditReport {
    /// Wall-clock attribution for this invocation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub phase_timings_ms: Option<Box<PhaseTimingsMs>>,
    /// Effective execution plan resolved once for this invocation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub plan: Option<Box<EffectiveExecutionPlan>>,
    /// Corpus execution summary in canonical order.
    pub canonical_legs: Vec<LegHeader>,
    /// Verified outcomes recovered from CAS.
    #[serde(default)]
    pub cache_hits: usize,
    /// Outcome computations requiring backend execution.
    #[serde(default)]
    pub cache_misses: usize,
    /// Display title (from `[audit]` in `FLOW.toml` or target path).
    pub title: String,
    /// Target flow manifest or specification path.
    pub target: String,
    /// Path to sibling `REVIEW.toml` sign-off ledger.
    pub review_ledger_path: String,
    /// Active projection label(s) declared by the flow.
    pub projection_label: String,
    /// Audit mode (`kayo-corpus` or `external-driver`).
    pub mode: String,
    /// Current git HEAD short SHA, if inside a git repository.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub git_head: Option<String>,
    /// Hard soundness flag (`true` iff zero `DoesNotHold` checks, zero refuted laws, zero
    /// property failures, zero mutant check divergences, zero stale waivers).
    pub soundness_ok: bool,
    /// Explicit soundness failure messages (empty when `soundness_ok`).
    pub soundness_failures: Vec<String>,
    /// Whether all gate requirements passed.
    pub gate_ok: bool,
    /// Gate failure messages (empty when `gate_ok`).
    pub gate_failures: Vec<String>,
    /// Structured per-subject check table (`specification` + `implementation`s under active `projection`).
    pub subjects: Vec<SubjectRow>,
    /// Disjoint scorecard rows grouped by section (`checks`, `coverage`, `mutations`, `proofs`, `signoff`).
    pub axes: Vec<AxisScore>,
    /// Prioritized remaining gaps (powering `--next`).
    pub gaps: Vec<GapItem>,
    /// Dynamic rule/step obligations, declared `[[obligation]]` entries, and observed refusals.
    pub coverage: SpecCoverageReport,
    /// Surface AST + Core-IR semantic mutation report (kills measure corpus strength).
    pub mutations: Box<MutationKillReport>,
    /// Optional sibling curated `MUTATIONS.toml` catalog summary.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub curated_mutations: Option<CuratedMutationSummary>,
    /// User-declared metamorphic `[[property]]` determinations from `FLOW.toml`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub properties: Vec<FlowPropertyResult>,
    /// Domain-scoped cross-projection `[[check]]` results from `hillclimb.toml`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub checks: Vec<crate::lang::flow::CrossProjectionCheckResult>,
    /// Gated assertions and advisory measurements on the sealed specification.
    #[serde(default)]
    pub spec_properties: Vec<SpecProperty>,
    /// Live Z3 proofs (laws, rule disjointness, arithmetic bounds).
    pub proofs: ProofAuditSummary,
    /// All corpus cases with per-case determinations, kills, rule hits, sign-offs, and diffs.
    pub cases: Vec<CaseAuditEntry>,
    /// Case IDs present in `REVIEW.toml` that no longer exist in the active corpus.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub orphan_review_ids: Vec<String>,
    /// Native content-addressing transform and witness invariant summary.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub transforms: Option<TransformAuditSummary>,
    /// Grammar-driven cross-leg parity summary (`GrammarGenParityAxis`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub grammar_fuzz: Option<Box<GrammarFuzzSummary>>,
    /// Systematic 5-axis formatter & lint completeness report (`FMT-2`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fmt_completeness: Option<Box<FmtCompletenessSummary>>,
    /// Corpus-pruning report requested by [`AuditOptions::prune`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prune: Option<Box<CorpusPruneReport>>,
    /// In-process refinement adequacy (`Q0`–`Q6`) when the specification declares `refinement`s.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub refinement_adequacy: Vec<connected::RefinementAdequacyRow>,
    /// Crash checks of every `refinement` with a `crash` clause.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crash_dst: Option<Box<connected::CrashDstAuditSummary>>,
    /// Read-only CAS freshness attestations for applicable/gated exploratory campaigns.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub campaigns: Vec<crate::lang::campaign::CampaignFreshnessRow>,
}

impl AuditReport {
    /// Projects this hillclimb/audit report into the unified fail-closed
    /// [`kayo_verify::VerifyLedger`].
    #[must_use]
    pub fn verify_ledger(&self) -> kayo_verify::VerifyLedger {
        let mut obligations = vec![
            kayo_verify::ObligationOutcome {
                name: "soundness".to_owned(),
                determination: if self.soundness_ok {
                    kayo_verify::Determination::Holds
                } else {
                    kayo_verify::Determination::DoesNotHold
                },
                detail: (!self.soundness_failures.is_empty())
                    .then(|| self.soundness_failures.join("; ")),
            },
            kayo_verify::ObligationOutcome {
                name: "gate".to_owned(),
                determination: if self.gate_ok {
                    kayo_verify::Determination::Holds
                } else {
                    kayo_verify::Determination::DoesNotHold
                },
                detail: (!self.gate_failures.is_empty()).then(|| self.gate_failures.join("; ")),
            },
        ];
        for c in &self.cases {
            if !c.parity_ok {
                obligations.push(kayo_verify::ObligationOutcome {
                    name: format!("case:{}", c.id),
                    determination: kayo_verify::Determination::DoesNotHold,
                    detail: Some(c.outcome_summary.clone()),
                });
            }
        }
        kayo_verify::VerifyLedger::from_obligations("kayo-lang-audit", obligations, 0)
    }

    /// Returns the unified fail-closed [`kayo_verify::Determination`] for this audit report.
    #[must_use]
    pub fn determination(&self) -> kayo_verify::Determination {
        self.verify_ledger().determination
    }
}

/// Systematic 5-axis formatter & lint completeness summary (`FMT-2`), derived uniformly from
/// either `kayo-lang`'s exhaustive CST registries or any user DSL's `CoreGrammar` + `LR(1)` table.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FmtCompletenessSummary {
    /// Active formatter target (`"kayo-dsl-fmt"` or `"grammar:<Name>"`).
    pub mode: String,
    /// Count of dirty-to-clean corpus cases (`input != formatted`).
    pub dirty_transform_cases: usize,
    /// Axis 1: Constructs / productions covered by dirty-to-clean transforms.
    pub constructs_hit: usize,
    /// Axis 1 denominator.
    pub constructs_total: usize,
    /// Uncovered construct / production names.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_constructs: Vec<String>,
    /// Axis 2: Layout slots / `format { ... }` directives covered.
    pub slots_hit: usize,
    /// Axis 2 denominator.
    pub slots_total: usize,
    /// Uncovered layout slot / directive names.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_slots: Vec<String>,
    /// Axis 3: Token-boundary spacing pairs covered.
    pub pairs_hit: usize,
    /// Axis 3 denominator.
    pub pairs_total: usize,
    /// Uncovered token-boundary spacing pairs.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_pairs: Vec<String>,
    /// Axis 4: Lint rules with BOTH positive trigger and negative anti-false-positive exemption.
    pub lint_checks_passed: usize,
    /// Axis 4 denominator (`2 * LintRule::ALL.len()`).
    pub lint_checks_total: usize,
    /// Missing positive or negative lint checks.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_lint_checks: Vec<String>,
    /// Axis 5: Deliberate formatter mutants killed by the `fmt` corpus + CST oracle.
    pub mutants_killed: usize,
    /// Axis 5 denominator.
    pub mutants_total: usize,
    /// Surviving formatter mutant IDs.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub survived_mutants: Vec<String>,
    /// 2D Axis 6: Roslyn/Biome trivia shapes exercised (`FmtTriviaShape::ALL`).
    #[serde(default)]
    pub trivia_shapes_hit: usize,
    /// 2D Axis 6 denominator.
    #[serde(default)]
    pub trivia_shapes_total: usize,
    /// Uncovered trivia shape names.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_trivia_shapes: Vec<String>,
    /// 2D Axis 7: Applicable `(FmtDirectiveKind, FmtTriviaShape)` 2D cells exercised.
    #[serde(default)]
    pub directive_trivia_hit: usize,
    /// 2D Axis 7 denominator.
    #[serde(default)]
    pub directive_trivia_total: usize,
    /// Uncovered `fmt_2d::<dir>::<shape>` cells.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_directive_trivia: Vec<String>,
    /// 2D Axis 8: Positive resolved `LR(1)` precedence/associativity conflict cells hit.
    #[serde(default)]
    pub lr_conflicts_hit: usize,
    /// 2D Axis 8 denominator.
    #[serde(default)]
    pub lr_conflicts_total: usize,
    /// Uncovered positive resolved `LR(1)` conflict keys.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_lr_conflicts: Vec<String>,
    /// LALR(1) BFS shortest token-sequence skeletons (`<prefix> · <lookahead>`) for uncovered conflicts.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub lr_conflict_skeletons: BTreeMap<String, String>,
    /// 2D Axis 9: Formable multi-character token merge hazards exercised.
    #[serde(default)]
    pub merge_hazards_hit: usize,
    /// 2D Axis 9 denominator.
    #[serde(default)]
    pub merge_hazards_total: usize,
    /// Uncovered merge hazard tokens.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_merge_hazards: Vec<String>,
    /// Axis 10: Universal metamorphic formatter operators passed.
    #[serde(default)]
    pub metamorphic_passed: usize,
    /// Axis 10 denominator (5 universal operators).
    #[serde(default)]
    pub metamorphic_total: usize,
    /// Failing metamorphic operator diagnostics.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub metamorphic_failures: Vec<String>,
    /// Inconclusive metamorphic operator diagnostics (0 probes evaluated).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub metamorphic_inconclusive: Vec<String>,
}

/// Run a complete zero-lies hillclimb check on any `hillclimb.toml`, `FLOW.toml`, project
/// directory, or `.kayo` specification.
///
/// # Errors
/// Returns [`LangError`] if the manifest, `REVIEW.toml`, or corpus files fail to load.
pub fn run_audit(target: &Path, opts: &AuditOptions) -> Result<AuditReport, LangError> {
    run_audit_with_objects(target, opts, &ObjectOptions::default())
}

/// Run hillclimb with explicit object comparisons and shared caching.
///
/// # Errors
/// Propagates input, backend and cache errors.
#[expect(
    clippy::large_stack_frames,
    reason = "top-level audit dispatch constructs AuditReport from external or corpus audit"
)]
pub fn run_audit_with_objects(
    target: &Path,
    opts: &AuditOptions,
    objects: &ObjectOptions<'_>,
) -> Result<AuditReport, LangError> {
    let mut clock = PhaseClock::new();
    let resolved = resolve_hillclimb_manifest(target);
    let target = resolved.as_path();
    let ledger_path = review_ledger_path(target);
    let ledger = Box::new(load_review_ledger(&ledger_path)?);
    let repo_root = find_git_root(target);
    let git_head = git_rev_short("HEAD", repo_root.as_deref());
    let curated = inspect_sibling_mutations_toml(target, repo_root.as_deref());

    let mut report = if is_kayo_flow_manifest(target)? {
        run_external_driver_audit(
            target,
            &ledger_path,
            &mut clock,
            &ledger,
            curated,
            repo_root.as_deref(),
            git_head,
            opts,
            objects,
        )?
    } else {
        let flow_meta = Box::new(load_flow_audit_metadata(target)?);
        run_kayo_corpus_audit(
            target,
            &ledger_path,
            &mut clock,
            &ledger,
            &flow_meta,
            curated,
            repo_root.as_deref(),
            git_head,
            opts,
            objects.cache,
        )?
    };
    let active_ids: std::collections::BTreeSet<String> =
        report.cases.iter().map(|c| c.id.clone()).collect();
    let orphans = ledger.orphan_ids(&active_ids);
    for orphan in &orphans {
        report.gaps.push(GapItem {
            severity: GapSeverity::Review,
            axis: "review".to_owned(),
            id: orphan.clone(),
            file: Some(report.review_ledger_path.clone()),
            summary: format!("Orphaned REVIEW.toml entry `{orphan}` not present in manifest"),
            action: format!("Remove stale entry `{orphan}` from REVIEW.toml"),
        });
    }
    report.orphan_review_ids = orphans;
    clock.record(|t| &mut t.flow_ms);
    report.phase_timings_ms = Some(Box::new(clock.times));
    Ok(report)
}

/// Parse `[hillclimb]`, `[[obligation]]`, `[[group]]`, `[[projection]]`, and `[[property]]`
/// metadata from a `hillclimb.toml` (or `FLOW.toml`) manifest.
///
/// # Errors
///
/// Returns [`LangError::Io`] if the file cannot be read or contains malformed TOML.
pub fn load_flow_audit_metadata(target: &Path) -> Result<FlowAuditMetadata, LangError> {
    if target.extension().and_then(|s| s.to_str()) != Some("toml") {
        return Ok(FlowAuditMetadata::default());
    }
    let text = std::fs::read_to_string(target).map_err(|e| LangError::Io {
        context: format!("read {}", target.display()),
        detail: e.to_string(),
    })?;
    parse_flow_audit_metadata(&text, &target.display().to_string())
}

/// Parses the audit sections of a manifest whose origin is `context`.
pub(crate) fn parse_flow_audit_metadata(
    text: &str,
    context: &str,
) -> Result<FlowAuditMetadata, LangError> {
    toml::from_str(text).map_err(|e| LangError::Io {
        context: format!("parse audit metadata in {context}"),
        detail: e.to_string(),
    })
}

pub(super) fn format_projection_label(meta: &FlowAuditMetadata, fallback: &str) -> String {
    if meta.projection.is_empty() {
        return fallback.to_owned();
    }
    meta.projection
        .iter()
        .map(|p| {
            if p.kind.is_empty() {
                p.name.clone()
            } else {
                format!("{} ({})", p.name, p.kind)
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn inspect_sibling_mutations_toml(
    target: &Path,
    repo_root: Option<&Path>,
) -> Option<CuratedMutationSummary> {
    let mut_path = find_sibling_mutations_toml(target)?;
    let text = std::fs::read_to_string(&mut_path).ok()?;
    let total = text
        .lines()
        .filter(|l| l.trim() == "[[mutation]]")
        .count();
    if total == 0 {
        return None;
    }
    Some(CuratedMutationSummary {
        path: rel_display(&mut_path, repo_root),
        total,
        killed: 0,
        survived: Vec::new(),
        entries: Vec::new(),
        executed: false,
    })
}

/// Render compact, zero-fluff agent-first `--next` worklist text.
#[must_use]
pub fn render_next_text(report: &AuditReport, limit: usize) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "kayo hillclimb ({}) — soundness={} | gate={} | gaps={}",
        report.target,
        if report.soundness_ok { "OK" } else { "FAIL" },
        if report.gate_ok { "PASS" } else { "FAIL" },
        report.gaps.len()
    );
    for a in &report.axes {
        let tag = match a.status {
            AxisStatus::Pass => "PASS",
            AxisStatus::PassWithWaivers => "WAIV",
            AxisStatus::Warn => "WARN",
            AxisStatus::Fail => "FAIL",
        };
        let mut extras = Vec::new();
        if a.failed > 0 {
            extras.push(format!("{} failed", a.failed));
        }
        if a.gaps > 0 {
            extras.push(format!("{} declared gaps", a.gaps));
        }
        if a.waived > 0 {
            extras.push(format!("{} waived", a.waived));
        }
        if a.uncovered > 0 {
            extras.push(format!("{} remaining", a.uncovered));
        }
        let extra_str = if extras.is_empty() {
            String::new()
        } else {
            format!("  ({})", extras.join(", "))
        };
        let _ = writeln!(
            out,
            "  [{tag}] {:<36} {:>4}/{:<4} {:>5}{extra_str}",
            a.label, a.passed, a.total, a.pct_display
        );
    }
    if report.gaps.is_empty() {
        out.push_str("\nNo remaining gaps.\n");
        return out;
    }
    let shown = report.gaps.len().min(limit);
    let _ = writeln!(
        out,
        "\nNext {shown} of {} gap(s) (severity order):",
        report.gaps.len()
    );
    for (idx, g) in report.gaps.iter().take(shown).enumerate() {
        let sev = match g.severity {
            GapSeverity::Soundness => "SOUNDNESS",
            GapSeverity::Gap => "GAP",
            GapSeverity::Proof => "PROOF",
            GapSeverity::Mutation => "MUTATION",
            GapSeverity::Coverage => "COVERAGE",
            GapSeverity::Hygiene => "HYGIENE",
            GapSeverity::Review => "REVIEW",
        };
        let _ = writeln!(
            out,
            "  {:>2}. [{sev}] ({}) {} — {}\n      -> {}",
            idx + 1,
            g.axis,
            g.id,
            g.summary,
            g.action
        );
    }
    out
}

/// Render human-readable terminal scoreboard summary.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "formats all scoreboard sections (fmt-2d, coverage, mutations, dominators, proofs, gate) sequentially"
)]
pub fn render_summary_text(report: &AuditReport) -> String {
    let mut out = render_next_text(report, 10);
    if let Some(fc) = &report.fmt_completeness {
        let total_2d = fc.trivia_shapes_total
            + fc.directive_trivia_total
            + fc.lr_conflicts_total
            + fc.merge_hazards_total;
        if total_2d > 0 {
            let _ = writeln!(
                out,
                "\nFormatter 2D ({}): trivia={}/{} | dir×trivia={}/{} | lr-conflicts={}/{} | hazards={}/{} | metamorphic={}/{}",
                fc.mode,
                fc.trivia_shapes_hit,
                fc.trivia_shapes_total,
                fc.directive_trivia_hit,
                fc.directive_trivia_total,
                fc.lr_conflicts_hit,
                fc.lr_conflicts_total,
                fc.merge_hazards_hit,
                fc.merge_hazards_total,
                fc.metamorphic_passed,
                fc.metamorphic_total,
            );
        }
    }
    if !report.campaigns.is_empty() {
        let parts: Vec<String> = report
            .campaigns
            .iter()
            .map(|c| {
                let tag = match c.freshness {
                    crate::lang::campaign::CampaignFreshness::Fresh => match c
                        .receipt
                        .as_ref()
                        .map(|r| &r.status)
                    {
                        Some(crate::lang::campaign::CampaignStatus::Clean) => "fresh:clean",
                        Some(crate::lang::campaign::CampaignStatus::Findings { .. }) => {
                            "fresh:findings"
                        }
                        _ => "fresh:inconclusive",
                    },
                    crate::lang::campaign::CampaignFreshness::Stale => match c.stale_reason {
                        Some(crate::lang::campaign::CampaignStaleReason::ToolchainChanged) => {
                            "stale:toolchain"
                        }
                        Some(crate::lang::campaign::CampaignStaleReason::SpecChanged) | None => {
                            "stale:spec"
                        }
                    },
                    crate::lang::campaign::CampaignFreshness::NeverRun => "never-run",
                };
                format!("{}={tag}", c.kind.as_str())
            })
            .collect();
        let _ = writeln!(out, "\nExploratory campaigns (CAS): {}", parts.join(" | "));
    }
    if !report.coverage.waivers.is_empty() {
        let proved = report
            .coverage
            .waivers
            .iter()
            .filter(|w| w.standing == patterns::WaiverStanding::Proved)
            .count();
        let text_only = report
            .coverage
            .waivers
            .iter()
            .filter(|w| w.standing == patterns::WaiverStanding::Text)
            .count();
        let invalid = report
            .coverage
            .waivers
            .iter()
            .filter(|w| w.auto_lapsed || w.stale_digest)
            .count();
        let _ = writeln!(
            out,
            "Obligation waivers: total={} | proved={} | text={} | invalid={}",
            report.coverage.waivers.len(),
            proved,
            text_only,
            invalid
        );
    }
    if !report.coverage.obligation_leg_blind_spots.is_empty() {
        let _ = writeln!(
            out,
            "Differential blind spots (Obligation × Leg): {}",
            report.coverage.obligation_leg_blind_spots.len()
        );
    }
    if let Some(cm) = &report.coverage.corpus_minimization
        && cm.total_holding_cases > 0
        && cm.total_covered_obligations > 0
    {
        let _ = writeln!(
            out,
            "Corpus minimization: spanning={}/{} cases ({} obligations) | unique_witness={} | zero_marginal={}",
            cm.minimal_spanning_cases.len(),
            cm.total_holding_cases,
            cm.total_covered_obligations,
            cm.unique_witness_cases.len(),
            cm.zero_marginal_cases.len(),
        );
    }
    if !report.mutations.coverage_lies.is_empty() || !report.mutations.unreached.is_empty() {
        let _ = writeln!(
            out,
            "Mutation triage: coverage_lies={} | unreached={}",
            report.mutations.coverage_lies.len(),
            report.mutations.unreached.len()
        );
    }
    if let Some(dom) = &report.mutations.dominator_summary
        && (dom.dynamic_dominators > 0 || dom.surviving_dominators > 0)
    {
        let total = dom.total_killed + dom.surviving_dominators;
        let _ = writeln!(
            out,
            "Mutant dominators: killed={}/{} | dynamic_dominators={} (subsumed={}, complete={}) | min_suite={} | surviving={}",
            dom.total_killed,
            total,
            dom.dynamic_dominators,
            dom.dynamic_subsumed,
            dom.complete_matrix_mutants,
            dom.minimal_killing_suite_size,
            dom.surviving_dominators,
        );
    }
    if !report.gate_failures.is_empty() {
        out.push_str("\nGate failures:\n");
        for f in &report.gate_failures {
            let _ = writeln!(out, "  - {f}");
        }
    }
    out
}
