#![forbid(unsafe_code)]
//! First-class `FLOW.toml` vector & reference-oracle execution + `MUTATIONS.toml` hill-climbing
//! engine for `.kayo` and `kayo.toml` specifications.
//!
//! Unifies `kayo check <FLOW.toml> [--mutations <MUTATIONS.toml>]` and `kayo dsl compare` across:
//! - Multi-file `kayo.toml` projects (auto-loading `[hooks.*]` Wasm Components).
//! - Multi-leg execution (`core-eval`, `native`, `symbolic`, `lean`).
//! - Pluggable vector drivers (`kayo-tests`, `wasm`, `mir`, `evm`, `command`) and live external
//!   reference oracles (`wasmtime`, `rustc`, `expected`, `command` JSONL adapter).
//! - In-memory `MUTATIONS.toml` patching and killer-first mutation campaign grading.

pub mod adapter;
pub(crate) mod artifacts;
pub mod ide_hillclimb;
pub mod manifest_v2;
#[cfg(test)]
mod manifest_v2_tests;
#[cfg(test)]
mod curated_entry_tests;
#[cfg(test)]
mod native_coverage_tests;
pub(crate) mod schemata;
mod source;
pub use adapter::{
    VectorDriver, ensure_vector_driver_available, lookup_vector_driver, register_vector_driver,
    resolve_vector_driver,
};
pub use source::source_corpus_files;
pub use manifest_v2::{
    CaseExpectation, CaseScope, CheckRelation, CheckSpec, CorpusSpec, CoverageScope, DomainExpr,
    DomainPredicate, DomainResolver, ExpandedCase, MAX_CALL_DEPTH, NormativeBudgetSpec,
    ScopeSection, SubjectRole, SubjectSpec,
};
pub use source::{Domain, SourceProjection};

/// Registers `flow::source_corpus_files` with [`crate::lang::fmt::register_corpus_files_resolver`].
pub fn register_fmt_corpus_resolver() {
    crate::lang::fmt::register_corpus_files_resolver(|path| {
        source_corpus_files(path)
            .ok()
            .map(|set| set.into_iter().collect())
    });
}

use crate::lang::audit::SOUNDNESS_FAULT;
use crate::lang::ast::{DeclKey, Program};
use crate::lang::cache::{
    ArtifactCache, AutoNonKillKey, CacheKey, MutantKillIndexKey, SpecOutcomeKey, ToolchainId,
    load_outcome_record, store_outcome_record,
};
use crate::lang::check::check_and_elaborate;
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, KORE_LEAN_BUDGET, KORE_LEAN_TIMEOUT_SECS, LegVerdict,
    RefusalPhase, evaluate_batch_with_limits, evaluate_core_leg_with_limits,
    evaluate_native_coverage_with_limits, judge_leg, kore_lean_timeout,
};
use crate::lang::core_eval::{NormativeLimits, eval_program};
use crate::lang::core_hash::CoreDigestTable;
use crate::lang::core_ir::CoreProgram;
use crate::lang::depset::{
    AutoNonKill, CaseDepSet, CuratedMutantCacheEntry, KillerCase, MutantCaseKill,
    MutantFingerprint, MutantKillWitness, World2Digests,
};
use crate::lang::hillclimb::{
    InspectedMutants, MutantCheck, MutationKillReport, core_mutants_with, grammar_mutants_with,
    surface_mutants_with,
};
use crate::lang::module_sources::ModuleSources;
use crate::lang::parser::parse_program;
use crate::lang::project::{KayoManifest, load_project_with_overrides};
use crate::lang::span::LangError;
use crate::lang::val::ExhaustReason;
use crate::lang::{load_and_elaborate_with_overrides, load_program_with_overrides};
use kayo_cas_core::ContentDigest;
use kayo_hooks::WasmHookRuntime;
use kayo_verify::{Determination, KillClass, LegJudgment, VerdictKind};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

/// `[spec]` section of a `.kayo` `FLOW.toml` manifest.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KayoFlowSpecSection {
    /// Entry `.kayo` file or `kayo.toml` manifest relative to `FLOW.toml`.
    pub entry: PathBuf,
    /// Vector driver: `"kayo-tests"`, `"source"`, `"wasm"`, `"mir"`, `"evm"`, or `"command"`.
    #[serde(default = "default_driver")]
    pub driver: String,
    /// Optional entry function name for `driver = "source"` (defaults to `"eval_source"`).
    #[serde(default)]
    pub eval: Option<String>,
    /// Proof package relative to the flow manifest.
    #[serde(default)]
    pub lean_proofs_dir: Option<PathBuf>,
    /// Optional external driver command when `driver = "command"`.
    #[serde(default)]
    pub driver_cmd: Vec<String>,
}

fn default_driver() -> String {
    "kayo-tests".to_owned()
}

/// One corpus case: a `[[case]]` entry, or a file that a `[[corpus]]` discovered.
#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KayoFlowCaseEntry {
    /// Stable vector identifier.
    pub id: String,
    /// Relative vector file path (or test name when `driver = "kayo-tests"`).
    #[serde(default)]
    pub file: PathBuf,
    /// Module sources relative to the manifest.
    #[serde(default)]
    pub files: Vec<PathBuf>,
    /// Module entry (defaults to main.kayo).
    pub entry: Option<PathBuf>,
    /// Kayo package path.
    pub project: Option<PathBuf>,
    /// Exact law statuses keyed by law name.
    pub expected_laws: Option<BTreeMap<String, String>>,
    /// Exact overlap statuses keyed by machine and rule pair.
    pub expected_overlaps: Option<BTreeMap<String, String>>,
    /// Expected checked arithmetic warning sites.
    pub expected_bounds: Option<Vec<String>>,
    /// Optional explicit expected outcome string (`ok:<...>` / `trap:<...>` / canonical outcome).
    #[serde(default)]
    pub expect: Option<String>,
    /// Optional waiver reason (marks known upstream limitation without hiding it).
    #[serde(default)]
    pub waive: Option<String>,
    /// Declared unimplemented behavior: `true` accepts any outcome of an `[[end]]` rule with
    /// `incomplete = true`, and a string accepts exactly that outcome.
    #[serde(default)]
    pub gap: Option<GapPin>,
    /// Normative limits of this entry's vectors, resolved over the manifest `[budget]`.
    #[serde(default)]
    pub budget: Option<KayoFlowEntryBudget>,
    /// Name of the `[[corpus]]` this case belongs to.
    #[serde(default)]
    pub corpus: Option<String>,
    /// Tags that domain predicates select on.
    #[serde(default)]
    pub tags: Vec<String>,
    /// Domain memberships resolved when the manifest loads.
    #[serde(skip)]
    pub scope: CaseScope,
}

/// Normative limit overrides of one case.
#[derive(Debug, Clone, Copy, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct KayoFlowEntryBudget {
    /// Maximum function calls and `List::fold` elements before `call-fuel-exhausted`.
    pub call_fuel: Option<u64>,
    /// Maximum non-tail call depth before `call-depth-limit:<call_depth>`.
    pub call_depth: Option<usize>,
    /// Maximum machine steps before `fuel-exhausted:<machine_steps>`.
    pub machine_steps: Option<u64>,
}

impl KayoFlowEntryBudget {
    /// Replaces the limits of `base` that this entry sets.
    #[must_use]
    pub fn resolve_over(&self, base: NormativeLimits) -> NormativeLimits {
        NormativeLimits {
            machine_steps: self.machine_steps.unwrap_or(base.machine_steps),
            call_depth: self.call_depth.unwrap_or(base.call_depth),
            call_fuel: self.call_fuel.unwrap_or(base.call_fuel),
        }
    }
}

impl KayoFlowCaseEntry {
    pub(crate) const fn pins_proofs(&self) -> bool {
        self.expected_laws.is_some()
            || self.expected_overlaps.is_some()
            || self.expected_bounds.is_some()
    }

    /// Whether this entry may kill mutants.
    fn grades_mutants(&self) -> bool {
        self.scope.mutations && !self.has_deficit_pin()
    }

    /// The declared gap, ignoring `gap = false`.
    #[must_use]
    pub fn gap_pin(&self) -> Option<&GapPin> {
        self.gap.as_ref().filter(|gap| gap.is_active())
    }

    /// Whether a `gap` or `waive` pin excludes this entry from corpus credit.
    #[must_use]
    pub fn has_deficit_pin(&self) -> bool {
        self.waive.is_some() || self.gap_pin().is_some()
    }
}

/// Declared `gap` of a case.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(untagged)]
pub enum GapPin {
    /// `gap = true`: any outcome of an `[[end]]` rule with `incomplete = true`.
    Any(bool),
    /// `gap = "<outcome>"`: exactly this projected outcome.
    Exact(String),
}

impl GapPin {
    const fn is_active(&self) -> bool {
        !matches!(self, Self::Any(false))
    }

    /// Whether `actual` is the declared gap under the manifest's `[[end]]` classifiers.
    #[must_use]
    pub fn accepts(&self, actual: &str, ends: &[KayoFlowEndSection]) -> bool {
        let classified = ends.iter().any(|end| end.is_incomplete_outcome(actual));
        match self {
            Self::Any(any) => *any && classified,
            Self::Exact(pin) => {
                pin == actual && (classified || !ends.iter().any(|end| end.incomplete))
            }
        }
    }

    fn target(&self, ends: &[KayoFlowEndSection]) -> Option<&str> {
        match self {
            Self::Exact(pin) if self.accepts(pin, ends) => Some(pin),
            Self::Exact(_) | Self::Any(_) => None,
        }
    }
}

impl std::fmt::Display for GapPin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Any(_) => f.write_str("gap (no `[[end]] incomplete = true` prefix matches)"),
            Self::Exact(pin) => write!(f, "gap `{pin}`"),
        }
    }
}

/// `[budget]` execution limits in a `.kayo` `hillclimb.toml` / `FLOW.toml` manifest.
#[derive(Debug, Clone, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct KayoFlowBudgetSection {
    /// Normative: maximum function calls and `List::fold` elements per vector before `call-fuel-exhausted`.
    #[serde(default)]
    pub call_fuel: Option<u64>,
    /// Normative: maximum non-tail call depth before `call-depth-limit:<call_depth>`.
    #[serde(default)]
    pub call_depth: Option<usize>,
    /// Normative: maximum machine steps before `fuel-exhausted:<machine_steps>`.
    #[serde(default)]
    pub machine_steps: Option<u64>,
    /// Host: per-case timeout in milliseconds. Accepted but not enforced.
    #[serde(default)]
    pub time_ms: Option<u64>,
    /// Host: memory limit in MiB. Accepted but not enforced.
    #[serde(default)]
    pub memory_mb: Option<u64>,
    /// Host: worker limit. Accepted but not enforced.
    #[serde(default)]
    pub jobs: Option<usize>,
}

impl KayoFlowBudgetSection {
    /// Resolves the normative limits of this section over [`NormativeLimits::DEFAULT`].
    #[must_use]
    pub fn normative_limits(&self) -> NormativeLimits {
        KayoFlowEntryBudget {
            call_fuel: self.call_fuel,
            call_depth: self.call_depth,
            machine_steps: self.machine_steps,
        }
        .resolve_over(NormativeLimits::DEFAULT)
    }
}

/// `[[end]]` terminal outcome classifier entry in a `.kayo` `hillclimb.toml` manifest.
#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct KayoFlowEndSection {
    /// Outcome class name (e.g. `"finished"` or `"refused"`).
    pub class: String,
    /// Predicate function name on the spec's outcome value.
    #[serde(default)]
    pub function: Option<String>,
    /// Optional reason-extractor function name for refused outcomes.
    #[serde(default)]
    pub reason: Option<String>,
    /// Prefix of the projected outcomes in this class, matched on the host.
    #[serde(default)]
    pub prefix: Option<String>,
    /// Whether outcomes in this class mark unimplemented behavior.
    #[serde(default)]
    pub incomplete: bool,
}

impl KayoFlowEndSection {
    fn is_incomplete_outcome(&self, outcome: &str) -> bool {
        self.incomplete
            && self
                .prefix
                .as_deref()
                .is_some_and(|prefix| outcome.starts_with(prefix))
    }
}

/// Known top-level keys accepted in a `.kayo` `hillclimb.toml` / `FLOW.toml` manifest.
const KNOWN_FLOW_TOP_LEVEL_KEYS: &[&str] = &[
    "spec",
    "budget",
    "end",
    "projection",
    "check",
    "audit",
    "hillclimb",
    "group",
    "obligation",
    "property",
    "coverage",
    "waiver",
    "fmt_pattern",
    "corpus",
    "case",
    "domain",
    "subject",
    "mutations",
    "review",
    "fmt",
    "proofs",
];

/// Manifest v1 keys as `(section, key, replacement)`; an empty section is the top level.
const REMOVED_V1_KEYS: &[(&str, &str, &str)] = &[
    ("", "program", "`[[case]]` or `[[corpus]]`"),
    ("", "oracle", "`[[subject]]` with `role = \"oracle\"` or `role = \"object\"`"),
    ("spec", "legs", "one `[[subject]]` for each backend"),
    ("projection", "applies_to", "`domain = { shape = \"single\" }`"),
    ("case", "object_legs", "a `[[subject]]` with `role = \"object\"` and a `domain`"),
    ("budget", "max_depth", "`call_depth`"),
    ("budget", "work_factor", "`call_fuel`"),
];

/// The first manifest v1 key of `table` and what replaces it.
fn removed_v1_key(table: &toml::Table) -> Option<(String, &'static str)> {
    REMOVED_V1_KEYS.iter().find_map(|(section, key, replacement)| {
        let found = match (*section, table.get(*section)) {
            ("", _) => table.contains_key(*key),
            (_, Some(toml::Value::Array(rows))) => rows.iter().any(|row| row.get(key).is_some()),
            (_, Some(value)) => value.get(key).is_some(),
            (_, None) => false,
        };
        let name = if section.is_empty() {
            format!("`{key}`")
        } else {
            format!("`{key}` in `{section}`")
        };
        found.then_some((name, *replacement))
    })
}

/// Parsed `.kayo`-backed `FLOW.toml` manifest.
#[derive(Debug, Clone, Deserialize)]
pub struct KayoFlowManifest {
    /// Spec entry & execution settings.
    pub spec: KayoFlowSpecSection,
    /// Optional execution budget configuration.
    #[serde(default)]
    pub budget: Option<KayoFlowBudgetSection>,
    /// Optional terminal outcome classifier declarations.
    #[serde(default)]
    pub end: Vec<KayoFlowEndSection>,
    /// Corpus cases: explicit entries in manifest order, then files discovered by `[[corpus]]`
    /// sorted by path.
    #[serde(default, rename = "case")]
    pub cases: Vec<KayoFlowCaseEntry>,
    /// Glob-discovered case owners.
    #[serde(default)]
    pub corpus: Vec<CorpusSpec>,
    /// Named read-only case predicates.
    #[serde(default)]
    pub domain: BTreeMap<String, DomainPredicate>,
    /// Comparison participants; one `core-eval` spec subject when the manifest declares none.
    #[serde(default)]
    pub subject: Vec<SubjectSpec>,
    /// Named observations of the source driver.
    #[serde(default)]
    pub projection: Vec<SourceProjection>,
    /// Domain-scoped cross-projection assertions.
    #[serde(default)]
    pub check: Vec<CheckSpec>,
    /// Scope of `[coverage]`.
    #[serde(default)]
    pub coverage: CoverageScope,
    /// Scope of mutation killing.
    #[serde(default)]
    pub mutations: ScopeSection,
    /// Default domain of `kind = "fmt"` projections.
    #[serde(default)]
    pub fmt: ScopeSection,
    /// Scope of Z3 obligations of the corpus programs.
    #[serde(default)]
    pub proofs: ScopeSection,
    /// Scope of `REVIEW.toml` sign-off.
    #[serde(default)]
    pub review: ScopeSection,
    /// Audit settings of the same file.
    #[serde(skip)]
    pub meta: Box<crate::lang::audit::FlowAuditMetadata>,
}

impl KayoFlowManifest {
    /// Resolves the normative limits of `entry` over the manifest `[budget]` over
    /// [`NormativeLimits::DEFAULT`].
    #[must_use]
    pub fn limits_for(&self, entry: &KayoFlowCaseEntry) -> NormativeLimits {
        let base = self
            .budget
            .as_ref()
            .map_or(NormativeLimits::DEFAULT, KayoFlowBudgetSection::normative_limits);
        entry.budget.map_or(base, |budget| budget.resolve_over(base))
    }

    /// Resolves the normative limits of `entry` under `projection`, with precedence
    /// `projection > case > corpus > [budget] > DEFAULT`.
    #[must_use]
    pub fn limits_for_projection(
        &self,
        entry: &KayoFlowCaseEntry,
        projection: Option<&SourceProjection>,
    ) -> NormativeLimits {
        let base = self.limits_for(entry);
        projection
            .and_then(|p| p.budget)
            .map_or(base, |budget| budget.resolve_over(base))
    }

    /// Load and parse a `.kayo` `FLOW.toml` manifest from disk, rejecting unknown top-level keys
    /// and unknown fields in every manifest section, and expand its `[[corpus]]` entries.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] on I/O, unknown key, TOML parse error, or an invalid corpus, case,
    /// domain or subject declaration.
    pub fn load(path: &Path) -> Result<Self, LangError> {
        let raw = fs::read_to_string(path).map_err(|e| LangError::Io {
            context: path.display().to_string(),
            detail: e.to_string(),
        })?;
        Self::parse(&raw, &path.display().to_string(), path.parent())
    }

    /// Parse and validate a `.kayo` `FLOW.toml` manifest from a TOML string.
    ///
    /// No file is read, so `[[corpus]]` entries are not expanded and, when there are any, domains
    /// are not resolved.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] on unknown top-level keys, TOML parse error, or an invalid
    /// declaration.
    pub fn parse_str(raw: &str, context: &str) -> Result<Self, LangError> {
        Self::parse(raw, context, None)
    }

    fn parse(raw: &str, context: &str, base: Option<&Path>) -> Result<Self, LangError> {
        let table: toml::Table = toml::from_str(raw).map_err(|e| LangError::Io {
            context: context.to_owned(),
            detail: format!("FLOW.toml parse error: {e}"),
        })?;
        if let Some((key, replacement)) = removed_v1_key(&table) {
            return Err(LangError::Io {
                context: context.to_owned(),
                detail: format!("{key} was removed in manifest v2; use {replacement}"),
            });
        }
        for key in table.keys() {
            if !KNOWN_FLOW_TOP_LEVEL_KEYS.contains(&key.as_str()) {
                return Err(LangError::Io {
                    context: context.to_owned(),
                    detail: format!(
                        "FLOW.toml unknown top-level key `{key}` (expected one of: {})",
                        KNOWN_FLOW_TOP_LEVEL_KEYS.join(", ")
                    ),
                });
            }
        }
        let invalid = |detail: String| LangError::Io {
            context: context.to_owned(),
            detail,
        };
        let mut manifest: Self =
            toml::from_str(raw).map_err(|e| invalid(format!("FLOW.toml parse error: {e}")))?;
        manifest.meta = Box::new(crate::lang::audit::parse_flow_audit_metadata(raw, context)?);
        for end in &manifest.end {
            let problem = if end.prefix.as_deref() == Some("") {
                "has an empty `prefix`, which matches every outcome"
            } else if end.prefix.is_none() && end.function.is_none() {
                "needs a `prefix` or a `function`"
            } else {
                continue;
            };
            return Err(LangError::Io {
                context: context.to_owned(),
                detail: format!("[[end]] class `{}` {problem}", end.class),
            });
        }
        manifest.resolve_v2(base).map_err(invalid)?;
        Ok(manifest)
    }
}

/// Resolve a hillclimb manifest path from a file or project directory.
///
/// When `input` is a directory, prefers `hillclimb.toml`, then `HILLCLIMB.toml`,
/// falling back to legacy `FLOW.toml`.
#[must_use]
pub fn resolve_hillclimb_manifest(input: &Path) -> PathBuf {
    if input.is_dir() {
        for name in ["hillclimb.toml", "HILLCLIMB.toml", "FLOW.toml"] {
            let candidate = input.join(name);
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    input.to_path_buf()
}

/// Locate the `MUTATIONS.toml` (or `mutations.toml`) catalog of a flow manifest.
///
/// The catalog is searched beside the manifest first; when the manifest's `[spec] entry` names a
/// `kayo.toml`, then beside that `kayo.toml` (the package root) and in the package module
/// directory ([`resolve_spec_root_dir`]).
#[must_use]
pub fn find_sibling_mutations_toml(manifest_path: &Path) -> Option<PathBuf> {
    let dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let in_dir = |dir: &Path| {
        ["MUTATIONS.toml", "mutations.toml"]
            .into_iter()
            .map(|name| dir.join(name))
            .find(|candidate| candidate.is_file())
    };
    in_dir(dir).or_else(|| {
        let manifest = KayoFlowManifest::load(manifest_path).ok()?;
        spec_package_dirs(manifest_path, &manifest)
            .into_iter()
            .find_map(|(root_dir, module_dir)| in_dir(&root_dir).or_else(|| in_dir(&module_dir)))
    })
}

/// `(root_dir, module_dir)` of the package a `[spec] entry = ".../kayo.toml"` names.
fn spec_package_dirs(
    manifest_path: &Path,
    manifest: &KayoFlowManifest,
) -> Option<(PathBuf, PathBuf)> {
    let flow_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let entry_path = flow_dir.join(&manifest.spec.entry);
    if entry_path.file_name().is_some_and(|n| n == "kayo.toml") {
        let m = KayoManifest::load(&entry_path).ok()?;
        let module_dir = m.module_dir();
        Some((m.root_dir, module_dir))
    } else {
        None
    }
}

/// Parses `manifest_path` as a TOML table when it names a `.toml` file.
///
/// Returns `Ok(None)` for any other path (a `.kayo` source, a corpus directory), which is never
/// a hillclimb manifest.
///
/// # Errors
/// Returns [`LangError::Io`] when a `.toml` path cannot be read or is not valid TOML; the detail
/// carries the TOML parser's line and column.
pub fn load_manifest_toml(manifest_path: &Path) -> Result<Option<toml::Table>, LangError> {
    let is_toml = manifest_path
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("toml"));
    if !is_toml {
        return Ok(None);
    }
    let context = manifest_path.display().to_string();
    let raw = fs::read_to_string(manifest_path).map_err(|e| LangError::Io {
        context: context.clone(),
        detail: e.to_string(),
    })?;
    toml::from_str(&raw).map(Some).map_err(|e| LangError::Io {
        context,
        detail: format!("manifest parse error: {e}"),
    })
}

/// Returns `true` when `manifest` has a `[spec] entry` naming a `.kayo` file, a `kayo.toml`
/// project manifest, or the project directory `.`.
#[must_use]
pub fn has_kayo_spec_entry(manifest: &toml::Table) -> bool {
    let Some(entry) = manifest
        .get("spec")
        .and_then(|s| s.get("entry"))
        .and_then(toml::Value::as_str)
    else {
        return false;
    };
    Path::new(entry)
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
        || entry.ends_with("kayo.toml")
        || entry == "."
}

/// Returns `true` when `manifest_path` is a `.toml` file whose `[spec] entry` names a `.kayo`
/// file or `kayo.toml` project manifest.
///
/// # Errors
/// Returns [`LangError::Io`] when a `.toml` path cannot be read or is not valid TOML, so a
/// syntax error surfaces with its line and column instead of misclassifying the manifest.
pub fn is_kayo_flow_manifest(manifest_path: &Path) -> Result<bool, LangError> {
    Ok(load_manifest_toml(manifest_path)?.is_some_and(|table| has_kayo_spec_entry(&table)))
}

/// Prepared runnable vector lowered by a domain driver (`wasm`, `mir`, `evm`, `kayo-tests`).
#[derive(Debug, Clone)]
pub struct PreparedVector {
    /// Stable assertion/case identifier (may expand one `.wast` file into N assertions).
    pub id: String,
    /// `.kayo` test block source appended to the spec AST (empty when using an existing test name).
    pub kayo_test_src: String,
    /// Name of the `test` block to execute.
    pub test_name: String,
    /// Expected outcome from the reference oracle (`Some(canonical_str)` when oracle ran).
    pub oracle_outcome: Option<String>,
    /// Actual refusal phase reported by the oracle, if available.
    pub oracle_phase: Option<RefusalPhase>,
    /// Explicit `expect` pin from the manifest, graded independently of the oracle.
    pub pinned_expect: Option<String>,
    /// Optional normalization function tag for projecting `CanonicalOutcome` to oracle space.
    pub projection: VectorProjection,
    /// Normative limits every leg evaluates this vector under. [`prepare_kayo_flow`] resolves them
    /// from the manifest, so drivers set [`NormativeLimits::DEFAULT`].
    pub limits: NormativeLimits,
}

/// Projection mapping raw `CanonicalOutcome` from `kayo-lang` into the reference oracle's domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VectorProjection {
    /// Compare raw canonical `kayo-val/1` string directly.
    Raw,
    /// Project through a registered independent [`VectorDriver`] adapter (e.g. `"wasm"`, `"mir"`, `"evm"`).
    Driver(&'static str),
    /// Project source-driver `Ok(val)` / `Refused(code)` outcomes into `"ok:<val>"` / `"refused:<code>"`.
    SourceOutcome,
    /// Source projection index in the manifest.
    Named(usize),
}

/// Outcome of a leg, oracle, or pin in the comparison domain of a [`VectorProjection`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ProjectedOutcome {
    /// Projected result of a completed run.
    Finished {
        /// Projected text.
        value: String,
    },
    /// Refusal by the evaluator, or a refusal that the specification returned as its result.
    Refused {
        /// Refusal code.
        code: String,
        /// Refusal phase, absent when the source of this outcome does not state one.
        phase: Option<RefusalPhase>,
    },
    /// The evaluator stopped before a result.
    Incomplete {
        /// Reason for stopping.
        reason: String,
    },
}

impl ProjectedOutcome {
    /// Reads projected text, in which only a refusal has structure.
    pub(crate) fn from_text(text: &str) -> Self {
        crate::lang::compare::parse_refusal(text).map_or_else(
            || Self::Finished {
                value: text.to_owned(),
            },
            |(code, phase)| Self::Refused {
                code: code.to_owned(),
                phase,
            },
        )
    }

    /// States `phase` for a refusal that does not state its own.
    pub(crate) fn or_phase(self, stated: Option<RefusalPhase>) -> Self {
        match self {
            Self::Refused { code, phase } => Self::Refused {
                code,
                phase: phase.or(stated),
            },
            other => other,
        }
    }

    /// Reads a pin or oracle outcome of `vec`. A [`VectorProjection::Raw`] refusal must state its
    /// phase, so one without a phase equals no leg outcome.
    fn declared(vec: &PreparedVector, text: &str) -> Self {
        match Self::from_text(text).or_phase(vec.oracle_phase) {
            Self::Refused { phase: None, .. } if vec.projection == VectorProjection::Raw => {
                Self::Finished {
                    value: text.to_owned(),
                }
            }
            outcome => outcome,
        }
    }

    /// Projects a leg outcome, or `None` when the leg produced no result to compare. A soundness
    /// fault has no projection, so no pin, oracle, gap, or other leg can equal one.
    fn project(out: &CanonicalOutcome, proj: VectorProjection) -> Option<Self> {
        match out {
            CanonicalOutcome::Refused { code, phase } => Some(Self::Refused {
                code: code.clone(),
                phase: Some(*phase),
            }),
            CanonicalOutcome::Incomplete { reason } => Some(Self::Incomplete {
                reason: reason.clone(),
            }),
            CanonicalOutcome::Finished { .. } => {
                if let VectorProjection::Driver(name) = proj {
                    adapter::lookup_vector_driver(name)?;
                }
                Some(Self::from_text(&project_outcome(out, proj)))
            }
            CanonicalOutcome::Error { .. }
            | CanonicalOutcome::SoundnessFault { .. }
            | CanonicalOutcome::NotRun { .. }
            | CanonicalOutcome::NotApplicable => None,
        }
    }

    /// Compares two outcomes as independent evidence. Refusals that both state a phase must state
    /// the same one, and an outcome that stopped early decides nothing.
    pub(crate) fn compare(&self, other: &Self) -> Determination {
        let equal = match (self, other) {
            (Self::Incomplete { .. }, _) | (_, Self::Incomplete { .. }) => {
                return Determination::Inconclusive;
            }
            (
                Self::Refused {
                    code: a,
                    phase: left,
                },
                Self::Refused {
                    code: b,
                    phase: right,
                },
            ) => a == b && (left.is_none() || right.is_none() || left == right),
            (a, b) => a == b,
        };
        if equal {
            Determination::Holds
        } else {
            Determination::DoesNotHold
        }
    }

    /// Whether this pin declares that evaluation stops for `reason`.
    fn declares_incomplete(&self, reason: &str) -> bool {
        matches!(self, Self::Finished { value }
            if value.strip_prefix("incomplete:") == Some(reason))
    }

    /// The exhausted budget, when this outcome is a fuel or depth limit instead of a result.
    fn budget_reason(&self) -> Option<&str> {
        match self {
            Self::Refused { code: reason, .. } | Self::Incomplete { reason } => {
                budget_reason(reason)
            }
            Self::Finished { .. } => None,
        }
    }

    /// This outcome as evidence in a [`LegVerdict`]. A refusal without a stated phase was returned
    /// by a run, so it is reported as a runtime refusal.
    pub(crate) fn to_canonical(&self) -> CanonicalOutcome {
        match self {
            Self::Finished { value } => CanonicalOutcome::Finished {
                value: value.clone(),
            },
            Self::Refused { code, phase } => CanonicalOutcome::Refused {
                code: code.clone(),
                phase: phase.unwrap_or(RefusalPhase::Runtime),
            },
            Self::Incomplete { reason } => CanonicalOutcome::Incomplete {
                reason: reason.clone(),
            },
        }
    }
}

/// Judges the oracle outcome of `vec` against its pin, when it has both.
pub(crate) fn judge_oracle(vec: &PreparedVector, pin: Option<&str>, oracle: &str) -> LegVerdict {
    let actual = ProjectedOutcome::declared(vec, oracle);
    if let Some(pin) = pin {
        // The oracle phase belongs to the oracle, so only an explicit phase in the pin counts.
        let expected = ProjectedOutcome::from_text(pin);
        if pin != oracle && !expected.compare(&actual).is_holds() {
            return LegVerdict::Disagree {
                expected: expected.to_canonical(),
                actual: actual.to_canonical(),
            };
        }
    }
    if vec.oracle_phase == Some(RefusalPhase::Static) {
        LegVerdict::StaticRefusalAgree
    } else {
        LegVerdict::Agree
    }
}

/// Outcome for a single vector case in [`KayoFlowReport`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "disjoint grade flags are the serialized report format"
)]
pub struct KayoFlowCaseReport {
    /// Vector identifier.
    pub id: String,
    /// `true` only when all legs agreed with each other and with the oracle/expectation.
    pub holds: bool,
    /// The case differs from its expectation under a `waive` reason.
    pub waived: bool,
    /// All legs agreed on the outcome declared by `gap`.
    #[serde(default)]
    pub gap: bool,
    /// The case matches its expectation although `gap` or `waive` declares that it does not.
    #[serde(default)]
    pub xpass: bool,
    /// Every selected leg is outside its subject's domain, so nothing was compared.
    #[serde(default)]
    pub skipped: bool,
    /// Reference oracle result (if configured).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub oracle: Option<String>,
    /// Independent determinations in the projected domain.
    #[serde(default)]
    pub leg_verdicts: BTreeMap<String, LegVerdict>,
    /// Per-leg projected outcomes, rendered for reports and pins.
    pub legs: BTreeMap<String, String>,
    /// Typed outcome of every leg in `legs` that produced one.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub outcomes: BTreeMap<String, ProjectedOutcome>,
    /// Diagnostic detail on failure.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    /// Elapsed wall time in milliseconds for this case.
    #[serde(default)]
    pub wall_ms: u64,
}

impl KayoFlowCaseReport {
    fn ungraded(vec: &PreparedVector, detail: Option<String>) -> Self {
        Self {
            id: vec.id.clone(),
            holds: false,
            waived: false,
            gap: false,
            xpass: false,
            skipped: false,
            oracle: vec.oracle_outcome.clone(),
            leg_verdicts: BTreeMap::new(),
            legs: BTreeMap::new(),
            outcomes: BTreeMap::new(),
            detail,
            wall_ms: 0,
        }
    }

    /// Typed outcome of `leg`, when the case reports that leg.
    pub(crate) fn outcome(&self, leg: &str) -> Option<&ProjectedOutcome> {
        self.legs.get(leg).and_then(|_| self.outcomes.get(leg))
    }

    fn out_of_domain(vec: &PreparedVector, legs: &[CompareLeg]) -> Self {
        Self {
            skipped: true,
            leg_verdicts: legs
                .iter()
                .map(|leg| (leg.as_str().to_owned(), LegVerdict::NotApplicable))
                .collect(),
            ..Self::ungraded(vec, Some("outside the domain of every selected subject".to_owned()))
        }
    }

    fn elaboration_error(vec: &PreparedVector, waived: bool, err: &str) -> Self {
        Self::ungraded(vec, Some(format!("vector elaboration error: {err}"))).with_grade(if waived {
            CaseGrade::Waived
        } else {
            CaseGrade::Failed
        })
    }

    const fn set_grade(&mut self, grade: CaseGrade) {
        self.holds = matches!(grade, CaseGrade::Holds);
        self.waived = matches!(grade, CaseGrade::Waived);
        self.gap = matches!(grade, CaseGrade::Gap);
        self.xpass = matches!(grade, CaseGrade::XPass);
    }

    fn with_grade(mut self, grade: CaseGrade) -> Self {
        self.set_grade(grade);
        self
    }
}

/// Concrete failing or inconclusive witness of a cross-projection `[[check]]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrossProjectionWitness {
    /// Corpus case identifier.
    pub case_id: String,
    /// Rendered outcome per participating projection name.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub outcomes: BTreeMap<String, String>,
    /// Diagnostic describing the disagreement, fault, or incompleteness.
    pub detail: String,
}

/// Evaluation result of one domain-scoped cross-projection `[[check]]`.
///
/// `total == holds + does_not_hold + inconclusive + gaps + case_waived + skipped`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrossProjectionCheckResult {
    /// Stable check name from `[[check]]`.
    pub name: String,
    /// Optional explanation from `[[check]]`.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
    /// Asserted relation across projections.
    pub relation: CheckRelation,
    /// Names of participating projections in manifest order.
    pub projections: Vec<String>,
    /// Optional waiver reason from `[[check]]`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub waive: Option<String>,
    /// Total in-domain cases evaluated by this check.
    pub total: usize,
    /// Cases where all participating projections held and satisfied `relation`.
    pub holds: usize,
    /// Cases where `relation` failed, a projection failed, or a soundness fault occurred.
    pub does_not_hold: usize,
    /// Cases where an outcome was incomplete / inconclusive.
    pub inconclusive: usize,
    /// Subset of `does_not_hold` caused by a soundness fault in a participating projection.
    #[serde(default)]
    pub soundness_faults: usize,
    /// Cases at a declared case-level `gap`.
    #[serde(default)]
    pub gaps: usize,
    /// Cases at a declared case-level `waive`.
    #[serde(default)]
    pub case_waived: usize,
    /// Cases where at least one participating projection was skipped.
    #[serde(default)]
    pub skipped: usize,
    /// Check-level waiver is active (never waives a soundness fault).
    #[serde(default)]
    pub waived: bool,
    /// Check-level `waive` is stale because the check now holds on all in-domain cases.
    #[serde(default)]
    pub xpass: bool,
    /// Concrete witnesses for failing and inconclusive cases.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witnesses: Vec<CrossProjectionWitness>,
}

impl CrossProjectionCheckResult {
    /// Whether this check passes cleanly (no unwaived failures/inconclusives, no soundness
    /// faults, and no stale check-level waiver).
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.soundness_faults == 0
            && !self.xpass
            && (self.waived || (self.does_not_hold == 0 && self.inconclusive == 0))
    }
}

/// Full baseline report from [`run_kayo_flow`].
///
/// `total == holds + gaps + waived + xpass + skipped + does_not_hold`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayoFlowReport {
    /// Path to the `FLOW.toml` manifest.
    pub manifest: PathBuf,
    /// Spec entry path.
    pub spec_entry: PathBuf,
    /// Vector driver name.
    pub driver: String,
    /// Reference oracle kind.
    pub oracle: String,
    /// Loaded Wasm Component hook names.
    pub hooks_loaded: Vec<String>,
    /// Total vector assertions evaluated.
    pub total: usize,
    /// Number of assertions holding.
    pub holds: usize,
    /// Number of assertions failing (`does_not_hold`).
    pub does_not_hold: usize,
    /// Number of waived assertions.
    pub waived: usize,
    /// Number of assertions at their declared `gap`.
    #[serde(default)]
    pub gaps: usize,
    /// Number of assertions whose `gap` or `waive` pin is stale.
    #[serde(default)]
    pub xpass: usize,
    /// Number of assertions outside the domain of every selected subject.
    #[serde(default)]
    pub skipped: usize,
    /// Total elapsed wall time in milliseconds.
    pub wall_ms: u64,
    /// Individual case outcomes.
    pub cases: Vec<KayoFlowCaseReport>,
    /// Domain-scoped cross-projection `[[check]]` results.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub checks: Vec<CrossProjectionCheckResult>,
}

impl KayoFlowReport {
    /// Projects this `.kayo` flow report into the unified fail-closed [`kayo_verify::VerifyLedger`].
    #[must_use]
    pub fn verify_ledger(&self) -> kayo_verify::VerifyLedger {
        let mut obligations = Vec::new();
        if self.total == self.skipped {
            obligations.push(kayo_verify::ObligationOutcome {
                name: "non-empty-corpus".to_owned(),
                determination: kayo_verify::Determination::DoesNotHold,
                detail: Some("zero vector assertions evaluated".to_owned()),
            });
        }
        for chk in &self.checks {
            let (determination, detail) = if chk.soundness_faults > 0 {
                (
                    kayo_verify::Determination::DoesNotHold,
                    Some(format!(
                        "{} soundness fault(s) in cross-projection check `{}`",
                        chk.soundness_faults, chk.name
                    )),
                )
            } else if chk.xpass {
                (
                    kayo_verify::Determination::DoesNotHold,
                    Some(format!(
                        "XPass: waived check `{}` now holds on all {} case(s) — remove waive",
                        chk.name, chk.holds
                    )),
                )
            } else if chk.waived {
                (
                    kayo_verify::Determination::Holds,
                    chk.waive.as_ref().map(|w| format!("waived: {w}")),
                )
            } else if chk.does_not_hold > 0 {
                (
                    kayo_verify::Determination::DoesNotHold,
                    Some(format!(
                        "{} disagreement(s) across [{}]",
                        chk.does_not_hold,
                        chk.projections.join(", ")
                    )),
                )
            } else if chk.inconclusive > 0 {
                (
                    kayo_verify::Determination::Inconclusive,
                    Some(format!(
                        "{} inconclusive case(s) across [{}]",
                        chk.inconclusive,
                        chk.projections.join(", ")
                    )),
                )
            } else {
                (kayo_verify::Determination::Holds, None)
            };
            obligations.push(kayo_verify::ObligationOutcome {
                name: format!("check:{}", chk.name),
                determination,
                detail,
            });
        }
        kayo_verify::VerifyLedger::from_counts(
            "kayo-lang-flow",
            self.holds + self.waived + self.gaps,
            self.does_not_hold + self.xpass,
            0,
            self.waived + self.gaps,
            obligations,
        )
    }

    /// Returns the unified fail-closed [`kayo_verify::Determination`] for this flow run.
    #[must_use]
    pub fn determination(&self) -> kayo_verify::Determination {
        self.verify_ledger().determination
    }

    /// Returns `true` when no assertion failed and no `gap` or `waive` pin is stale.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.verify_ledger().is_clean()
    }

    /// Render a concise human-readable scoreboard.
    #[must_use]
    pub fn render_text(&self) -> String {
        let mut out = String::new();
        let status = if self.is_clean() { "ok" } else { "FAIL" };
        let _ = writeln!(
            out,
            "kayo check {} [driver={}, oracle={}, hooks={}]: {status} ({}/{} holds, {} fail, {} waived, {} gaps, {} xpass, {} skipped) in {} ms",
            self.manifest.display(),
            self.driver,
            self.oracle,
            self.hooks_loaded.len(),
            self.holds,
            self.total,
            self.does_not_hold,
            self.waived,
            self.gaps,
            self.xpass,
            self.skipped,
            self.wall_ms
        );
        for c in &self.cases {
            if c.gap {
                let _ = writeln!(out, "  GAP {}: {}", c.id, c.detail.as_deref().unwrap_or(""));
            } else if !c.holds && !c.waived && !c.skipped {
                let _ = writeln!(
                    out,
                    "  FAIL {}: oracle={:?} legs={:?} ({})",
                    c.id,
                    c.oracle,
                    c.legs,
                    c.detail.as_deref().unwrap_or("")
                );
            }
        }
        for chk in &self.checks {
            let tag = if chk.soundness_faults > 0 {
                "FAULT"
            } else if chk.xpass {
                "XPASS"
            } else if chk.waived {
                "WAIVED"
            } else if chk.does_not_hold > 0 {
                "FAIL"
            } else if chk.inconclusive > 0 {
                "INCONCLUSIVE"
            } else {
                "ok"
            };
            let _ = writeln!(
                out,
                "  CHECK {} [{} {}]: {tag} ({}/{} holds, {} fail, {} inconclusive, {} gaps, {} case_waived, {} skipped)",
                chk.name,
                chk.relation,
                chk.projections.join(" == "),
                chk.holds,
                chk.total,
                chk.does_not_hold,
                chk.inconclusive,
                chk.gaps,
                chk.case_waived,
                chk.skipped,
            );
            if !chk.is_clean() {
                for w in chk.witnesses.iter().take(10) {
                    let _ = writeln!(out, "    witness {}: {}", w.case_id, w.detail);
                }
            }
        }
        out
    }
}

/// Input specification for one source-level mutation in [`run_kayo_flow_mutations`].
#[derive(Debug, Clone)]
pub struct KayoFlowMutationInput {
    /// Stable mutation identifier from `MUTATIONS.toml`.
    pub id: String,
    /// Human-readable description of the semantic misunderstanding (optional).
    pub misunderstanding: String,
    /// Whether this mutant is expected to survive (`expect = "survive"`).
    pub expect_survive: bool,
    /// In-memory file overrides (`canonical_or_rel_path -> mutated_source`).
    pub overrides: BTreeMap<PathBuf, String>,
}

/// Graded result for one mutation in [`KayoFlowMutationReport`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayoFlowMutationEntry {
    /// Mutation identifier.
    pub id: String,
    /// Human-readable description of the semantic misunderstanding.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub misunderstanding: String,
    /// `killed`, `survived`, `static_refused`, `static_refused_unpinned`, `non_viable`,
    /// `budget_exceeded`, `soundness-fault`, `incomplete`, `error`, or `not_run`.
    pub status: String,
    /// Whether the observed status matched `expect = "kill"` vs `expect = "survive"`.
    pub holds: bool,
    /// Unified classification; only `Killed` and a pinned `StaticRefused` are kills.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kill_class: Option<kayo_verify::MutantKillClass>,
    /// First vector case that killed the mutant (when killed).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub killer_case: Option<String>,
    /// All known vector cases that killed the mutant (populated from in-cone kill matrix).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub killer_cases: Vec<String>,
    /// `true` iff every in-cone candidate vector was evaluated for this mutant.
    #[serde(default)]
    pub kill_matrix_complete: bool,
    /// Diagnostic detail.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Full mutation campaign report for a `.kayo` `FLOW.toml` spec.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayoFlowMutationReport {
    /// Viable mutants graded (the score denominator); non-viable catalog entries are excluded.
    pub total: usize,
    /// Mutants killed by vectors or refused with a corpus-pinned static code; `static_refused`
    /// counts the latter.
    pub killed: usize,
    /// Subset of `killed` refused statically, with a pinned code, before any vector ran.
    #[serde(default)]
    pub static_refused: usize,
    /// Catalog entries whose mutant does not parse (catalog errors, never kills).
    #[serde(default)]
    pub non_viable: usize,
    /// Mutants whose distinguishing run exhausted an evaluation budget (never kills).
    #[serde(default)]
    pub budget_exceeded: usize,
    /// Mutants that survived every vector.
    pub survived: usize,
    /// Mutants failing their declared expectation (`holds == false`).
    pub does_not_hold: usize,
    /// Elapsed wall time in milliseconds.
    pub wall_ms: u64,
    /// Per-mutant results.
    pub entries: Vec<KayoFlowMutationEntry>,
}

impl KayoFlowMutationReport {
    /// Render a concise mutation campaign summary.
    #[must_use]
    pub fn render_text(&self) -> String {
        let mut out = String::new();
        let pct = (self.killed * 100).checked_div(self.total).unwrap_or(100);
        let _ = writeln!(
            out,
            "mutations: {}/{} killed ({pct}%; {} statically refused, not executed), {} survived, {} non-viable, {} budget-exceeded, {} expectation failures in {} ms",
            self.killed,
            self.total,
            self.static_refused,
            self.survived,
            self.non_viable,
            self.budget_exceeded,
            self.does_not_hold,
            self.wall_ms
        );
        for e in &self.entries {
            if !e.holds {
                let _ = writeln!(
                    out,
                    "  FAIL mutant `{}`: status={} detail={}",
                    e.id,
                    e.status,
                    e.detail.as_deref().unwrap_or("")
                );
            } else if let Some(k) = &e.killer_case {
                let _ = writeln!(out, "  kill `{}` by `{k}`", e.id);
            } else {
                let _ = writeln!(out, "  {} `{}`", e.status, e.id);
            }
        }
        out
    }
}

/// Loaded `.kayo` spec project + compiled Wasm Component hooks ready for vector execution.
pub struct LoadedFlowSpec {
    // All vectors share the checked specification. Preserve individual diagnostics
    // by falling back to separate elaboration if any vector fails in the batch.
    vector_tests: std::sync::OnceLock<BTreeMap<String, crate::lang::core_ir::TestDecl>>,
    base_core_cache: std::sync::OnceLock<Option<CoreProgram>>,
    module_sources: std::sync::OnceLock<Option<ModuleSources>>,
    /// Root directory containing `FLOW.toml`.
    pub flow_dir: PathBuf,
    /// Resolved `[spec] entry` path.
    pub entry_path: PathBuf,
    /// Base AST, including the entry module’s self-tests.
    pub base_program: Program,
    /// Loaded live Wasm Component hooks from `kayo.toml` `[hooks.*]`.
    pub wasm_hooks: BTreeMap<String, Arc<WasmHookRuntime>>,
    /// Prepared vectors from `FLOW.toml`.
    pub vectors: Vec<(KayoFlowCaseEntry, Vec<PreparedVector>)>,
}

impl LoadedFlowSpec {
    pub(crate) fn seed_base_core(&self, core: &CoreProgram) {
        let _ = self.base_core_cache.set(Some(core.clone()));
    }

    fn base_core_cached(&self) -> Option<&CoreProgram> {
        self.base_core_cache
            .get_or_init(|| check_and_elaborate(&self.base_program).ok())
            .as_ref()
    }

    /// Source snapshot of the specification; `None` when it cannot be read or no longer matches
    /// the loaded [`Self::base_program`].
    fn module_sources(&self) -> Option<&ModuleSources> {
        self.module_sources
            .get_or_init(|| {
                let entry = spec_entry_file(&self.entry_path).ok()?;
                let (program, sources) = ModuleSources::load(&entry).ok()?;
                (program == self.base_program).then_some(sources)
            })
            .as_ref()
    }

    fn lower_vectors(&self) -> Result<BTreeMap<String, crate::lang::core_ir::TestDecl>, LangError> {
        let mut program = self.base_program.clone();
        program.tests.clear();
        let mut ids = Vec::new();
        for v in self
            .vectors
            .iter()
            .flat_map(|(_, vs)| vs)
            .filter(|v| !v.kayo_test_src.is_empty())
        {
            let Some(mut test) = parse_program(&v.kayo_test_src)?.tests.into_iter().next() else {
                continue;
            };
            // Drivers may use the same local name in multiple source fragments.
            ids.push((v.id.clone(), test.name.clone()));
            test.name = format!("__vector_{}", ids.len());
            program.tests.push(test);
        }
        let core = check_and_elaborate(&program)?;
        Ok(ids
            .into_iter()
            .zip(core.into_data().tests)
            .map(|((id, name), mut t)| {
                t.name = name;
                (id, t)
            })
            .collect())
    }

    /// Source fragments shared by the audit cards and the review ledger.
    #[must_use]
    pub fn self_test_sources(&self) -> Vec<(String, PathBuf, String)> {
        let entry = &self.entry_path;
        let path = if entry.is_dir() || entry.ends_with("kayo.toml") {
            KayoManifest::load(entry).map_or_else(|_| entry.join("main.kayo"), |m| m.entry_path())
        } else {
            entry.clone()
        };
        let src = fs::read_to_string(&path).unwrap_or_default();
        self.base_program
            .tests
            .iter()
            .map(|test| {
                let text = src.get(test.span.start..test.span.end).unwrap_or(&src);
                (
                    format!("spec::{}", test.name),
                    path.clone(),
                    text.to_owned(),
                )
            })
            .collect()
    }
}

/// Load the spec, hooks, and prepared vectors (including live oracle outputs) for `manifest_path`.
///
/// # Errors
///
/// Returns [`LangError`] on manifest, spec, hook, vector-parse, or oracle failure.
pub fn prepare_kayo_flow(
    manifest_path: &Path,
    oracle_cmd_override: Option<&[String]>,
) -> Result<(KayoFlowManifest, LoadedFlowSpec), LangError> {
    let manifest = KayoFlowManifest::load(manifest_path)?;
    adapter::ensure_vector_driver_available(&manifest.spec.driver)?;
    let flow_dir = manifest_path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let entry_path = flow_dir.join(&manifest.spec.entry);
    let (base_program, wasm_hooks) = load_spec_and_hooks(&entry_path, &BTreeMap::new())?;

    let mut ids = std::collections::BTreeSet::new();
    let mut vectors = Vec::with_capacity(manifest.cases.len());
    for prog in &manifest.cases {
        let vec_path = flow_dir.join(&prog.file);
        let oracle = manifest.oracle_for(prog, None).map_err(source::error);
        let mut prepared = if manifest.spec.driver == "source" && !manifest.projection.is_empty() {
            source::prepare(&manifest, prog, &flow_dir, oracle_cmd_override)?
        } else {
            prepare_vectors_for_entry(
                &manifest.spec.driver,
                &manifest.spec.driver_cmd,
                manifest.spec.eval.as_deref(),
                oracle?,
                oracle_cmd_override,
                prog,
                &vec_path,
            )?
        };
        for v in &mut prepared {
            v.limits = manifest.limits_for_projection(prog, manifest.projection_for(v));
            if !ids.insert(v.id.clone()) {
                return Err(source::error(format!("duplicate vector {}", v.id)));
            }
        }
        vectors.push((prog.clone(), prepared));
    }

    Ok((
        manifest,
        LoadedFlowSpec {
            vector_tests: std::sync::OnceLock::new(),
            base_core_cache: std::sync::OnceLock::new(),
            module_sources: std::sync::OnceLock::new(),
            flow_dir,
            entry_path,
            base_program,
            wasm_hooks,
            vectors,
        },
    ))
}

fn is_project(entry_path: &Path) -> bool {
    (entry_path.is_dir() && entry_path.join("kayo.toml").is_file())
        || entry_path.file_name().is_some_and(|n| n == "kayo.toml")
}

fn spec_entry_file(entry_path: &Path) -> Result<PathBuf, LangError> {
    if is_project(entry_path) {
        Ok(KayoManifest::load(entry_path)?.entry_path())
    } else if entry_path.is_dir() {
        Ok(entry_path.join("main.kayo"))
    } else {
        Ok(entry_path.to_path_buf())
    }
}

fn load_spec_and_hooks(
    entry_path: &Path,
    overrides: &BTreeMap<PathBuf, String>,
) -> Result<(Program, BTreeMap<String, Arc<WasmHookRuntime>>), LangError> {
    if is_project(entry_path) {
        let proj = load_project_with_overrides(entry_path, overrides)?;
        let hooks = proj.load_wasm_hooks()?;
        Ok((proj.program, hooks))
    } else {
        let prog = load_program_with_overrides(&spec_entry_file(entry_path)?, overrides)?;
        Ok((prog, BTreeMap::new()))
    }
}

/// Elaborates the specification with `overrides`, reading unmodified modules from the snapshot
/// that [`ModuleSources::digest`] hashed.
fn elaborate_mutant(
    loaded: &LoadedFlowSpec,
    overrides: &BTreeMap<PathBuf, String>,
) -> Result<CoreProgram, LangError> {
    let entry = spec_entry_file(&loaded.entry_path)?;
    let pinned = loaded.module_sources().map(|s| s.pinned(overrides));
    let (_, core) =
        load_and_elaborate_with_overrides(&entry, pinned.as_ref().unwrap_or(overrides))?;
    Ok(core)
}

/// Resolve the spec's source directory: the directory holding the `[spec]` `.kayo` modules.
///
/// For `[spec] entry = ".../kayo.toml"` this is the package module directory (the directory of
/// its `[package] entry`), so `entry = "spec/main.kayo"` resolves to `spec/`. `MUTATIONS.toml`
/// `file` paths and `[spec]` source enumeration are relative to this directory.
#[must_use]
pub fn resolve_spec_root_dir(manifest_path: &Path, manifest: &KayoFlowManifest) -> PathBuf {
    let flow_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let entry_path = flow_dir.join(&manifest.spec.entry);
    if entry_path.is_dir() {
        entry_path
    } else if let Some((_, module_dir)) = spec_package_dirs(manifest_path, manifest) {
        module_dir
    } else {
        entry_path.parent().unwrap_or(flow_dir).to_path_buf()
    }
}

/// Execute a `.kayo` `FLOW.toml` baseline verification across the selected legs and reference oracle.
///
/// # Errors
///
/// Returns [`LangError`] on manifest, spec, leg-name, or vector preparation error.
pub fn run_kayo_flow(
    manifest_path: &Path,
    legs_override: Option<&[CompareLeg]>,
    oracle_cmd_override: Option<&[String]>,
) -> Result<(KayoFlowManifest, LoadedFlowSpec, KayoFlowReport), LangError> {
    run_cached(
        manifest_path,
        legs_override,
        oracle_cmd_override,
        &artifacts::Outcomes::default(),
        None,
    )
}

pub(crate) type NativeCoverage =
    BTreeMap<String, (CanonicalOutcome, crate::lang::coverage::RichCaseCoverage)>;

#[derive(Default)]
pub(crate) struct NativeBatch {
    pub coverage: NativeCoverage,
    pub cache_hit: bool,
}

impl NativeBatch {
    #[cfg(test)]
    pub(crate) fn needs_deferred_search(&self) -> bool {
        !self.cache_hit && self.coverage.is_empty()
    }
}

pub(crate) fn native_coverage_or_fallback(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
    hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: &[NormativeLimits],
    fallback: &str,
) -> Option<Vec<(CanonicalOutcome, crate::lang::coverage::RichCaseCoverage)>> {
    evaluate_native_coverage_with_limits(core, tests, hooks, limits).unwrap_or_else(|err| {
        eprintln!("Native coverage failed, falling back to {fallback}: {err}");
        None
    })
}

/// Run literal calls once for both the Native leg and the coverage witness.
/// Keep inline tests on the baked Native leg and restore the original order.
/// `limits` must have one entry per test.
pub(crate) fn joint_native_batch<'a>(
    core: &CoreProgram,
    tests: &[&'a crate::lang::core_ir::TestDecl],
    hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: &[NormativeLimits],
    case_id: impl Fn(usize) -> String,
    hits: &mut NativeCoverage,
) -> Option<Vec<CanonicalOutcome>> {
    let (calls, inline): (Vec<_>, Vec<_>) = tests
        .iter()
        .copied()
        .enumerate()
        .partition(|(_, t)| crate::lang::compare::supports_native_request(core, t));
    if calls.is_empty() {
        return None;
    }
    let split = |rows: &[(usize, &'a crate::lang::core_ir::TestDecl)]| -> (Vec<_>, Vec<_>) {
        rows.iter().map(|&(i, t)| (t, limits[i])).unzip()
    };
    let (refs, call_limits) = split(&calls);
    let rows = native_coverage_or_fallback(core, &refs, hooks, &call_limits, "ordinary Native")?;
    let mut results = vec![CanonicalOutcome::NotApplicable; tests.len()];
    for ((i, _), (outcome, rc)) in calls.into_iter().zip(rows) {
        hits.insert(case_id(i), (outcome.clone(), rc));
        results[i] = outcome;
    }
    if !inline.is_empty() {
        let (refs, inline_limits) = split(&inline);
        let outcomes = evaluate_batch_with_limits(
            CompareLeg::Native,
            core,
            &refs,
            hooks,
            kore_lean_timeout(KORE_LEAN_TIMEOUT_SECS),
            &inline_limits,
        );
        for ((i, _), outcome) in inline.into_iter().zip(outcomes) {
            results[i] = outcome;
        }
    }
    Some(results)
}

/// Runs the `instrumented` tests through [`joint_native_batch`] and the others through the plain
/// Native batch, so uninstrumented cases contribute neither cost nor coverage.
fn scoped_native_batch(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
    hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: &[NormativeLimits],
    instrumented: &[bool],
    case_id: impl Fn(usize) -> String,
    hits: &mut NativeCoverage,
) -> Vec<CanonicalOutcome> {
    let plain = |rows: &[usize]| {
        let (refs, row_limits): (Vec<_>, Vec<_>) =
            rows.iter().map(|&i| (tests[i], limits[i])).unzip();
        evaluate_batch_with_limits(
            CompareLeg::Native,
            core,
            &refs,
            hooks,
            kore_lean_timeout(KORE_LEAN_TIMEOUT_SECS),
            &row_limits,
        )
    };
    let (inside, outside): (Vec<usize>, Vec<usize>) =
        (0..tests.len()).partition(|&i| instrumented[i]);
    let (refs, row_limits): (Vec<_>, Vec<_>) =
        inside.iter().map(|&i| (tests[i], limits[i])).unzip();
    let joint = joint_native_batch(core, &refs, hooks, &row_limits, |i| case_id(inside[i]), hits);
    let Some(joint) = joint else {
        return plain(&(0..tests.len()).collect::<Vec<_>>());
    };
    if outside.is_empty() {
        return joint;
    }
    let mut results = vec![CanonicalOutcome::NotApplicable; tests.len()];
    for (i, outcome) in inside.into_iter().zip(joint) {
        results[i] = outcome;
    }
    let outcomes = plain(&outside);
    for (i, outcome) in outside.into_iter().zip(outcomes) {
        results[i] = outcome;
    }
    results
}

pub(crate) fn resolved_batch_digest(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
) -> blake3::Hash {
    use crate::lang::core_hash::{canon_core_query, canon_core_test};
    let mut hash = blake3::Hasher::new();
    hash.update(&(tests.len() as u64).to_le_bytes());
    for test in tests {
        hash.update(canon_core_test(test).as_bytes());
    }
    hash.update(&(core.queries.len() as u64).to_le_bytes());
    for query in &core.queries {
        hash.update(canon_core_query(query).as_bytes());
    }
    hash.finalize()
}

/// Digest of each test together with every query, independent of the other tests.
fn resolved_case_digests(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
) -> Vec<blake3::Hash> {
    let queries = resolved_batch_digest(core, &[]);
    tests
        .iter()
        .map(|test| {
            let mut hash = blake3::Hasher::new();
            hash.update(queries.as_bytes());
            hash.update(crate::lang::core_hash::canon_core_test(test).as_bytes());
            hash.finalize()
        })
        .collect()
}

#[expect(
    clippy::large_stack_frames,
    reason = "returns the manifest, loaded spec and report by value"
)]
pub(crate) fn run_cached(
    manifest_path: &Path,
    legs_override: Option<&[CompareLeg]>,
    oracle_cmd_override: Option<&[String]>,
    cache: &artifacts::Outcomes<'_>,
    coverage: Option<&mut NativeBatch>,
) -> Result<(KayoFlowManifest, LoadedFlowSpec, KayoFlowReport), LangError> {
    let started = Instant::now();
    let (manifest, loaded) = prepare_kayo_flow(manifest_path, oracle_cmd_override)?;
    let base_core = check_and_elaborate(&loaded.base_program)?;
    let report = run_prepared(
        manifest_path,
        &manifest,
        &loaded,
        &base_core,
        legs_override,
        oracle_cmd_override.is_some(),
        cache,
        coverage,
        started,
    )?;
    Ok((manifest, loaded, report))
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "evaluate resolved projections against one shared program and restore source order"
)]
pub(crate) fn run_prepared(
    manifest_path: &Path,
    manifest: &KayoFlowManifest,
    loaded: &LoadedFlowSpec,
    base_core: &CoreProgram,
    legs_override: Option<&[CompareLeg]>,
    command_oracle: bool,
    cache: &artifacts::Outcomes<'_>,
    coverage: Option<&mut NativeBatch>,
    started: Instant,
) -> Result<KayoFlowReport, LangError> {
    let legs = legs_override
        .filter(|legs| !legs.is_empty())
        .map_or_else(|| manifest.spec_legs(), <[CompareLeg]>::to_vec);
    // Flatten vectors and resolve each vector's `TestDecl` ONCE up front, then evaluate each leg
    // in single-compile batch mode (compiling `[spec]` ONCE per leg instead of N times!).
    let mut flat_meta = Vec::new();
    // In-domain legs and `[coverage].domain` membership of each vector.
    let mut scopes: Vec<(Vec<CompareLeg>, bool)> = Vec::new();
    let mut resolved_tests: Vec<Result<crate::lang::core_ir::TestDecl, String>> = Vec::new();
    for (entry, vecs) in &loaded.vectors {
        for v in vecs {
            let projection = manifest.projection_for(v);
            let selected = manifest.legs_for_projection(projection, &legs)?;
            let in_domain: Vec<CompareLeg> = selected
                .iter()
                .copied()
                .filter(|leg| manifest.leg_in_domain(entry, projection, *leg))
                .collect();
            scopes.push((in_domain, entry.scope.coverage));
            flat_meta.push((
                v,
                v.pinned_expect.as_deref(),
                CasePins {
                    // A secondary projection without a reference has nothing to fall short of.
                    gap: entry.gap_pin().filter(|_| {
                        v.id == entry.id || v.pinned_expect.is_some() || v.oracle_outcome.is_some()
                    }),
                    waived: entry.waive.is_some(),
                    ends: &manifest.end,
                },
                selected,
            ));
            resolved_tests
                .push(resolve_vector_test(loaded, base_core, v).map_err(|e| e.to_string()));
        }
    }

    let mut per_leg_outputs = BTreeMap::new();
    let hooks_digest = crate::lang::cache::compute_hooks_digest(&loaded.wasm_hooks);
    let active: Vec<_> = CompareLeg::CANONICAL
        .into_iter()
        .chain([CompareLeg::Tooling])
        .filter(|l| flat_meta.iter().any(|m| m.3.contains(l)))
        .collect();
    let jobs = if loaded.wasm_hooks.is_empty() {
        active.len()
    } else {
        1
    };
    let joint = coverage.is_some();
    let results = crate::lang::compare::ordered_workers(active.len(), jobs, |i| {
        let leg = active[i];
        let timeout =
            kore_lean_timeout(manifest.spec_timeout_secs(leg).unwrap_or(KORE_LEAN_TIMEOUT_SECS));
        let mut native = NativeBatch {
            cache_hit: true,
            ..Default::default()
        };
        let selected: Vec<_> = resolved_tests
            .iter()
            .enumerate()
            .filter(|(i, _)| scopes[*i].0.contains(&leg))
            .filter_map(|(i, test)| Some((i, test.as_ref().ok()?)))
            .collect();
        let tests: Vec<_> = selected.iter().map(|(_, t)| *t).collect();
        let limits: Vec<_> = selected.iter().map(|(i, _)| flat_meta[*i].0.limits).collect();
        let mut outputs = vec![CanonicalOutcome::NotApplicable; flat_meta.len()];
        if selected.is_empty() {
            return Ok((leg, outputs, native));
        }
        let mut run = |rows: &[usize]| {
            native.cache_hit = false;
            let (run_tests, run_limits): (Vec<_>, Vec<_>) =
                rows.iter().map(|&row| (tests[row], limits[row])).unzip();
            if leg == CompareLeg::Native && joint {
                let instrumented: Vec<bool> =
                    rows.iter().map(|&row| scopes[selected[row].0].1).collect();
                return scoped_native_batch(
                    base_core,
                    &run_tests,
                    &loaded.wasm_hooks,
                    &run_limits,
                    &instrumented,
                    |idx| flat_meta[selected[rows[idx]].0].0.id.clone(),
                    &mut native.coverage,
                );
            }
            evaluate_batch_with_limits(
                leg,
                base_core,
                &run_tests,
                &loaded.wasm_hooks,
                timeout,
                &run_limits,
            )
        };
        let label = format!("spec.{}", leg.as_str());
        let timer = crate::lang::Profile::start(&label);
        let results = if cache.cache.is_some() {
            let sources: Vec<_> = selected
                .iter()
                .map(|(i, _)| flat_meta[*i].0.kayo_test_src.as_str())
                .collect();
            cache.spec_batch(
                SpecOutcomeKey {
                    leg,
                    base_digest: &base_core.semantic_digest,
                    resolved_digest: resolved_batch_digest(base_core, &tests),
                    driver: &manifest.spec.driver,
                    hooks_digest: &hooks_digest,
                    oracle_timeout_secs: manifest.object_kore_lean_timeout_secs().unwrap_or(0),
                    timeout_secs: timeout.as_secs(),
                    budget: KORE_LEAN_BUDGET,
                    limits: &limits,
                    sources: &sources,
                },
                &resolved_case_digests(base_core, &tests),
                run,
            )?
        } else {
            run(&(0..selected.len()).collect::<Vec<_>>())
        };
        drop(timer);
        if results.len() != selected.len() {
            return Err(source::error(format!(
                "{} batch length mismatch",
                leg.as_str()
            )));
        }
        for ((index, _), value) in selected.into_iter().zip(results) {
            outputs[index] = value;
        }
        Ok((leg, outputs, native))
    });
    let mut coverage = coverage;
    for result in results {
        let (leg, outputs, native) = result?;
        if leg == CompareLeg::Native
            && let Some(batch) = coverage.take()
        {
            *batch = native;
        }
        per_leg_outputs.insert(leg, outputs);
    }

    let mut cases = Vec::with_capacity(flat_meta.len());
    for (pos, (v, explicit_expect, pins, legs)) in flat_meta.into_iter().enumerate() {
        cases.push(if let Err(err_msg) = &resolved_tests[pos] {
            KayoFlowCaseReport::elaboration_error(v, pins.waived, err_msg)
        } else if scopes[pos].0.is_empty() {
            KayoFlowCaseReport::out_of_domain(v, &legs)
        } else {
            grade_vector_leg_outcomes(v, explicit_expect, pins, &legs, &per_leg_outputs, pos)
        });
    }
    let mut start = 0;
    for (entry, vecs) in &loaded.vectors {
        let end = start + vecs.len();
        settle_pinned_entry(entry, &mut cases[start..end]);
        start = end;
    }
    let checks = evaluate_cross_projection_checks(manifest, loaded, &cases);
    let count = |of: fn(&KayoFlowCaseReport) -> bool| cases.iter().filter(|c| of(c)).count();
    let holds = count(|c| c.holds);
    let waived = count(|c| c.waived);
    let gaps = count(|c| c.gap);
    let xpass = count(|c| c.xpass);
    let skipped = count(|c| c.skipped);

    let report = KayoFlowReport {
        manifest: manifest_path.to_path_buf(),
        spec_entry: loaded.entry_path.clone(),
        driver: manifest.spec.driver.clone(),
        oracle: if command_oracle {
            "command".to_owned()
        } else {
            manifest.oracle_label()
        },
        hooks_loaded: loaded.wasm_hooks.keys().cloned().collect(),
        total: cases.len(),
        holds,
        does_not_hold: cases.len() - holds - waived - gaps - xpass - skipped,
        skipped,
        waived,
        gaps,
        xpass,
        wall_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
        cases,
        checks,
    };
    Ok(report)
}

fn canonical_first_leg_outcome(
    case: &KayoFlowCaseReport,
) -> Option<(&str, &ProjectedOutcome, &str)> {
    for leg in CompareLeg::CANONICAL {
        let name = leg.as_str();
        if let (Some(outcome), Some(rendered)) = (case.outcomes.get(name), case.legs.get(name)) {
            return Some((name, outcome, rendered.as_str()));
        }
    }
    case.outcomes
        .iter()
        .find(|(name, _)| name.as_str() != CompareLeg::Tooling.as_str())
        .and_then(|(name, outcome)| {
            Some((name.as_str(), outcome, case.legs.get(name)?.as_str()))
        })
}

fn format_projected_outcome(outcome: &ProjectedOutcome) -> String {
    match outcome {
        ProjectedOutcome::Finished { value } => value.clone(),
        ProjectedOutcome::Refused {
            code,
            phase: Some(RefusalPhase::Static),
        } => format!("refused:static:{code}"),
        ProjectedOutcome::Refused {
            code,
            phase: Some(RefusalPhase::Runtime),
        } => format!("refused:runtime:{code}"),
        ProjectedOutcome::Refused { code, phase: None } => format!("refused:{code}"),
        ProjectedOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
    }
}

fn is_only_incomplete_failure(case: &KayoFlowCaseReport) -> bool {
    if case.xpass {
        return false;
    }
    let mut saw_incomplete = false;
    for verdict in case.leg_verdicts.values() {
        match verdict {
            LegVerdict::Incomplete { .. } => saw_incomplete = true,
            LegVerdict::Disagree { .. }
            | LegVerdict::Error { .. }
            | LegVerdict::SoundnessFault { .. }
            | LegVerdict::NotRun { .. } => return false,
            LegVerdict::Agree
            | LegVerdict::StaticRefusalAgree
            | LegVerdict::GapAgree
            | LegVerdict::NotApplicable => {}
        }
    }
    saw_incomplete
}

fn rendered_projection_outcomes(
    participating: &[(&str, Option<&KayoFlowCaseReport>)],
) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for &(proj_name, report) in participating {
        let rendered = match report {
            None => "<missing>".to_owned(),
            Some(r) => canonical_first_leg_outcome(r)
                .map(|(_, outcome, _)| format_projected_outcome(outcome))
                .or_else(|| {
                    CompareLeg::CANONICAL
                        .into_iter()
                        .find_map(|leg| r.legs.get(leg.as_str()).cloned())
                })
                .or_else(|| r.detail.clone())
                .unwrap_or_else(|| "<no outcome>".to_owned()),
        };
        map.insert(proj_name.to_owned(), rendered);
    }
    map
}

#[expect(
    clippy::too_many_lines,
    reason = "disjoint 6-bucket cross-projection evaluation with phase-transitivity checks"
)]
pub(crate) fn evaluate_cross_projection_checks(
    manifest: &KayoFlowManifest,
    loaded: &LoadedFlowSpec,
    cases: &[KayoFlowCaseReport],
) -> Vec<CrossProjectionCheckResult> {
    if manifest.check.is_empty() {
        return Vec::new();
    }
    let mut entry_slices: Vec<(&KayoFlowCaseEntry, &[PreparedVector], &[KayoFlowCaseReport])> =
        Vec::with_capacity(loaded.vectors.len());
    let mut start = 0;
    for (entry, vecs) in &loaded.vectors {
        let end = start + vecs.len();
        entry_slices.push((entry, vecs.as_slice(), &cases[start..end]));
        start = end;
    }
    manifest
        .check
        .iter()
        .enumerate()
        .map(|(ci, check)| {
            let proj_indices: Vec<(usize, &str)> = check
                .projections
                .iter()
                .filter_map(|name| {
                    let idx = manifest.projection.iter().position(|p| p.name == *name)?;
                    Some((idx, name.as_str()))
                })
                .collect();
            let mut total = 0_usize;
            let mut holds = 0_usize;
            let mut does_not_hold = 0_usize;
            let mut inconclusive = 0_usize;
            let mut soundness_faults = 0_usize;
            let mut gaps = 0_usize;
            let mut case_waived = 0_usize;
            let mut skipped = 0_usize;
            let mut witnesses = Vec::new();

            for &(entry, vecs, entry_cases) in &entry_slices {
                if !entry.scope.check(ci) {
                    continue;
                }
                total += 1;
                let participating: Vec<(&str, Option<&KayoFlowCaseReport>)> = proj_indices
                    .iter()
                    .map(|&(pi, proj_name)| {
                        let report = vecs
                            .iter()
                            .zip(entry_cases)
                            .find(|(v, _)| v.projection == VectorProjection::Named(pi))
                            .map(|(_, r)| r);
                        (proj_name, report)
                    })
                    .collect();

                // 1. Soundness fault in any participating projection -> does_not_hold + soundness_faults.
                let faults: Vec<String> = participating
                    .iter()
                    .filter_map(|&(proj_name, report)| {
                        let r = report?;
                        let mut msgs = Vec::new();
                        for (leg, verdict) in &r.leg_verdicts {
                            if let LegVerdict::SoundnessFault { reason } = verdict {
                                msgs.push(format!(
                                    "projection `{proj_name}` leg `{leg}`: soundness fault: {reason}"
                                ));
                            }
                        }
                        (!msgs.is_empty()).then(|| msgs.join("; "))
                    })
                    .collect();
                if !faults.is_empty() {
                    does_not_hold += 1;
                    soundness_faults += 1;
                    witnesses.push(CrossProjectionWitness {
                        case_id: entry.id.clone(),
                        outcomes: rendered_projection_outcomes(&participating),
                        detail: faults.join("; "),
                    });
                    continue;
                }

                // 2. Any participating projection skipped -> skipped (blocks xpass).
                if participating
                    .iter()
                    .any(|(_, report)| report.is_some_and(|r| r.skipped))
                {
                    skipped += 1;
                    continue;
                }

                // 3. Any missing vector or non-holds/non-gap/non-waived projection.
                let non_ok: Vec<(&str, Option<&KayoFlowCaseReport>)> = participating
                    .iter()
                    .copied()
                    .filter(|(_, report)| {
                        report.is_none_or(|r| !(r.holds || r.gap || r.waived))
                    })
                    .collect();
                if !non_ok.is_empty() {
                    let all_incomplete = non_ok
                        .iter()
                        .all(|(_, report)| report.is_some_and(is_only_incomplete_failure));
                    let details: Vec<String> = non_ok
                        .iter()
                        .map(|&(proj_name, report)| match report {
                            None => format!("projection `{proj_name}` missing vector"),
                            Some(r) => format!(
                                "projection `{proj_name}` did not hold ({})",
                                r.detail.as_deref().unwrap_or("failed")
                            ),
                        })
                        .collect();
                    if all_incomplete {
                        inconclusive += 1;
                    } else {
                        does_not_hold += 1;
                    }
                    witnesses.push(CrossProjectionWitness {
                        case_id: entry.id.clone(),
                        outcomes: rendered_projection_outcomes(&participating),
                        detail: details.join("; "),
                    });
                    continue;
                }

                // 4. Case-level gap -> gaps; case-level waive -> case_waived.
                if entry.gap_pin().is_some()
                    || participating
                        .iter()
                        .any(|(_, report)| report.is_some_and(|r| r.gap))
                {
                    gaps += 1;
                    continue;
                }
                if entry.waive.is_some()
                    || participating
                        .iter()
                        .any(|(_, report)| report.is_some_and(|r| r.waived))
                {
                    case_waived += 1;
                    continue;
                }

                // 5. All participating projections hold -> compare canonical first-leg ProjectedOutcome.
                match check.relation {
                    CheckRelation::Equal => {
                        let mut reference: Option<(&str, ProjectedOutcome)> = None;
                        let mut saw_incomplete = false;
                        let mut incomplete_notes = Vec::new();
                        let mut mismatch: Option<String> = None;

                        for &(proj_name, report) in &participating {
                            let r = report.expect("validated present in step 3");
                            let Some((_, outcome, _)) = canonical_first_leg_outcome(r) else {
                                saw_incomplete = true;
                                incomplete_notes.push(format!(
                                    "projection `{proj_name}` produced no comparable outcome"
                                ));
                                continue;
                            };
                            if let ProjectedOutcome::Incomplete { reason } = outcome {
                                saw_incomplete = true;
                                incomplete_notes.push(format!(
                                    "projection `{proj_name}` incomplete: {reason}"
                                ));
                                continue;
                            }
                            if let Some((ref mut ref_name, ref mut ref_outcome)) = reference {
                                match ref_outcome.compare(outcome) {
                                    Determination::Holds => {
                                        if let (
                                            ProjectedOutcome::Refused { phase, .. },
                                            ProjectedOutcome::Refused { phase: stated, .. },
                                        ) = (ref_outcome, outcome)
                                            && phase.is_none()
                                            && stated.is_some()
                                        {
                                            *phase = *stated;
                                            *ref_name = proj_name;
                                        }
                                    }
                                    Determination::DoesNotHold => {
                                        mismatch.get_or_insert_with(|| {
                                            format!(
                                                "`{ref_name}` ({}) != `{proj_name}` ({})",
                                                format_projected_outcome(ref_outcome),
                                                format_projected_outcome(outcome),
                                            )
                                        });
                                    }
                                    Determination::Inconclusive => {
                                        saw_incomplete = true;
                                    }
                                }
                            } else {
                                reference = Some((proj_name, outcome.clone()));
                            }
                        }

                        if let Some(detail) = mismatch {
                            does_not_hold += 1;
                            witnesses.push(CrossProjectionWitness {
                                case_id: entry.id.clone(),
                                outcomes: rendered_projection_outcomes(&participating),
                                detail,
                            });
                        } else if saw_incomplete {
                            inconclusive += 1;
                            let detail = if incomplete_notes.is_empty() {
                                "incomplete outcome".to_owned()
                            } else {
                                incomplete_notes.join("; ")
                            };
                            witnesses.push(CrossProjectionWitness {
                                case_id: entry.id.clone(),
                                outcomes: rendered_projection_outcomes(&participating),
                                detail,
                            });
                        } else {
                            holds += 1;
                        }
                    }
                }
            }

            let waived = check.waive.is_some()
                && soundness_faults == 0
                && (does_not_hold > 0 || inconclusive > 0);
            let xpass = check.waive.is_some()
                && soundness_faults == 0
                && does_not_hold == 0
                && inconclusive == 0
                && skipped == 0
                && holds > 0;

            CrossProjectionCheckResult {
                name: check.name.clone(),
                description: check.description.clone(),
                relation: check.relation,
                projections: check.projections.clone(),
                waive: check.waive.clone(),
                total,
                holds,
                does_not_hold,
                inconclusive,
                soundness_faults,
                gaps,
                case_waived,
                skipped,
                waived,
                xpass,
                witnesses,
            }
        })
        .collect()
}

/// Execute a `MUTATIONS.toml` campaign over a `.kayo` `FLOW.toml` specification.
///
/// Patches `.kayo` source files purely in memory, re-elaborates, and runs corpus vectors (killer-first
/// unless `full` is set), grading each mutant against its baseline outcomes.
///
/// # Errors
///
/// Returns [`LangError`] on leg parsing error.
pub fn run_kayo_flow_mutations(
    manifest: &KayoFlowManifest,
    loaded: &LoadedFlowSpec,
    baseline: &KayoFlowReport,
    mutations: &[KayoFlowMutationInput],
    legs_override: Option<&[CompareLeg]>,
    full: bool,
) -> Result<KayoFlowMutationReport, LangError> {
    run_kayo_flow_mutations_cached(
        manifest,
        loaded,
        baseline,
        mutations,
        legs_override,
        full,
        None,
        None,
        None,
        None,
    )
}

/// Execute a `MUTATIONS.toml` campaign with optional `CaseDepSet` conic filtering and
/// content-addressed reuse of graded outcomes.
///
/// With `cache`, `toolchain` and `base_table`, a mutant whose resolved sources, baseline and corpus
/// match a stored [`CuratedMutantCacheEntry`] is not elaborated; a changed one replays its
/// [`MutantKillWitness`]. Omit `cache` to re-verify every mutant on `CoreEval`.
///
/// # Errors
///
/// Returns [`LangError`] on leg parsing error.
#[expect(
    clippy::too_many_arguments,
    reason = "optional conic DepSet and ArtifactCache hooks extend run_kayo_flow_mutations cleanly"
)]
pub fn run_kayo_flow_mutations_cached(
    manifest: &KayoFlowManifest,
    loaded: &LoadedFlowSpec,
    baseline: &KayoFlowReport,
    mutations: &[KayoFlowMutationInput],
    legs_override: Option<&[CompareLeg]>,
    full: bool,
    base_table: Option<&CoreDigestTable>,
    case_dep_sets: Option<&BTreeMap<String, CaseDepSet>>,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
) -> Result<KayoFlowMutationReport, LangError> {
    let started = Instant::now();
    let legs = legs_override
        .filter(|legs| !legs.is_empty())
        .map_or_else(|| manifest.spec_legs(), <[CompareLeg]>::to_vec);
    // Use the fastest leg (`CoreEval` if present, else first leg) for killer-first mutation checking.
    let mut_leg = if legs.contains(&CompareLeg::CoreEval) {
        CompareLeg::CoreEval
    } else {
        legs.first().copied().unwrap_or(CompareLeg::CoreEval)
    };

    let base = loaded
        .base_core_cached()
        .ok_or_else(|| LangError::Backend {
            backend: "flow",
            detail: "baseline specification does not elaborate".to_owned(),
        })?;
    let entries = match (cache, toolchain, base_table) {
        (Some(cache), Some(toolchain), Some(table)) if !full => {
            let baseline_by_id: BTreeMap<&str, &KayoFlowCaseReport> =
                baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
            Some(schemata::CuratedEntries {
                cache,
                toolchain,
                baseline,
                baseline_world1: table.world1_digest,
                corpus_digest: baseline_corpus_digest(
                    loaded,
                    Some(base),
                    Some(manifest),
                    &baseline_by_id,
                    mut_leg,
                ),
                leg: mut_leg,
                reuse: true,
            })
        }
        _ => None,
    };
    let mut campaign = schemata::Campaign::prepare(
        base,
        loaded,
        mutations,
        manifest.worker_jobs().unwrap_or(1),
        entries,
    );
    let guide = CandidateGuide::new(loaded, case_dep_sets);
    if !full && mut_leg == CompareLeg::CoreEval {
        campaign.hunt(base, loaded, baseline, mutations, &guide);
    }
    let mut report = grade_curated(
        manifest,
        loaded,
        baseline,
        mutations,
        mut_leg,
        full,
        base_table,
        &guide,
        cache,
        toolchain,
        &campaign,
    );
    report.wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
    Ok(report)
}

#[expect(
    clippy::too_many_arguments,
    reason = "campaign shares witness, coverage and grading context"
)]
pub(crate) fn grade_curated(
    manifest: &KayoFlowManifest,
    loaded: &LoadedFlowSpec,
    baseline: &KayoFlowReport,
    mutations: &[KayoFlowMutationInput],
    mut_leg: CompareLeg,
    full: bool,
    base_table: Option<&CoreDigestTable>,
    guide: &CandidateGuide<'_>,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
    campaign: &schemata::Campaign<'_>,
) -> KayoFlowMutationReport {
    let started = Instant::now();
    let baseline_by_id: BTreeMap<&str, &KayoFlowCaseReport> =
        baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let corpus = BaselineCorpus::new(loaded, None, Some(manifest), &baseline_by_id, mut_leg);
    let kills = match (cache, toolchain, base_table) {
        (Some(cache), Some(toolchain), Some(table)) => Some(KillIndex {
            cache,
            toolchain,
            baseline_world1: table.world1_digest,
            base_world2: World2Digests::from_program(campaign.base),
            corpus: &corpus,
            baseline_by_id: &baseline_by_id,
            leg: mut_leg,
            reuse: campaign.reuses_entries(),
        }),
        _ => None,
    };
    let pinned_refusals = corpus_pinned_static_refusals(loaded);
    let results = crate::lang::compare::ordered_workers(
        mutations.len(),
        schemata::mutant_jobs(manifest.worker_jobs().unwrap_or(1)),
        |i| {
            let m = &mutations[i];
            let unbuilt = |err: &LangError| {
                let (graded, outcome) = classify_unbuilt_mutant(m, err, &pinned_refusals);
                if let Some(outcome) = outcome {
                    campaign.record_curated(i, loaded, m, None, outcome);
                }
                graded
            };
            let fingerprint = match &campaign.curated[i] {
                schemata::CuratedMutant::Cached(record) => {
                    return grade_outcome(m, &record.entry, &pinned_refusals);
                }
                schemata::CuratedMutant::Unbuilt(err) => return unbuilt(err),
                schemata::CuratedMutant::Viable(fingerprint) => fingerprint,
            };
            let patched_core = match campaign.elaborate_curated(loaded, m) {
                Ok(core) => core,
                Err(err) => return unbuilt(&err),
            };
            let (graded, outcome) = eval_single_mutation(
                m,
                loaded,
                &baseline_by_id,
                corpus.digest,
                mut_leg,
                full,
                guide,
                kills.as_ref(),
                &patched_core,
                fingerprint,
                campaign.killers[i],
                campaign.all_killers.get(i).map_or(&[], Vec::as_slice),
                campaign.matrix_complete.get(i).copied().unwrap_or(false),
                &pinned_refusals,
            );
            drop(patched_core);
            if let Some(outcome) = outcome {
                let worlds = (fingerprint.world1_digest, fingerprint.world2_digest);
                campaign.record_curated(i, loaded, m, Some(worlds), outcome);
            }
            graded
        },
    );
    let mut entries = Vec::with_capacity(mutations.len());
    let mut killed = 0_usize;
    let mut static_refused = 0_usize;
    let mut non_viable = 0_usize;
    let mut budget_exceeded = 0_usize;
    let mut survived = 0_usize;
    let mut does_not_hold = 0_usize;

    for entry in results {
        match entry.status.as_str() {
            "killed" => killed += 1,
            "static_refused" => {
                killed += 1;
                static_refused += 1;
            }
            "non_viable" => non_viable += 1,
            "budget_exceeded" => budget_exceeded += 1,
            "survived" => survived += 1,
            _ => {}
        }
        if !entry.holds {
            does_not_hold += 1;
        }
        entries.push(entry);
    }

    KayoFlowMutationReport {
        total: mutations.len() - non_viable,
        killed,
        static_refused,
        non_viable,
        budget_exceeded,
        survived,
        does_not_hold,
        wall_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
        entries,
    }
}

/// Whether a baseline case can kill a mutant on `leg`: it holds, and `leg` or an oracle
/// produced a baseline outcome on it.
fn kills_on(baseline: &KayoFlowCaseReport, leg: CompareLeg) -> bool {
    baseline.holds
        && !matches!(
            baseline.leg_verdicts.get(leg.as_str()),
            Some(LegVerdict::NotApplicable)
        )
        && (baseline.legs.contains_key(leg.as_str()) || baseline.oracle.is_some())
}

/// Case selection and ordering of a mutation hunt.
///
/// `deps` restricts candidates to the cone of the mutant.
/// `spanning` only orders them, so it never changes which mutants are killed.
pub(crate) struct CandidateGuide<'a> {
    deps: Option<&'a BTreeMap<String, CaseDepSet>>,
    spanning: std::collections::BTreeSet<&'a str>,
}

impl<'a> CandidateGuide<'a> {
    /// Derives the spanning set from the declarations that each mutation-grading case executed.
    pub(crate) fn new(
        loaded: &LoadedFlowSpec,
        deps: Option<&'a BTreeMap<String, CaseDepSet>>,
    ) -> Self {
        let grading: std::collections::BTreeSet<&str> = loaded
            .vectors
            .iter()
            .filter(|(entry, _)| entry.grades_mutants())
            .flat_map(|(_, vs)| vs)
            .map(|v| v.id.as_str())
            .collect();
        let mut keys: BTreeMap<&DeclKey, usize> = BTreeMap::new();
        let (ids, footprints): (Vec<&str>, Vec<Vec<usize>>) = deps
            .into_iter()
            .flatten()
            .filter(|(id, _)| grading.contains(id.as_str()))
            .map(|(id, set)| {
                let footprint = set
                    .semantic_deps
                    .keys()
                    .map(|key| {
                        let next = keys.len();
                        *keys.entry(key).or_insert(next)
                    })
                    .collect();
                (id.as_str(), footprint)
            })
            .unzip();
        let picks =
            crate::lang::audit::patterns::greedy_set_cover(&footprints, &[], keys.len());
        Self {
            deps,
            spanning: picks.into_iter().map(|i| ids[i]).collect(),
        }
    }
}

fn curated_candidates(
    m: &KayoFlowMutationInput,
    loaded: &LoadedFlowSpec,
    baseline_by_id: &BTreeMap<&str, &KayoFlowCaseReport>,
    mut_leg: CompareLeg,
    guide: &CandidateGuide<'_>,
    fingerprint: &MutantFingerprint,
) -> Vec<(usize, usize, usize)> {
    // Deterministic candidate ordering: never sort by wall-clock `wall_ms` so killer
    // case identity is 100% reproducible across machines and runs.
    let prefer_comp = m.id.contains("comp")
        || m.overrides.keys().any(|p| {
            let s = p.to_string_lossy();
            s.contains("canon_abi") || s.contains("component") || s.contains("cabi_")
        });
    let mut candidates: Vec<(usize, usize, usize)> = Vec::new();
    for (si, (entry, vecs)) in loaded.vectors.iter().enumerate() {
        if !entry.grades_mutants() {
            continue;
        }
        let is_comp_suite = entry.id.contains("comp")
            || entry.id.contains("resource")
            || entry.id.contains("indirect-option");
        let prio = usize::from(is_comp_suite != prefer_comp);
        for (vi, v) in vecs.iter().enumerate() {
            let Some(base_case) = baseline_by_id.get(v.id.as_str()) else {
                continue;
            };
            if !kills_on(base_case, mut_leg) {
                continue;
            }
            // Conic mutation filter: skip cases provably outside the mutant's reverse
            // dependency cone when `CaseDepSet`s are available on `CoreEval`.
            if mut_leg == CompareLeg::CoreEval
                && let Some(dep_set) = guide.deps.and_then(|deps| deps.get(&v.id))
                && !dep_set.is_affected_by_fingerprint(fingerprint)
            {
                continue;
            }
            let affinity = mutation_priority(m, entry, v);
            let redundant = usize::from(!guide.spanning.contains(v.id.as_str()));
            candidates.push(((affinity * 2 + prio) * 2 + redundant, vi, si));
        }
    }
    candidates.sort_unstable();

    candidates
}

/// Classifies one leg verdict; see [`LegVerdict::kind`].
#[must_use]
pub(crate) const fn leg_verdict_kind(verdict: &LegVerdict) -> VerdictKind {
    verdict.kind()
}

const fn unjudged(verdict: VerdictKind) -> LegJudgment {
    LegJudgment {
        verdict,
        kill_class: Some(KillClass::Inconclusive),
    }
}

/// The soundness fault of `leg` in `case`.
fn soundness_fault(case: &KayoFlowCaseReport, leg: CompareLeg) -> Option<&str> {
    match case.leg_verdicts.get(leg.as_str()) {
        Some(LegVerdict::SoundnessFault { reason }) => Some(reason),
        _ => None,
    }
}

/// Result of comparing one case of a mutant with its baseline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum MutantJudgment {
    /// Whether the case distinguishes the mutant.
    Judged(LegJudgment),
    /// The mutant was checked after its edit and has this soundness fault, which is a defect of
    /// Kayo and decides nothing about the mutant.
    Fault(String),
}

/// Judges whether `mutant` is distinguished from `baseline` on `leg`. A completed run on both
/// sides with differing outcomes is a kill, and so is a soundness fault of a
/// [`MutantCheck::Resealed`] mutant alone, which its edit may have caused. Anything else is
/// inconclusive or a tool error.
#[must_use]
pub(crate) fn mutation_judgment(
    baseline: &KayoFlowCaseReport,
    mutant: &KayoFlowCaseReport,
    leg: CompareLeg,
    check: MutantCheck,
) -> MutantJudgment {
    match (check, soundness_fault(mutant, leg)) {
        (MutantCheck::Elaborated, Some(reason)) => {
            MutantJudgment::Fault(format!("{}: {reason}", mutant.id))
        }
        (MutantCheck::Elaborated, None) | (MutantCheck::Resealed, _) => {
            MutantJudgment::Judged(leg_judgment(baseline, mutant, leg))
        }
    }
}

fn leg_judgment(
    baseline: &KayoFlowCaseReport,
    mutant: &KayoFlowCaseReport,
    leg: CompareLeg,
) -> LegJudgment {
    let name = leg.as_str();
    let completed = |kind: VerdictKind| matches!(kind, VerdictKind::Pass | VerdictKind::Fail);
    let Some(mutant_verdict) = mutant.leg_verdicts.get(name) else {
        return unjudged(VerdictKind::ToolError);
    };
    let kind = leg_verdict_kind(mutant_verdict);
    if !completed(kind) {
        return unjudged(kind);
    }
    if let Some(kind) = baseline.leg_verdicts.get(name).map(leg_verdict_kind)
        && !completed(kind)
    {
        return unjudged(kind);
    }
    if soundness_fault(baseline, leg).is_some() {
        return unjudged(VerdictKind::ToolError);
    }
    if soundness_fault(mutant, leg).is_some() {
        return LegJudgment {
            verdict: VerdictKind::Fail,
            kill_class: Some(KillClass::ValueDiff),
        };
    }
    let before = if baseline.legs.contains_key(name) {
        baseline.outcome(name).cloned()
    } else {
        baseline.oracle.as_deref().map(ProjectedOutcome::from_text)
    };
    let Some(before) = before else {
        return unjudged(VerdictKind::NotEvaluated);
    };
    let Some(after) = mutant.outcome(name) else {
        return unjudged(VerdictKind::ToolError);
    };
    if mutant_budget_reason(mutant, leg).is_some()
        && mutant_budget_reason(baseline, leg).is_none()
    {
        return unjudged(VerdictKind::Inconclusive);
    }
    match before.compare(after) {
        Determination::Holds => LegJudgment {
            verdict: VerdictKind::Pass,
            kill_class: Some(KillClass::Survived),
        },
        Determination::DoesNotHold => LegJudgment {
            verdict: VerdictKind::Fail,
            kill_class: Some(KillClass::ValueDiff),
        },
        Determination::Inconclusive => unjudged(VerdictKind::Inconclusive),
    }
}

/// Why a case does not decide whether a mutant changed its outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Unjudged {
    /// The graded status of a run without a comparable outcome.
    Undecided(&'static str),
    /// A [`MutantJudgment::Fault`].
    Fault(String),
}

fn mutation_changed(
    baseline: &KayoFlowCaseReport,
    mutant: &KayoFlowCaseReport,
    leg: CompareLeg,
    check: MutantCheck,
) -> Result<bool, Unjudged> {
    let judgment = match mutation_judgment(baseline, mutant, leg, check) {
        MutantJudgment::Judged(judgment) => judgment,
        MutantJudgment::Fault(reason) => return Err(Unjudged::Fault(reason)),
    };
    if judgment.is_kill() {
        return Ok(true);
    }
    match judgment.verdict {
        VerdictKind::Pass | VerdictKind::Waived | VerdictKind::Fail => Ok(false),
        VerdictKind::Inconclusive => Err(Unjudged::Undecided("incomplete")),
        VerdictKind::ToolError => Err(Unjudged::Undecided("error")),
        VerdictKind::NotEvaluated => Err(Unjudged::Undecided("not_run")),
    }
}

/// Static refusal codes the corpus pins as expected outcomes (`expect` or a static oracle).
fn corpus_pinned_static_refusals(loaded: &LoadedFlowSpec) -> std::collections::BTreeSet<String> {
    loaded
        .vectors
        .iter()
        .filter(|(entry, _)| entry.grades_mutants())
        .flat_map(|(_, vecs)| vecs.iter())
        .flat_map(|v| {
            [v.pinned_expect.as_deref(), v.oracle_outcome.as_deref()]
                .into_iter()
                .flatten()
                .filter_map(move |outcome| {
                    let (code, phase) = crate::lang::compare::parse_refusal(outcome)?;
                    (phase.or(v.oracle_phase) == Some(RefusalPhase::Static))
                        .then(|| code.to_owned())
                })
        })
        .collect()
}

/// The budget named by `outcome`, a refusal code, stop reason, or rendered outcome, if it is an
/// exhausted fuel or depth limit rather than a semantic result.
fn budget_reason(outcome: &str) -> Option<&str> {
    const MARKERS: [&str; 4] = [
        "call-fuel-exhausted",
        "fuel-exhausted",
        "call-depth-limit",
        "budget:",
    ];
    let reason = crate::lang::compare::parse_refusal(outcome).map_or_else(
        || outcome.strip_prefix("incomplete:").unwrap_or(outcome),
        |(code, _)| code,
    );
    MARKERS
        .iter()
        .any(|marker| reason.starts_with(marker))
        .then_some(reason)
}

fn mutant_budget_reason(mutant: &KayoFlowCaseReport, leg: CompareLeg) -> Option<String> {
    mutant
        .outcome(leg.as_str())
        .and_then(ProjectedOutcome::budget_reason)
        .map(str::to_owned)
}

/// Grades a mutant that never reached a vector: a parse failure is a non-viable catalog entry,
/// a checker refusal kills only when the corpus pins its code, and any other error is a tool
/// error, which has no reusable outcome.
fn classify_unbuilt_mutant(
    m: &KayoFlowMutationInput,
    err: &LangError,
    pinned_refusals: &std::collections::BTreeSet<String>,
) -> (KayoFlowMutationEntry, Option<CuratedMutantCacheEntry>) {
    let detail = err.to_string();
    let outcome = match err {
        LangError::Parse { .. } => CuratedMutantCacheEntry::NonViable { detail },
        LangError::Refusal { code, .. } => CuratedMutantCacheEntry::StaticRefused {
            code: (*code).to_owned(),
            detail,
        },
        LangError::Io { .. } | LangError::Backend { .. } => {
            let mut graded = ungraded_entry(m);
            graded.kill_class = Some(kayo_verify::MutantKillClass::Inconclusive(detail.clone()));
            graded.detail = Some(detail);
            return (graded, None);
        }
    };
    (grade_outcome(m, &outcome, pinned_refusals), Some(outcome))
}

fn ungraded_entry(m: &KayoFlowMutationInput) -> KayoFlowMutationEntry {
    KayoFlowMutationEntry {
        id: m.id.clone(),
        misunderstanding: m.misunderstanding.clone(),
        status: "error".to_owned(),
        holds: false,
        kill_class: None,
        killer_case: None,
        killer_cases: Vec::new(),
        kill_matrix_complete: false,
        detail: None,
    }
}

/// Grades a fresh or stored outcome against the current expectation and pinned refusal codes.
fn grade_outcome(
    m: &KayoFlowMutationInput,
    outcome: &CuratedMutantCacheEntry,
    pinned_refusals: &std::collections::BTreeSet<String>,
) -> KayoFlowMutationEntry {
    use kayo_verify::MutantKillClass;
    let graded =
        |status: &str, holds, kill_class, kill_matrix_complete, detail| KayoFlowMutationEntry {
            status: status.to_owned(),
            holds,
            kill_class: Some(kill_class),
            kill_matrix_complete,
            detail,
            ..ungraded_entry(m)
        };
    match outcome {
        CuratedMutantCacheEntry::Killed { witness, detail } => {
            let mut killer_cases: std::collections::BTreeSet<String> =
                witness.extra_killer_case_ids.iter().cloned().collect();
            killer_cases.insert(witness.killer_case_id.clone());
            KayoFlowMutationEntry {
                killer_case: Some(witness.killer_case_id.clone()),
                killer_cases: killer_cases.into_iter().collect(),
                ..graded(
                    "killed",
                    !m.expect_survive,
                    MutantKillClass::Killed,
                    witness.kill_matrix_complete,
                    Some(detail.clone()),
                )
            }
        }
        CuratedMutantCacheEntry::StaticRefused { code, detail } => {
            let pinned = pinned_refusals.contains(code);
            let kill_class = MutantKillClass::StaticRefused {
                code: code.clone(),
                pinned,
            };
            if pinned {
                let detail = format!(
                    "statically refused with corpus-pinned code, no vector executed: {detail}"
                );
                graded(
                    "static_refused",
                    !m.expect_survive,
                    kill_class,
                    true,
                    Some(detail),
                )
            } else {
                let detail = format!(
                    "statically refused with code `{code}`, which no corpus case pins: {detail}"
                );
                graded(
                    "static_refused_unpinned",
                    false,
                    kill_class,
                    false,
                    Some(detail),
                )
            }
        }
        CuratedMutantCacheEntry::NonViable { detail } => graded(
            "non_viable",
            false,
            MutantKillClass::NonViable(detail.clone()),
            false,
            Some(format!("mutant does not parse (catalog error): {detail}")),
        ),
        CuratedMutantCacheEntry::Survived => graded(
            "survived",
            m.expect_survive,
            MutantKillClass::Survived,
            true,
            (!m.expect_survive).then(|| "mutant survived all baseline vectors".to_owned()),
        ),
        CuratedMutantCacheEntry::BudgetExceeded { reason, detail } => graded(
            "budget_exceeded",
            false,
            MutantKillClass::BudgetExceeded(reason.clone()),
            false,
            Some(detail.clone()),
        ),
        CuratedMutantCacheEntry::Inconclusive { status, detail } => graded(
            status,
            false,
            MutantKillClass::Inconclusive(status.clone()),
            false,
            Some(detail.clone()),
        ),
        CuratedMutantCacheEntry::SoundnessFault(reason) => graded(
            SOUNDNESS_FAULT,
            false,
            MutantKillClass::Inconclusive(SOUNDNESS_FAULT.to_owned()),
            false,
            Some(reason.clone()),
        ),
    }
}

fn mutation_priority(
    m: &KayoFlowMutationInput,
    entry: &KayoFlowCaseEntry,
    v: &PreparedVector,
) -> usize {
    let refusal = v.oracle_phase == Some(RefusalPhase::Static);
    if m.overrides.keys().any(|p| p.ends_with("check.kayo")) {
        2 * usize::from(!(refusal && entry.id.contains("-refuse-")))
            + usize::from(!v.id.ends_with("::static-check"))
    } else if m.overrides.keys().any(|p| {
        p.file_name()
            .is_some_and(|n| n.to_string_lossy().starts_with("eval"))
    }) {
        2 * usize::from(refusal) + usize::from(v.id.contains("::"))
    } else {
        0
    }
}

/// Computes a content digest over the entire `Holds` non-waived baseline corpus
/// (including live Wasm hooks, canonical World-2 queries, vector projections, canonical test
/// bodies, normative limits, expectations, and baseline outcomes on `leg`). Binding `MutantKillWitnessKey` to this
/// digest isolates corpus edits/reverts in CAS, keeps warm hits 1-eval fast with cold==warm
/// determinism, and immediately invalidates secondary killers whenever any corpus dependency shifts.
pub(crate) fn baseline_corpus_digest(
    loaded: &LoadedFlowSpec,
    base_core: Option<&CoreProgram>,
    manifest: Option<&KayoFlowManifest>,
    baseline_by_id: &BTreeMap<&str, &KayoFlowCaseReport>,
    leg: CompareLeg,
) -> ContentDigest {
    BaselineCorpus::new(loaded, base_core, manifest, baseline_by_id, leg).digest
}

/// Digests of the cases that can kill a mutant on one leg.
struct BaselineCorpus {
    /// See [`baseline_corpus_digest`].
    digest: ContentDigest,
    /// Digest of each case with the hooks, queries and leg that it runs under, by case ID.
    cases: BTreeMap<String, ContentDigest>,
}

impl BaselineCorpus {
    fn new(
        loaded: &LoadedFlowSpec,
        base_core: Option<&CoreProgram>,
        manifest: Option<&KayoFlowManifest>,
        baseline_by_id: &BTreeMap<&str, &KayoFlowCaseReport>,
        leg: CompareLeg,
    ) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(b"kayo-flow:baseline-case-context:v1\0");
        h.update(leg.as_str().as_bytes());
        h.update(b"\0");
        h.update(crate::lang::cache::compute_hooks_digest(&loaded.wasm_hooks).as_bytes());
        h.update(b"\0");
        let resolved_core = base_core.or_else(|| loaded.base_core_cached());
        if let Some(core) = resolved_core {
            let mut queries: Vec<&crate::lang::core_ir::QueryDecl> = core.queries.iter().collect();
            queries.sort_by(|a, b| a.name.cmp(&b.name));
            for q in queries {
                h.update(q.name.as_bytes());
                h.update(b"=");
                h.update(crate::lang::core_hash::canon_core_query(q).as_bytes());
                h.update(b"\0");
            }
        } else {
            let mut queries: Vec<_> = loaded
                .base_program
                .items
                .iter()
                .filter_map(|item| match item {
                    crate::lang::ast::TopItem::Query(q) => Some(q),
                    _ => None,
                })
                .collect();
            queries.sort_by(|a, b| a.name.cmp(&b.name));
            for q in queries {
                h.update(format!("{q:?}").as_bytes());
                h.update(b"\0");
            }
        }
        let context = h.finalize();
        let mut corpus = blake3::Hasher::new();
        corpus.update(b"kayo-flow:baseline-corpus-digest:v4\0");
        corpus.update(context.as_bytes());
        let mut cases = BTreeMap::new();
        let mut rows: Vec<(&PreparedVector, &KayoFlowCaseReport)> = loaded
            .vectors
            .iter()
            .filter(|(entry, _)| entry.grades_mutants())
            .flat_map(|(_, vecs)| vecs.iter())
            .filter_map(|v| {
                let bc = baseline_by_id.get(v.id.as_str()).copied()?;
                kills_on(bc, leg).then_some((v, bc))
            })
            .collect();
        rows.sort_by(|(a, _), (b, _)| a.id.cmp(&b.id));
        for (v, bc) in rows {
            let mut h = blake3::Hasher::new();
            h.update(b"kayo-flow:baseline-case-digest:v1\0");
            h.update(context.as_bytes());
            h.update(v.id.as_bytes());
            h.update(b"\0");
            h.update(v.test_name.as_bytes());
            h.update(b"\0");
            h.update(&v.limits.canonical_bytes());
            h.update(format!("{:?}", v.projection).as_bytes());
            if let VectorProjection::Named(idx) = v.projection
                && let Some(proj) = manifest.and_then(|m| m.projection.get(idx))
            {
                h.update(b":");
                h.update(format!("{proj:?}").as_bytes());
            }
            h.update(b"\0");
            if v.kayo_test_src.is_empty() {
                if let Some(t) = resolved_core
                    .and_then(|core| core.tests.iter().find(|t| t.name == v.test_name))
                {
                    h.update(crate::lang::core_hash::canon_core_test(t).as_bytes());
                } else if let Some(t) = loaded
                    .base_program
                    .tests
                    .iter()
                    .find(|t| t.name == v.test_name)
                {
                    h.update(format!("{t:?}").as_bytes());
                }
            } else {
                h.update(v.kayo_test_src.as_bytes());
            }
            h.update(b"\0");
            if let Some(pin) = &v.pinned_expect {
                h.update(pin.as_bytes());
            }
            h.update(b"\0");
            if let Some(out) = bc.legs.get(leg.as_str()).or(bc.oracle.as_ref()) {
                h.update(out.as_bytes());
            }
            let digest = ContentDigest::from_bytes(*h.finalize().as_bytes());
            corpus.update(digest.as_bytes());
            cases.insert(v.id.clone(), digest);
        }
        Self {
            digest: ContentDigest::from_bytes(*corpus.finalize().as_bytes()),
            cases,
        }
    }

    /// Whether `killer` is still in the corpus with the content under which it killed.
    fn contains(&self, killer: &KillerCase) -> bool {
        self.cases.get(&killer.id) == Some(&killer.digest)
    }
}

/// Known killers of each mutant on one leg, valid across corpus edits that keep the killer.
struct KillIndex<'a> {
    cache: &'a dyn ArtifactCache,
    toolchain: &'a ToolchainId,
    baseline_world1: ContentDigest,
    base_world2: World2Digests,
    corpus: &'a BaselineCorpus,
    baseline_by_id: &'a BTreeMap<&'a str, &'a KayoFlowCaseReport>,
    leg: CompareLeg,
    /// `false` under `--paranoid`: kills are recorded but never proposed.
    reuse: bool,
}

impl KillIndex<'_> {
    fn key(&self, mutant: &MutantFingerprint) -> MutantKillIndexKey<'static> {
        MutantKillIndexKey {
            baseline_world1: self.baseline_world1,
            mutant_world1: mutant.world1_digest,
            world2_delta: mutant.world2_delta(&self.base_world2),
            leg: self.leg.as_str(),
        }
    }

    /// The recorded kill of `mutant` by the first of `candidates` that has one, with the other
    /// recorded killers as extras. It carries no corpus digest, so its kill matrix is not final.
    fn witness<'c>(
        &self,
        mutant_id: &str,
        mutant: &MutantFingerprint,
        candidates: impl Iterator<Item = &'c str>,
    ) -> Option<MutantKillWitness> {
        if !self.reuse {
            return None;
        }
        let kills = MutantCaseKill::current(self.cache, self.toolchain, &self.key(mutant), |k| {
            self.corpus.contains(k)
        })
        .inspect_err(|err| eprintln!("kill index lookup failed, replaying candidates: {err}"))
        .ok()
        .filter(|kills| !kills.is_empty())?;
        let mut known: Vec<&MutantCaseKill> = candidates
            .filter_map(|id| kills.iter().find(|kill| kill.killer.id == id))
            .collect();
        if known.is_empty() {
            return None;
        }
        let first = known.remove(0);
        Some(MutantKillWitness {
            mutant_id: mutant_id.to_owned(),
            baseline_world1_digest: self.baseline_world1,
            mutant_world1_digest: mutant.world1_digest,
            mutant_world2_digest: Some(mutant.world2_digest),
            killer_case_id: first.killer.id.clone(),
            extra_killer_case_ids: known.iter().map(|kill| kill.killer.id.clone()).collect(),
            extra_killers_corpus_digest: None,
            kill_matrix_complete: false,
            leg: self.leg.as_str().to_owned(),
            baseline_outcome: first.baseline_outcome.clone(),
            mutant_outcome: first.mutant_outcome.clone(),
            killer_dep_set_digest: None,
        })
    }

    /// Records verified `(case ID, mutant outcome)` kills of `mutant`, best killer first.
    fn record<'k>(
        &self,
        mutant: &MutantFingerprint,
        kills: impl Iterator<Item = (&'k String, &'k String)>,
    ) {
        let leg = self.leg.as_str();
        let kills: Vec<MutantCaseKill> = kills
            .filter_map(|(id, outcome)| {
                let before = self.baseline_by_id.get(id.as_str())?;
                let kill = MutantCaseKill {
                    killer: KillerCase {
                        id: id.clone(),
                        digest: *self.corpus.cases.get(id)?,
                    },
                    baseline_outcome: before.legs.get(leg).or(before.oracle.as_ref())?.clone(),
                    mutant_outcome: outcome.clone(),
                };
                (kill.baseline_outcome != kill.mutant_outcome).then_some(kill)
            })
            .take(crate::lang::depset::MAX_INDEXED_KILLERS)
            .collect();
        if kills.is_empty() {
            return;
        }
        if let Err(err) =
            MutantCaseKill::record(self.cache, self.toolchain, &self.key(mutant), &kills)
        {
            eprintln!("kill index write failed: {err}");
        }
    }
}

/// Independently verifies proposed secondary killers (from native schemata or an older corpus
/// witness) on `mut_leg` (`CoreEval`) before persisting them as `CoreEval` kill witnesses.
/// Returns `(verified_extras, all_proposals_consistent)`, mapping each extra to its outcome, or the
/// first [`MutantJudgment::Fault`].
///
/// `all_proposals_consistent` becomes `false` both if any native proposal fails to kill on
/// `mut_leg` (false positive) AND if any `CoreEval`-confirmed killer (`primary_id` or a
/// verified `prior_extra`) was absent from `suggested_killers` when `suggested_complete` was
/// claimed (false negative contradicting native completeness).
#[expect(
    clippy::too_many_arguments,
    reason = "independently verifies proposed and prior secondary killers on mut_leg"
)]
fn verify_secondary_killers_on_leg(
    loaded: &LoadedFlowSpec,
    patched_core: &CoreProgram,
    baseline_by_id: &BTreeMap<&str, &KayoFlowCaseReport>,
    mut_leg: CompareLeg,
    primary_id: &str,
    prior_extras: &[String],
    suggested_killers: &[(usize, usize)],
    suggested_complete: bool,
    check: MutantCheck,
) -> Result<(BTreeMap<String, String>, bool), String> {
    let suggested_ids: std::collections::BTreeSet<&str> = suggested_killers
        .iter()
        .filter_map(|&(si, vi)| loaded.vectors.get(si)?.1.get(vi).map(|v| v.id.as_str()))
        .collect();
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    seen.insert(primary_id.to_owned());
    let mut verified: BTreeMap<String, String> = BTreeMap::new();
    let mut all_ok = !suggested_complete || suggested_ids.contains(primary_id);

    let mut check_vector = |v: &PreparedVector, strict_proposal: bool| -> Result<(), String> {
        if !seen.insert(v.id.clone()) {
            return Ok(());
        }
        let Some(base_case) = baseline_by_id.get(v.id.as_str()) else {
            if strict_proposal {
                all_ok = false;
            }
            return Ok(());
        };
        if !base_case.holds {
            return Ok(());
        }
        let res = eval_single_vector(
            loaded,
            patched_core,
            &loaded.wasm_hooks,
            &[mut_leg],
            v,
            v.pinned_expect.as_deref(),
        );
        match mutation_changed(base_case, &res, mut_leg, check) {
            Ok(true) => {
                if !strict_proposal && suggested_complete && !suggested_ids.contains(v.id.as_str())
                {
                    all_ok = false;
                }
                let outcome = res.legs.get(mut_leg.as_str()).cloned().unwrap_or_default();
                verified.insert(v.id.clone(), outcome);
            }
            Ok(false) | Err(Unjudged::Undecided(_)) => {
                if strict_proposal {
                    all_ok = false;
                }
            }
            Err(Unjudged::Fault(reason)) => return Err(reason),
        }
        Ok(())
    };

    for &(si, vi) in suggested_killers {
        if let Some((_, vecs)) = loaded.vectors.get(si)
            && let Some(v) = vecs.get(vi)
        {
            check_vector(v, true)?;
        }
    }
    for id in prior_extras {
        if let Some(v) = loaded
            .vectors
            .iter()
            .flat_map(|(_, vecs)| vecs.iter())
            .find(|v| v.id == *id)
        {
            check_vector(v, false)?;
        }
    }
    Ok((verified, all_ok))
}

#[expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "orders candidate projections deterministically with witness re-verify and conic filtering"
)]
fn eval_single_mutation(
    m: &KayoFlowMutationInput,
    loaded: &LoadedFlowSpec,
    baseline_by_id: &BTreeMap<&str, &KayoFlowCaseReport>,
    corpus_digest: ContentDigest,
    mut_leg: CompareLeg,
    full: bool,
    guide: &CandidateGuide<'_>,
    kills: Option<&KillIndex<'_>>,
    patched_core: &CoreProgram,
    fingerprint: &MutantFingerprint,
    suggested: Option<(usize, usize)>,
    suggested_killers: &[(usize, usize)],
    suggested_complete: bool,
    pinned_refusals: &std::collections::BTreeSet<String>,
) -> (KayoFlowMutationEntry, Option<CuratedMutantCacheEntry>) {
    // Every curated mutant is an edit of the source.
    let check = MutantCheck::Elaborated;
    let faulted = |reason: String| {
        let outcome = CuratedMutantCacheEntry::SoundnessFault(reason);
        (grade_outcome(m, &outcome, pinned_refusals), Some(outcome))
    };
    let ordered = std::cell::LazyCell::new(|| {
        curated_candidates(m, loaded, baseline_by_id, mut_leg, guide, fingerprint)
    });
    // 1-eval MutantKillWitness re-verification: never trust a bare cached boolean —
    // re-evaluate ONLY the recorded killer case on `patched_core` to confirm it still kills.
    // Without a witness for this corpus, a native proposal is as cheap as an indexed killer and
    // does not depend on earlier runs, so the index serves only mutants without one.
    if !full
        && let Some(store) = kills
        && let Some(witness) = MutantKillWitness::lookup(
            store.cache,
            store.toolchain,
            store.baseline_world1,
            fingerprint.world1_digest,
            fingerprint.world2_digest,
            mut_leg.as_str(),
            corpus_digest,
        )
        .inspect_err(|err| {
            eprintln!("mutant witness lookup failed, replaying candidates: {err}");
        })
        .ok()
        .flatten()
        .or_else(|| {
            if suggested.is_some() {
                return None;
            }
            let ids = ordered
                .iter()
                .map(|&(_, vi, si)| loaded.vectors[si].1[vi].id.as_str());
            store.witness(&m.id, fingerprint, ids)
        })
        && let Some(base_case) = baseline_by_id.get(witness.killer_case_id.as_str())
        && base_case.holds
        && let Some(v) = loaded
            .vectors
            .iter()
            .flat_map(|(_, vecs)| vecs.iter())
            .find(|v| v.id == witness.killer_case_id)
    {
        let base_val = base_case
            .legs
            .get(mut_leg.as_str())
            .or(base_case.oracle.as_ref());
        let res = eval_single_vector(
            loaded,
            patched_core,
            &loaded.wasm_hooks,
            &[mut_leg],
            v,
            v.pinned_expect.as_deref(),
        );
        let got_val = res.legs.get(mut_leg.as_str());
        let kills = match mutation_changed(base_case, &res, mut_leg, check) {
            Ok(changed) => changed,
            Err(Unjudged::Undecided(_)) => false,
            Err(Unjudged::Fault(reason)) => return faulted(reason),
        };
        if kills {
            let can_upgrade = !witness.kill_matrix_complete
                && (suggested_complete
                    || suggested_killers.iter().any(|&(si, vi)| {
                        loaded
                            .vectors
                            .get(si)
                            .and_then(|(_, vs)| vs.get(vi))
                            .is_some_and(|sv| {
                                sv.id != witness.killer_case_id
                                    && !witness.extra_killer_case_ids.contains(&sv.id)
                            })
                    }));
            let mut verified = witness;
            // An exact corpus match without a richer schemata matrix is a 1-eval warm hit.
            // Otherwise verify the proposed and prior secondary killers before persisting them.
            if verified.extra_killers_corpus_digest != Some(corpus_digest) || can_upgrade {
                let (extras, proposals_ok) = match verify_secondary_killers_on_leg(
                    loaded,
                    patched_core,
                    baseline_by_id,
                    mut_leg,
                    &v.id,
                    &verified.extra_killer_case_ids,
                    suggested_killers,
                    suggested_complete,
                    check,
                ) {
                    Ok(extras) => extras,
                    Err(reason) => return faulted(reason),
                };
                verified.mutant_world2_digest = Some(fingerprint.world2_digest);
                verified.extra_killer_case_ids = extras.keys().cloned().collect();
                verified.extra_killers_corpus_digest = Some(corpus_digest);
                verified.kill_matrix_complete = suggested_complete && proposals_ok;
                if let Err(err) = verified.store(store.cache, store.toolchain) {
                    eprintln!("mutant witness cache update failed: {err}");
                }
                let primary = got_val.map(|outcome| (&v.id, outcome));
                store.record(fingerprint, primary.into_iter().chain(&extras));
            }
            let outcome = CuratedMutantCacheEntry::Killed {
                witness: Box::new(verified),
                detail: format!("witness-reverified: baseline={base_val:?} vs mutant={got_val:?}"),
            };
            return (grade_outcome(m, &outcome, pinned_refusals), Some(outcome));
        }
    }

    let mut candidates = ordered.clone();
    if let Some((si, vi)) = suggested
        && let Some(pos) = candidates.iter().position(|&(_, v, s)| (s, v) == (si, vi))
    {
        candidates[..=pos].rotate_right(1);
    }

    let mut issue = None;
    let mut killing_hit: Option<(String, String, String, String)> = None;
    let mut full_extra_killers: BTreeMap<String, String> = BTreeMap::new();
    for (_, vi, si) in candidates {
        let (_, vecs) = &loaded.vectors[si];
        let v = &vecs[vi];
        let Some(base_case) = baseline_by_id.get(v.id.as_str()) else {
            continue;
        };
        let base_val = base_case
            .legs
            .get(mut_leg.as_str())
            .or(base_case.oracle.as_ref());
        let res = eval_single_vector(
            loaded,
            patched_core,
            &loaded.wasm_hooks,
            &[mut_leg],
            v,
            v.pinned_expect.as_deref(),
        );
        let got_val = res.legs.get(mut_leg.as_str());
        match mutation_changed(base_case, &res, mut_leg, check) {
            Err(Unjudged::Fault(reason)) => return faulted(reason),
            Err(Unjudged::Undecided(status)) => {
                issue.get_or_insert_with(|| {
                    let detail = format!("{}: {:?}", v.id, res.detail);
                    match mutant_budget_reason(&res, mut_leg) {
                        Some(reason) => CuratedMutantCacheEntry::BudgetExceeded { reason, detail },
                        None => CuratedMutantCacheEntry::Inconclusive {
                            status: status.to_owned(),
                            detail,
                        },
                    }
                });
                continue;
            }
            Ok(false) => continue,
            Ok(true) => {}
        }
        if killing_hit.is_none() {
            killing_hit = Some((
                v.id.clone(),
                format!("baseline={base_val:?} vs mutant={got_val:?}"),
                base_val.cloned().unwrap_or_default(),
                got_val.cloned().unwrap_or_default(),
            ));
        } else {
            full_extra_killers.insert(v.id.clone(), got_val.cloned().unwrap_or_default());
        }
        if !full {
            break;
        }
    }

    let outcome = if let Some((kcase, detail, base_out, mut_out)) = killing_hit {
        let (verified_extras, matrix_complete) = if full {
            (full_extra_killers, issue.is_none())
        } else {
            let (extras, proposals_ok) = match verify_secondary_killers_on_leg(
                loaded,
                patched_core,
                baseline_by_id,
                mut_leg,
                &kcase,
                &[],
                suggested_killers,
                suggested_complete,
                check,
            ) {
                Ok(extras) => extras,
                Err(reason) => return faulted(reason),
            };
            (extras, suggested_complete && proposals_ok && issue.is_none())
        };
        let outcome = CuratedMutantCacheEntry::Killed {
            witness: Box::new(MutantKillWitness {
                mutant_id: m.id.clone(),
                baseline_world1_digest: kills.map_or_else(
                    || ContentDigest::from_bytes([0; 32]),
                    |store| store.baseline_world1,
                ),
                mutant_world1_digest: fingerprint.world1_digest,
                mutant_world2_digest: Some(fingerprint.world2_digest),
                killer_case_id: kcase,
                extra_killer_case_ids: verified_extras.keys().cloned().collect(),
                extra_killers_corpus_digest: Some(corpus_digest),
                kill_matrix_complete: matrix_complete,
                leg: mut_leg.as_str().to_owned(),
                baseline_outcome: base_out,
                mutant_outcome: mut_out,
                killer_dep_set_digest: None,
            }),
            detail,
        };
        if let (Some(store), CuratedMutantCacheEntry::Killed { witness, .. }) = (kills, &outcome) {
            if let Err(err) = witness.store(store.cache, store.toolchain) {
                eprintln!("mutant witness cache write failed: {err}");
            }
            let primary = (&witness.killer_case_id, &witness.mutant_outcome);
            store.record(fingerprint, std::iter::once(primary).chain(&verified_extras));
        }
        outcome
    } else {
        issue.unwrap_or(CuratedMutantCacheEntry::Survived)
    };
    (grade_outcome(m, &outcome, pinned_refusals), Some(outcome))
}

pub(crate) fn resolve_legs(
    manifest_legs: &[String],
) -> Result<Vec<CompareLeg>, LangError> {
    let mut out = Vec::new();
    for raw in manifest_legs {
        let leg = CompareLeg::parse_name(raw).map_err(|msg| LangError::Backend {
            backend: "flow",
            detail: msg,
        })?;
        if !out.contains(&leg) {
            out.push(leg);
        }
    }
    if out.is_empty() {
        out.push(CompareLeg::CoreEval);
    }
    Ok(out)
}

fn eval_single_vector(
    loaded: &LoadedFlowSpec,
    base_core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    legs: &[CompareLeg],
    vec: &PreparedVector,
    explicit_expect: Option<&str>,
) -> KayoFlowCaseReport {
    let started = Instant::now();
    let evaluate = || {
        let test = resolve_vector_test(loaded, base_core, vec)?;
        if legs == [CompareLeg::CoreEval] {
            let outcomes = vec![crate::lang::compare::evaluate_core_test_with_limits(
                base_core, &test, wasm_hooks, vec.limits,
            )?];
            return Ok::<_, LangError>(BTreeMap::from([(CompareLeg::CoreEval, outcomes)]));
        }
        let core = base_core.with_tests(vec![test])?;
        Ok(legs
            .iter()
            .map(|&leg| {
                (
                    leg,
                    vec![evaluate_core_leg_with_limits(
                        leg, &core, wasm_hooks, vec.limits,
                    )],
                )
            })
            .collect())
    };
    let outputs = match evaluate() {
        Ok(outputs) => outputs,
        Err(err) => {
            return KayoFlowCaseReport {
                wall_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
                ..KayoFlowCaseReport::elaboration_error(vec, false, &err.to_string())
            };
        }
    };

    let mut report = grade_vector_leg_outcomes(
        vec,
        explicit_expect,
        CasePins::default(),
        legs,
        &outputs,
        0,
    );
    report.wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
    report
}

fn resolve_vector_test(
    loaded: &LoadedFlowSpec,
    base_core: &CoreProgram,
    vec: &PreparedVector,
) -> Result<crate::lang::core_ir::TestDecl, LangError> {
    if vec.kayo_test_src.is_empty() {
        base_core
            .tests
            .iter()
            .find(|t| t.name == vec.test_name)
            .cloned()
            .ok_or_else(|| LangError::Backend {
                backend: "flow",
                detail: format!("test `{}` not found in spec", vec.test_name),
            })
    } else {
        if let Some(test) = loaded
            .vector_tests
            .get_or_init(|| {
                loaded.lower_vectors().unwrap_or_else(|err| {
                    eprintln!(
                        "vector batch lowering failed, falling back to single vectors: {err}"
                    );
                    BTreeMap::new()
                })
            })
            .get(&vec.id)
        {
            return Ok(test.clone());
        }
        let parsed = parse_program(&vec.kayo_test_src)?;
        let mut program = loaded.base_program.clone();
        program.tests = parsed.tests;
        check_and_elaborate(&program)?
            .into_data()
            .tests
            .into_iter()
            .next()
            .ok_or_else(|| LangError::Backend {
                backend: "flow",
                detail: format!("vector `{}` produced no test block", vec.id),
            })
    }
}

/// Manifest pins that change how a case is graded.
#[derive(Debug, Clone, Copy, Default)]
pub struct CasePins<'a> {
    /// Declared `gap`, when active.
    pub gap: Option<&'a GapPin>,
    /// Whether the case carries a `waive` reason.
    pub waived: bool,
    /// `[[end]]` classifiers of the manifest.
    pub ends: &'a [KayoFlowEndSection],
}

/// Disjoint grade of one vector.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CaseGrade {
    Holds,
    Gap,
    Waived,
    XPass,
    Failed,
}

struct GradedLegs {
    outputs: BTreeMap<String, String>,
    outcomes: BTreeMap<String, ProjectedOutcome>,
    verdicts: BTreeMap<String, LegVerdict>,
    disagreement: Option<String>,
}

/// Grade one vector from a batch against its pins, oracle, or reference output.
#[must_use]
pub fn grade_vector_leg_outcomes(
    vec: &PreparedVector,
    explicit_expect: Option<&str>,
    pins: CasePins<'_>,
    legs: &[CompareLeg],
    per_leg_outputs: &BTreeMap<CompareLeg, Vec<CanonicalOutcome>>,
    pos: usize,
) -> KayoFlowCaseReport {
    let expected = vec.oracle_outcome.as_deref().or(explicit_expect);
    let pin = vec.pinned_expect.as_deref().or(explicit_expect);
    let contradiction = expected.and_then(|oracle| {
        let pin = pin?;
        matches!(judge_oracle(vec, Some(pin), oracle), LegVerdict::Disagree { .. })
            .then(|| format!("pinned expect `{pin}` != oracle `{oracle}`"))
    });
    let reference = pin.or(expected);
    let mut ordered = legs.to_vec();
    ordered.sort_by_key(|leg| (*leg != CompareLeg::CoreEval, *leg == CompareLeg::Tooling));
    let grade_against = |reference: Option<Reference>| {
        grade_legs(vec, reference, &ordered, per_leg_outputs, pos)
    };
    let declared = |text: &str| Reference::Declared(ProjectedOutcome::declared(vec, text));

    let mut graded = grade_against(reference.map(declared));
    let gap = pins.gap.filter(|gap| gap.is_active());
    let fault = ordered.iter().find_map(|leg| {
        let reason = per_leg_outputs.get(leg)?.get(pos)?.soundness_fault()?;
        Some(format!("leg `{}`: soundness fault: {reason}", leg.as_str()))
    });
    let (grade, detail) = if fault.is_some() {
        // Neither a gap nor a waiver covers a defect of Kayo.
        (CaseGrade::Failed, fault)
    } else if gap.is_none() && !pins.waived {
        let detail = contradiction.or_else(|| graded.disagreement.take());
        let grade = if detail.is_none() {
            CaseGrade::Holds
        } else {
            CaseGrade::Failed
        };
        (grade, detail)
    } else {
        let observed = first_leg_outcome(vec, &ordered, per_leg_outputs, pos);
        // An outcome that a pin declares may be an early stop; any other early stop decides nothing.
        let observed_reference = observed.as_ref().and_then(|(text, outcome)| {
            let outcome = outcome.clone()?;
            let is_declared =
                reference == Some(text.as_str()) || gap.is_some_and(|gap| gap.accepts(text, pins.ends));
            Some(match outcome {
                ProjectedOutcome::Incomplete { .. } if is_declared => declared(text),
                outcome => Reference::Leg(outcome),
            })
        });
        let split = contradiction.or_else(|| match (&observed, &observed_reference) {
            (None, _) => Some("no in-domain leg produced an outcome".to_owned()),
            (Some(_), Some(actual)) => grade_against(Some(actual.clone())).disagreement,
            (Some((text, _)), None) => Some(format!("no comparable outcome: `{text}`")),
        });
        let matches_reference = observed
            .as_ref()
            .and_then(|(_, outcome)| outcome.as_ref())
            .zip(reference)
            .is_some_and(|(actual, text)| declared(text).compare(actual).is_holds());
        let observed = observed.as_ref().map(|(text, _)| text.as_str());
        match (split, observed, gap) {
            (None, Some(_), _) if matches_reference => {
                let detail = if gap.is_some() {
                    "XPass: case declared gap now matches expect — remove gap pin"
                } else {
                    "XPass: waived case now matches expect — remove waive"
                };
                (CaseGrade::XPass, Some(detail.to_owned()))
            }
            (None, Some(actual), Some(gap)) if gap.accepts(actual, pins.ends) => {
                graded = grade_against(observed_reference);
                for (leg, verdict) in &mut graded.verdicts {
                    if leg != CompareLeg::Tooling.as_str()
                        && matches!(verdict, LegVerdict::Agree | LegVerdict::StaticRefusalAgree)
                    {
                        *verdict = LegVerdict::GapAgree;
                    }
                }
                let detail = reference.map_or_else(
                    || format!("declared gap `{actual}`"),
                    |expect| format!("declared gap `{actual}`, expect `{expect}`"),
                );
                (CaseGrade::Gap, Some(detail))
            }
            (split @ Some(_), _, _) if pins.waived => {
                (CaseGrade::Waived, graded.disagreement.take().or(split))
            }
            (_, _, None) => (CaseGrade::Waived, graded.disagreement.take()),
            (split, _, Some(gap)) => {
                graded = grade_against(gap.target(pins.ends).or(reference).map(declared));
                let detail = split.unwrap_or_else(|| {
                    format!(
                        "outcome `{}` is not the declared {gap}",
                        observed.unwrap_or_default()
                    )
                });
                (CaseGrade::Failed, Some(detail))
            }
        }
    };
    KayoFlowCaseReport {
        oracle: expected.map(str::to_owned),
        legs: graded.outputs,
        outcomes: graded.outcomes,
        leg_verdicts: graded.verdicts,
        ..KayoFlowCaseReport::ungraded(vec, detail)
    }
    .with_grade(grade)
}

/// Rendered and typed outcome of the first in-domain leg that ran.
fn first_leg_outcome(
    vec: &PreparedVector,
    ordered: &[CompareLeg],
    per_leg_outputs: &BTreeMap<CompareLeg, Vec<CanonicalOutcome>>,
    pos: usize,
) -> Option<(String, Option<ProjectedOutcome>)> {
    ordered
        .iter()
        .filter(|leg| **leg != CompareLeg::Tooling)
        .filter_map(|leg| per_leg_outputs.get(leg)?.get(pos))
        .find(|raw| {
            !matches!(
                raw,
                CanonicalOutcome::NotApplicable | CanonicalOutcome::NotRun { .. }
            )
        })
        .map(|raw| {
            let text = project_outcome(raw, vec.projection);
            (text, ProjectedOutcome::project(raw, vec.projection))
        })
}

/// What a leg is compared with.
#[derive(Debug, Clone)]
enum Reference {
    /// Outcome stated by a pin or an oracle, which may declare that evaluation stops early.
    Declared(ProjectedOutcome),
    /// Outcome of another leg.
    Leg(ProjectedOutcome),
}

impl Reference {
    const fn outcome(&self) -> &ProjectedOutcome {
        match self {
            Self::Declared(outcome) | Self::Leg(outcome) => outcome,
        }
    }

    fn compare(&self, actual: &ProjectedOutcome) -> Determination {
        match (self, actual) {
            (Self::Declared(pin), ProjectedOutcome::Incomplete { reason })
                if pin.declares_incomplete(reason) =>
            {
                Determination::Holds
            }
            _ => self.outcome().compare(actual),
        }
    }

    /// Records the phase that `actual` states when this reference has none, so that a later leg
    /// refusing in the other phase differs from it.
    fn adopt_phase(&mut self, actual: &ProjectedOutcome) {
        let (Self::Declared(own) | Self::Leg(own)) = self;
        if let (
            ProjectedOutcome::Refused { phase, .. },
            ProjectedOutcome::Refused { phase: stated, .. },
        ) = (own, actual)
        {
            *phase = phase.or(*stated);
        }
    }
}

/// Judges every leg against `reference`, or against the first completed leg when it is `None`.
fn grade_legs(
    vec: &PreparedVector,
    mut reference: Option<Reference>,
    ordered: &[CompareLeg],
    per_leg_outputs: &BTreeMap<CompareLeg, Vec<CanonicalOutcome>>,
    pos: usize,
) -> GradedLegs {
    let mut disagreement: Option<String> = None;
    let mut leg_results = BTreeMap::new();
    let mut leg_outcomes = BTreeMap::new();
    let mut leg_verdicts = BTreeMap::new();
    for &leg in ordered {
        let name = leg.as_str();
        let Some(raw) = per_leg_outputs.get(&leg).and_then(|v| v.get(pos)) else {
            let message = format!("leg `{name}` missing batch outcome");
            disagreement.get_or_insert_with(|| message.clone());
            leg_verdicts.insert(name.to_owned(), LegVerdict::Error { message });
            continue;
        };
        let text = project_outcome(raw, vec.projection);
        let projected = ProjectedOutcome::project(raw, vec.projection);
        let verdict = match &projected {
            None if raw.is_completed() => LegVerdict::Error {
                message: text.clone(),
            },
            None => judge_leg(leg, raw, raw),
            Some(actual) => judge_projected(vec, leg, &mut reference, actual),
        };
        if matches!(
            verdict,
            LegVerdict::Disagree { .. }
                | LegVerdict::Error { .. }
                | LegVerdict::SoundnessFault { .. }
                | LegVerdict::Incomplete { .. }
                | LegVerdict::NotRun { .. }
        ) {
            disagreement.get_or_insert_with(|| format!("leg `{name}`: {verdict:?}"));
        }
        leg_results.insert(name.to_owned(), text);
        leg_outcomes.extend(projected.map(|outcome| (name.to_owned(), outcome)));
        leg_verdicts.insert(name.to_owned(), verdict);
    }
    GradedLegs {
        outputs: leg_results,
        outcomes: leg_outcomes,
        verdicts: leg_verdicts,
        disagreement,
    }
}

/// Judges one projected leg outcome. A completed outcome becomes the reference when there is none.
fn judge_projected(
    vec: &PreparedVector,
    leg: CompareLeg,
    reference: &mut Option<Reference>,
    actual: &ProjectedOutcome,
) -> LegVerdict {
    if let ProjectedOutcome::Incomplete { reason } = actual
        && reference.is_none()
    {
        return LegVerdict::Incomplete {
            reason: reason.clone(),
        };
    }
    let reference = reference.get_or_insert_with(|| Reference::Leg(actual.clone()));
    match reference.compare(actual) {
        Determination::Inconclusive => {
            let ((ProjectedOutcome::Incomplete { reason }, _)
            | (_, ProjectedOutcome::Incomplete { reason })) = (actual, reference.outcome())
            else {
                unreachable!("only an incomplete outcome is inconclusive");
            };
            LegVerdict::Incomplete {
                reason: reason.clone(),
            }
        }
        // Tooling validates grammar artifacts, so its value is not comparable with a test result.
        _ if leg == CompareLeg::Tooling => LegVerdict::Agree,
        Determination::Holds => {
            reference.adopt_phase(actual);
            if vec.oracle_phase == Some(RefusalPhase::Static) {
                LegVerdict::StaticRefusalAgree
            } else {
                LegVerdict::Agree
            }
        }
        Determination::DoesNotHold => LegVerdict::Disagree {
            expected: reference.outcome().to_canonical(),
            actual: actual.to_canonical(),
        },
    }
}

/// Drops `XPass` grades of an entry whose pin is still in use by another of its vectors: the pin
/// covers the whole entry, so it cannot be removed yet.
fn settle_pinned_entry(entry: &KayoFlowCaseEntry, cases: &mut [KayoFlowCaseReport]) {
    if !cases.iter().any(|c| c.gap || c.waived) {
        return;
    }
    let (grade, detail) = if entry.gap_pin().is_some() {
        (CaseGrade::Holds, None)
    } else {
        let detail = "waived with another vector of the same entry".to_owned();
        (CaseGrade::Waived, Some(detail))
    };
    for case in cases.iter_mut().filter(|c| c.xpass) {
        case.set_grade(grade);
        case.detail.clone_from(&detail);
    }
}

fn project_outcome(out: &CanonicalOutcome, proj: VectorProjection) -> String {
    match proj {
        VectorProjection::Raw => match out {
            CanonicalOutcome::Finished { value } => format!("finished:{value}"),
            CanonicalOutcome::Refused { code, phase } => match phase {
                RefusalPhase::Static => format!("refused:static:{code}"),
                RefusalPhase::Runtime => format!("refused:runtime:{code}"),
            },
            CanonicalOutcome::Error { message } => format!("error:{message}"),
            CanonicalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
            CanonicalOutcome::SoundnessFault { reason } => format!("soundness-fault:{reason}"),
            CanonicalOutcome::NotRun { reason } => format!("not-run:{reason}"),
            CanonicalOutcome::NotApplicable => "not-applicable".to_owned(),
        },
        VectorProjection::Driver(name) => adapter::lookup_vector_driver(name).map_or_else(
            || format!("error:vector driver `{name}` not registered"),
            |drv| drv.project_outcome(out),
        ),
        VectorProjection::SourceOutcome | VectorProjection::Named(_) => project_source_outcome(out),
    }
}

fn project_source_outcome(out: &CanonicalOutcome) -> String {
    match out {
        CanonicalOutcome::Refused { code, .. } => format!("refused:{code}"),
        CanonicalOutcome::Error { message } => format!("error:{message}"),
        CanonicalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
        CanonicalOutcome::SoundnessFault { reason } => format!("soundness-fault:{reason}"),
        CanonicalOutcome::NotRun { reason } => format!("not-run:{reason}"),
        CanonicalOutcome::NotApplicable => "not-applicable".to_owned(),
        CanonicalOutcome::Finished { value } => {
            if let Some(inner) =
                unwrap_ctor_str(value, "Ok").or_else(|| unwrap_result_str(value, "ok"))
            {
                format!("ok:{inner}")
            } else if let Some(code) =
                unwrap_ctor_str(value, "Refused").or_else(|| unwrap_result_str(value, "err"))
            {
                if let Some(reason) = code.strip_prefix("incomplete:") {
                    format!("incomplete:{reason}")
                } else {
                    format!("refused:{code}")
                }
            } else if let Some(reason) = unwrap_ctor_str(value, "Incomplete") {
                format!("incomplete:{reason}")
            } else if let Some(s) = unwrap_plain_str(value) {
                s
            } else {
                format!("ok:{value}")
            }
        }
    }
}

fn unwrap_plain_str(val: &str) -> Option<String> {
    let inner = val.strip_prefix("str(\"")?.strip_suffix("\")")?;
    Some(unescape_canonical_str(inner))
}

fn unwrap_result_str(val: &str, tag: &str) -> Option<String> {
    let prefix = format!("{tag}(str(\"");
    let inner = val.strip_prefix(&prefix)?.strip_suffix("\"))")?;
    Some(unescape_canonical_str(inner))
}

fn unwrap_ctor_str(val: &str, variant: &str) -> Option<String> {
    let body = val.strip_prefix("ctor(")?.strip_suffix(')')?;
    let (_, rest) = body.split_once("::")?;
    let prefix = format!("{variant}(str(\"");
    let inner = rest.strip_prefix(&prefix)?.strip_suffix("\"))")?;
    Some(unescape_canonical_str(inner))
}

fn unescape_canonical_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') | None => out.push('\\'),
                Some('"') => out.push('"'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}

pub(super) fn escape_kayo_str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Canonicalize static [`LangError`]s that represent language-level refusals
/// (`LangError::Refusal` or `LangError::Parse`, including desugar-time parse errors)
/// uniformly across CLI, object audit, and fuzzing.
pub(crate) fn canonicalize_static_lang_error(err: &LangError) -> Option<CanonicalOutcome> {
    if let Some(code) = err.refusal_code() {
        Some(CanonicalOutcome::Refused {
            code: code.to_owned(),
            phase: RefusalPhase::Static,
        })
    } else if matches!(err, LangError::Parse { .. }) {
        Some(CanonicalOutcome::Refused {
            code: "parse-error".to_owned(),
            phase: RefusalPhase::Static,
        })
    } else {
        None
    }
}

fn eval_kayo_dsl_oracle(src: &str) -> Result<(String, Option<RefusalPhase>), LangError> {
    let fault = |reason: String| LangError::Backend {
        backend: "flow",
        detail: format!("the oracle has a soundness fault: {reason}"),
    };
    let prog = match parse_program(src) {
        Ok(p) => p,
        Err(ref err) => {
            if let Some(CanonicalOutcome::Refused { code, phase }) =
                canonicalize_static_lang_error(err)
            {
                return Ok((format!("refused:{code}"), Some(phase)));
            }
            return Ok((
                format!("refused:parse-error:{err}"),
                Some(RefusalPhase::Static),
            ));
        }
    };
    let core = match check_and_elaborate(&prog) {
        Ok(c) => c,
        Err(ref err) => {
            if let Some(CanonicalOutcome::Refused { code, phase }) =
                canonicalize_static_lang_error(err)
            {
                return Ok((format!("refused:{code}"), Some(phase)));
            }
            return Ok((
                format!("refused:check-error:{err}"),
                Some(RefusalPhase::Static),
            ));
        }
    };
    let core = match core.executable() {
        Ok(closed) => closed,
        Err(err) => {
            return Ok((
                format!("refused:check-error:{err}"),
                Some(RefusalPhase::Static),
            ));
        }
    };
    if core.tests.len() <= 1 {
        return Ok(match eval_program(core) {
            crate::lang::core_eval::EvalOutcome::Finished(v) => {
                if let Some(test) = core.tests.first()
                    && let Err(why) =
                        crate::lang::compare::check_val_against_ty(&v, test.body.ty())
                {
                    return Ok((
                        format!("error:output-type-mismatch:{why}"),
                        Some(RefusalPhase::Runtime),
                    ));
                }
                (
                    format!("ok:{}", crate::lang::compare::canonicalize_val_for(&v, Some(core))),
                    None,
                )
            }
            crate::lang::core_eval::EvalOutcome::Refused(refusal_code) => (
                format!("refused:{refusal_code}"),
                Some(RefusalPhase::Runtime),
            ),
            crate::lang::core_eval::EvalOutcome::Incomplete { reason } => {
                (format!("incomplete:{reason}"), None)
            }
            crate::lang::core_eval::EvalOutcome::SoundnessFault { reason } => {
                return Err(fault(reason));
            }
        });
    }
    let results = crate::lang::core_eval::eval_program_all_tests(core);
    let mut rendered = Vec::with_capacity(results.len());
    for ((_, out), test) in results.into_iter().zip(&core.tests) {
        match out {
            crate::lang::core_eval::EvalOutcome::Finished(v) => {
                if let Err(why) =
                    crate::lang::compare::check_val_against_ty(&v, test.body.ty())
                {
                    return Ok((
                        format!("error:output-type-mismatch:{why}"),
                        Some(RefusalPhase::Runtime),
                    ));
                }
                rendered.push(crate::lang::compare::canonicalize_val_for(&v, Some(core)));
            }
            crate::lang::core_eval::EvalOutcome::Refused(refusal_code) => {
                return Ok((
                    format!("refused:{refusal_code}"),
                    Some(RefusalPhase::Runtime),
                ));
            }
            crate::lang::core_eval::EvalOutcome::Incomplete { reason } => {
                return Ok((format!("incomplete:{reason}"), None));
            }
            crate::lang::core_eval::EvalOutcome::SoundnessFault { reason } => {
                return Err(fault(reason));
            }
        }
    }
    Ok((format!("ok:list([{}])", rendered.join(", ")), None))
}

fn prepare_vectors_for_entry(
    driver: &str,
    driver_cmd: &[String],
    eval_fn: Option<&str>,
    oracle: Option<&SubjectSpec>,
    oracle_cmd_override: Option<&[String]>,
    entry: &KayoFlowCaseEntry,
    vec_path: &Path,
) -> Result<Vec<PreparedVector>, LangError> {
    let oracle_kind = oracle.map_or("none", |s| s.kind.as_str());
    let mut vecs = match driver {
        "kayo-tests" => {
            let test_name = entry.file.to_string_lossy().into_owned();
            vec![PreparedVector {
                id: entry.id.clone(),
                kayo_test_src: String::new(),
                test_name,
                oracle_outcome: entry.expect.clone(),
                oracle_phase: None,
                pinned_expect: entry.expect.clone(),
                projection: VectorProjection::Raw,
                limits: NormativeLimits::DEFAULT,
            }]
        }
        "source" => {
            let raw_src = fs::read_to_string(vec_path).map_err(|e| LangError::Io {
                context: vec_path.display().to_string(),
                detail: e.to_string(),
            })?;
            let fn_name = eval_fn.unwrap_or("eval_source");
            let escaped = escape_kayo_str_lit(&raw_src);
            let (oracle_outcome, oracle_phase) = if matches!(oracle_kind, "kayo-dsl" | "kayo-dsl-eval") {
                let (value, phase) = eval_kayo_dsl_oracle(&raw_src)?;
                (Some(value), phase)
            } else {
                (entry.expect.clone(), None)
            };
            vec![PreparedVector {
                id: entry.id.clone(),
                kayo_test_src: format!("test __vec {{ {fn_name}({escaped}) }}"),
                test_name: "__vec".to_owned(),
                oracle_outcome,
                oracle_phase,
                pinned_expect: entry.expect.clone(),
                projection: VectorProjection::SourceOutcome,
                limits: NormativeLimits::DEFAULT,
            }]
        }
        "command" => {
            adapter::prepare_command_vectors(driver_cmd, &entry.id, vec_path, oracle_kind)?
        }
        other => adapter::resolve_vector_driver(other)?.prepare_vectors(
            &entry.id,
            vec_path,
            oracle_kind,
        )?,
    };

    if let Some(pin) = &entry.expect {
        for v in &mut vecs {
            if v.pinned_expect.is_none() {
                v.pinned_expect = Some(pin.clone());
            }
        }
    }

    // Optional external JSONL command oracle override (`--oracle <cmd>` or a `command` oracle subject).
    let cmd_argv = oracle_cmd_override.or_else(|| {
        oracle
            .filter(|s| s.kind == "command")
            .map(|s| s.cmd.as_slice())
    });
    if let Some(argv) = cmd_argv {
        let raw_input = fs::read_to_string(vec_path).unwrap_or_default();
        for v in &mut vecs {
            let oracle_out = invoke_external_jsonl_oracle_with_timeout(
                argv,
                &v.id,
                vec_path,
                &raw_input,
                query_timeout(oracle),
            )?;
            v.oracle_outcome = Some(oracle_out);
            v.oracle_phase = None;
        }
    }
    Ok(vecs)
}

fn query_timeout(oracle: Option<&SubjectSpec>) -> std::time::Duration {
    oracle
        .and_then(|s| s.time_ms)
        .map_or(EXTERNAL_ORACLE_TIMEOUT, std::time::Duration::from_millis)
}

/// Wall-clock deadline for one external JSONL oracle query.
pub const EXTERNAL_ORACLE_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(60);

/// Largest response an external JSONL oracle may write for one query.
const EXTERNAL_ORACLE_MAX_OUTPUT: usize = 16 * 1024 * 1024;

/// Query an external JSONL reference oracle subprocess (`{"id","file","input"}\n` -> `{"outcome"}\n`).
///
/// The subprocess runs under [`EXTERNAL_ORACLE_TIMEOUT`]; its process group is killed once the
/// deadline elapses.
///
/// # Errors
///
/// Returns [`LangError`] on spawn, I/O, timeout, or JSON protocol failure.
pub fn invoke_external_jsonl_oracle(
    argv: &[String],
    id: &str,
    file: &Path,
    input: &str,
) -> Result<String, LangError> {
    invoke_external_jsonl_oracle_with_timeout(argv, id, file, input, EXTERNAL_ORACLE_TIMEOUT)
}

fn invoke_external_jsonl_oracle_with_timeout(
    argv: &[String],
    id: &str,
    file: &Path,
    input: &str,
    timeout: std::time::Duration,
) -> Result<String, LangError> {
    let (program, cmd_args) = argv.split_first().ok_or_else(|| LangError::Backend {
        backend: "oracle",
        detail: "empty oracle command".to_owned(),
    })?;
    let req = serde_json::json!({
        "id": id,
        "file": file.display().to_string(),
        "input": input,
    });
    let mut line = serde_json::to_string(&req).map_err(|e| LangError::Backend {
        backend: "oracle",
        detail: e.to_string(),
    })?;
    line.push('\n');
    let out = kayo_process::ProcessSpec::new(program)
        .args(cmd_args)
        .stdin_bytes(line)
        .timeout(timeout)
        .max_capture_bytes(EXTERNAL_ORACLE_MAX_OUTPUT)
        .run()
        .map_err(|e| LangError::Backend {
            backend: "oracle",
            detail: format!("oracle `{program}` failed: {e}"),
        })?;
    if !out.success() {
        return Err(LangError::Backend {
            backend: "oracle",
            detail: format!("oracle `{program}` exited with {}", out.status),
        });
    }
    let stdout = out.stdout_lossy();
    let resp_line = stdout.lines().next().unwrap_or_default();
    let parsed: serde_json::Value =
        serde_json::from_str(resp_line.trim()).map_err(|e| LangError::Backend {
            backend: "oracle",
            detail: format!("invalid oracle JSONL response `{resp_line}`: {e}"),
        })?;
    parsed
        .get("outcome")
        .and_then(serde_json::Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| LangError::Backend {
            backend: "oracle",
            detail: format!("oracle response missing string `outcome`: {parsed}"),
        })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MutationsCatalogToml {
    #[serde(default)]
    mutation: Vec<MutationEntryToml>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MutationEntryToml {
    id: String,
    #[serde(default)]
    misunderstanding: String,
    #[serde(default)]
    expect: Option<String>,
    #[serde(default)]
    edit: Vec<MutationEditToml>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MutationEditToml {
    file: String,
    find: String,
    replace: String,
}

/// Load a `MUTATIONS.toml` catalog and build in-memory source overrides against `spec_root`.
///
/// Fails loudly on empty catalogs, duplicate mutation IDs, empty edit lists, no-op
/// edits (`find == replace`), missing `find` patterns, or ambiguous non-unique `find` matches.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, TOML parse, or invalid/ambiguous `find` pattern errors.
#[expect(
    clippy::too_many_lines,
    reason = "loads and strictly validates MUTATIONS.toml with raw and token-sequence matching"
)]
pub fn load_mutations_toml(
    mut_path: &Path,
    spec_root: &Path,
) -> Result<Vec<KayoFlowMutationInput>, LangError> {
    let raw = fs::read_to_string(mut_path).map_err(|e| LangError::Io {
        context: mut_path.display().to_string(),
        detail: e.to_string(),
    })?;
    let catalog: MutationsCatalogToml = toml::from_str(&raw).map_err(|e| LangError::Io {
        context: mut_path.display().to_string(),
        detail: format!("MUTATIONS.toml parse error: {e}"),
    })?;
    if catalog.mutation.is_empty() {
        return Err(LangError::Backend {
            backend: "mutations",
            detail: format!("{} defines zero mutations", mut_path.display()),
        });
    }
    let mut seen_ids = std::collections::BTreeSet::new();
    let mut out = Vec::with_capacity(catalog.mutation.len());
    for entry in catalog.mutation {
        if !seen_ids.insert(entry.id.clone()) {
            return Err(LangError::Backend {
                backend: "mutations",
                detail: format!("duplicate mutation id `{}` in {}", entry.id, mut_path.display()),
            });
        }
        if entry.edit.is_empty() {
            return Err(LangError::Backend {
                backend: "mutations",
                detail: format!("mutation `{}` has zero edits", entry.id),
            });
        }
        let mut by_file: BTreeMap<String, String> = BTreeMap::new();
        for ed in &entry.edit {
            if ed.find.is_empty() || ed.find == ed.replace {
                return Err(LangError::Backend {
                    backend: "mutations",
                    detail: format!(
                        "mutation `{}` has empty or no-op edit in `{}`",
                        entry.id, ed.file
                    ),
                });
            }
            let abs = spec_root.join(&ed.file);
            let cur = if let Some(existing) = by_file.get(&ed.file) {
                existing.clone()
            } else {
                fs::read_to_string(&abs).map_err(|e| LangError::Io {
                    context: abs.display().to_string(),
                    detail: format!("mutation `{}`: {e}", entry.id),
                })?
            };
            let match_count = cur.matches(&ed.find).count();
            match match_count.cmp(&1) {
                std::cmp::Ordering::Equal => {
                    by_file.insert(ed.file.clone(), cur.replacen(&ed.find, &ed.replace, 1));
                }
                std::cmp::Ordering::Greater => {
                    return Err(LangError::Backend {
                        backend: "mutations",
                        detail: format!(
                            "mutation `{}` find pattern matched {match_count} times in `{}` (must be unique)",
                            entry.id, ed.file
                        ),
                    });
                }
                std::cmp::Ordering::Less => {
                    // Whitespace-insensitive token-sequence fallback: formatting changes never
                    // break curated `MUTATIONS.toml` edits while still enforcing strict uniqueness.
                    let token_matches = find_token_sequence_matches(&cur, &ed.find);
                    match token_matches.as_slice() {
                        [(start, end)] => {
                            let mut patched = String::with_capacity(
                                cur.len().saturating_sub(end - start) + ed.replace.len(),
                            );
                            patched.push_str(&cur[..*start]);
                            patched.push_str(&ed.replace);
                            patched.push_str(&cur[*end..]);
                            by_file.insert(ed.file.clone(), patched);
                        }
                        [] => {
                            return Err(LangError::Backend {
                                backend: "mutations",
                                detail: format!(
                                    "mutation `{}` find pattern not found in `{}`",
                                    entry.id, ed.file
                                ),
                            });
                        }
                        many => {
                            return Err(LangError::Backend {
                                backend: "mutations",
                                detail: format!(
                                    "mutation `{}` token-sequence find pattern matched {} times in `{}` (must be unique)",
                                    entry.id,
                                    many.len(),
                                    ed.file
                                ),
                            });
                        }
                    }
                }
            }
        }
        let mut overrides = BTreeMap::new();
        for (rel, patched) in by_file {
            if Path::new(&rel)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
                && let Err(err) = parse_program(&patched)
            {
                return Err(LangError::Backend {
                    backend: "mutations",
                    detail: format!(
                        "mutation `{}` is non-viable: patched `{rel}` does not parse: {err}",
                        entry.id
                    ),
                });
            }
            let abs = spec_root.join(&rel);
            if let Ok(canon) = fs::canonicalize(&abs) {
                overrides.insert(canon, patched.clone());
            }
            overrides.insert(abs, patched);
        }
        out.push(KayoFlowMutationInput {
            id: entry.id,
            misunderstanding: entry.misunderstanding,
            expect_survive: entry
                .expect
                .as_deref()
                .is_some_and(|s| s.eq_ignore_ascii_case("survive")),
            overrides,
        });
    }
    Ok(out)
}

/// Finds every contiguous non-trivia token-sequence occurrence of `needle` inside `haystack`,
/// returning exact `(start_byte, end_byte)` ranges in `haystack`.
///
/// Whitespace, indentation, line breaks, and comments between tokens are ignored so formatting
/// changes never break curated `MUTATIONS.toml` edits, while token spelling stays exact.
fn find_token_sequence_matches(haystack: &str, needle: &str) -> Vec<(usize, usize)> {
    let (Ok(hay_toks), Ok(nee_toks)) = (
        crate::lang::token::lex(haystack),
        crate::lang::token::lex(needle),
    ) else {
        return Vec::new();
    };
    let hay: Vec<_> = hay_toks
        .into_iter()
        .filter(|t| !matches!(t.kind, crate::lang::token::TokenKind::Eof))
        .collect();
    let nee: Vec<&str> = nee_toks
        .iter()
        .filter(|t| !matches!(t.kind, crate::lang::token::TokenKind::Eof))
        .filter_map(|t| needle.get(t.span.start..t.span.end))
        .collect();
    if nee.is_empty() || nee.len() > hay.len() {
        return Vec::new();
    }
    let mut matches = Vec::new();
    for i in 0..=(hay.len() - nee.len()) {
        let ok = nee.iter().enumerate().all(|(j, want)| {
            let sp = hay[i + j].span;
            haystack.get(sp.start..sp.end) == Some(*want)
        });
        if ok {
            let start = hay[i].span.start;
            let end = hay[i + nee.len() - 1].span.end;
            matches.push((start, end));
        }
    }
    matches
}

/// Dynamic coverage accumulated across all corpus vectors in a flow.
#[derive(Debug, Clone, Default)]
pub struct FlowSpecCoverage {
    /// Machine rule hits (`"Machine::rule"` -> count).
    pub rules: BTreeMap<String, usize>,
    /// Function call hits (`"fn_name"` -> count).
    pub fns: BTreeMap<String, usize>,
    /// Grammar production reduction hits (`"grammar::G::Nt -> ..."` -> count).
    pub grammar_prods: BTreeMap<String, usize>,
    /// Per-case dynamic + negative [`CaseDepSet`] witnesses for conic mutation filtering.
    pub case_dep_sets: BTreeMap<String, CaseDepSet>,
    /// Merged dense depth-1 + depth-2 semantic coverage across all credited (`Holds`) cases.
    pub rich: crate::lang::coverage::RichCaseCoverage,
    /// Per-case dense semantic coverage (for witness reporting and coverage-guided fuzzing).
    pub per_case_rich: BTreeMap<String, crate::lang::coverage::RichCaseCoverage>,
}

/// Accumulate dynamic machine rule hits, function call hits, grammar production hits, dense
/// depth-1/depth-2 coverage, and per-case [`CaseDepSet`] witnesses of `base_core` (`[spec]`)
/// across every prepared corpus vector in `loaded`.
#[must_use]
pub fn collect_flow_spec_coverage(
    base_core: &CoreProgram,
    loaded: &LoadedFlowSpec,
) -> FlowSpecCoverage {
    collect_flow_spec_coverage_for_holds(base_core, loaded, None)
}

/// Like [`collect_flow_spec_coverage`], but when `holds_case_ids` is `Some(set)`, credits
/// coverage ONLY from cases whose check determination is `Holds` (Invariant I-4; preserves
/// intentional `expect = "refused:*"` cases that returned their expected refusal).
#[must_use]
pub fn collect_flow_spec_coverage_for_holds(
    base_core: &CoreProgram,
    loaded: &LoadedFlowSpec,
    holds_case_ids: Option<&std::collections::BTreeSet<String>>,
) -> FlowSpecCoverage {
    collect_flow_spec_coverage_for_holds_cached(base_core, loaded, holds_case_ids, None, None)
}

/// Content-addressed, parallel-cold version of [`collect_flow_spec_coverage_for_holds`]:
/// - Builds `Arc<CoverageSchema>` **once** per `base_core` (eliminating `O(N_cases * N_AST)` rebuilds).
/// - Evaluates each vector's `TestDecl` directly against pinned `base_core` (zero World-1 cloning).
/// - When `cache` is `Some`, reuses `CaseRichCoverageWitness` + `CaseDepSet` from CAS so warm runs
///   and unrelated-function edits execute **0** coverage re-evaluations.
/// - Evaluates cold cache misses in parallel across CPU cores (on native hosts) and merges results
///   in deterministic order (Invariant I-5).
#[must_use]
pub fn collect_flow_spec_coverage_for_holds_cached(
    base_core: &CoreProgram,
    loaded: &LoadedFlowSpec,
    holds_case_ids: Option<&std::collections::BTreeSet<String>>,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
) -> FlowSpecCoverage {
    collect_with_native(
        base_core,
        loaded,
        holds_case_ids,
        cache,
        toolchain,
        NativeCoverage::new(),
    )
}

/// Machine-independent coverage cache scope for a spec entry: its path relative to the
/// enclosing repository root (the nearest ancestor holding `.git`), else its file name.
pub(crate) fn spec_scope_id(entry_path: &Path) -> String {
    let absolute =
        std::fs::canonicalize(entry_path).unwrap_or_else(|_| entry_path.to_path_buf());
    let relative = absolute
        .ancestors()
        .skip(1)
        .find(|dir| dir.join(".git").exists())
        .and_then(|root| absolute.strip_prefix(root).ok());
    match relative {
        Some(rel) => rel.to_string_lossy().replace('\\', "/"),
        None => absolute.file_name().map_or_else(
            || absolute.to_string_lossy().replace('\\', "/"),
            |name| name.to_string_lossy().into_owned(),
        ),
    }
}

pub(crate) fn collect_with_native(
    base_core: &CoreProgram,
    loaded: &LoadedFlowSpec,
    holds_case_ids: Option<&std::collections::BTreeSet<String>>,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
    native: NativeCoverage,
) -> FlowSpecCoverage {
    let mut cov = FlowSpecCoverage::default();
    let spec_scope = spec_scope_id(&loaded.entry_path);

    // 1. Resolve tests and check CAS hits first (zero threads spawned on warm cache!).
    let mut resolved: Vec<(String, String, crate::lang::core_ir::TestDecl, NormativeLimits)> =
        Vec::new();
    for (entry, vecs) in &loaded.vectors {
        if !entry.scope.coverage {
            continue;
        }
        for v in vecs {
            if let Some(allowed) = holds_case_ids
                && !allowed.contains(&v.id)
            {
                continue;
            }
            if let Ok(test_decl) = resolve_vector_test(loaded, base_core, v) {
                let cache_id = format!("flow-cov::{spec_scope}::{}", v.id);
                resolved.push((v.id.clone(), cache_id, test_decl, v.limits));
            }
        }
    }

    let mut cases: Vec<_> = resolved
        .iter()
        .map(|(id, key, t, limits)| (id.as_str(), key.as_str(), t, *limits))
        .collect();
    let self_keys: Vec<_> = base_core
        .tests
        .iter()
        .enumerate()
        .map(|(idx, test)| format!("flow-selftest::{spec_scope}::{idx}::{}", test.name))
        .collect();
    cases.extend(
        self_keys
            .iter()
            .zip(&base_core.tests)
            .map(|(key, t)| ("", key.as_str(), t, NormativeLimits::DEFAULT)),
    );
    let per_slot = collect_case_witnesses(
        base_core,
        &cases,
        &loaded.wasm_hooks,
        cache,
        toolchain,
        native,
    );
    for (idx, ((vid, ..), slot)) in cases.into_iter().zip(per_slot).enumerate() {
        let Some((rc, ds)) = slot else {
            continue;
        };
        for (k, &n) in &rc.rule_fired {
            *cov.rules.entry(k.clone()).or_default() += n as usize;
        }
        for (k, &n) in &rc.fn_hits {
            *cov.fns.entry(k.clone()).or_default() += n as usize;
        }
        for (k, &n) in &rc.grammar_label_hits {
            *cov.grammar_prods.entry(k.clone()).or_default() += n as usize;
        }
        cov.rich.merge(&rc);
        if idx < resolved.len() {
            cov.case_dep_sets.insert(vid.to_owned(), ds);
            cov.per_case_rich.insert(vid.to_owned(), rc);
        }
    }
    cov
}

#[expect(
    clippy::too_many_lines,
    reason = "partitions CAS hits vs parallel cold misses and merges deterministically"
)]
pub(crate) fn collect_case_witnesses(
    base_core: &CoreProgram,
    resolved: &[(&str, &str, &crate::lang::core_ir::TestDecl, NormativeLimits)],
    hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
    mut native: NativeCoverage,
) -> Vec<Option<(crate::lang::coverage::RichCaseCoverage, CaseDepSet)>> {
    let base_table = base_core.digest_table();
    let owned_tc;
    let tc = if let Some(t) = toolchain {
        t
    } else {
        owned_tc = ToolchainId::current();
        &owned_tc
    };
    let mut per_slot: Vec<Option<(crate::lang::coverage::RichCaseCoverage, CaseDepSet)>> =
        vec![None; resolved.len()];
    let mut miss_indices: Vec<usize> = Vec::new();
    let hooks_digest = cache
        .map(|_| crate::lang::cache::compute_hooks_digest(hooks))
        .unwrap_or_default();
    let scoped = |case_id: &str| format!("{hooks_digest}::{case_id}");
    let shared_schema = std::sync::OnceLock::new();
    let schema_of = || {
        shared_schema.get_or_init(|| {
            Arc::new(crate::lang::coverage::CoverageSchema::from_program(base_core))
        })
    };
    for (idx, (_, cache_id, test_decl, limits)) in resolved.iter().enumerate() {
        if let Some(c) = cache
            && let Ok(Some((witness, ds))) = crate::lang::depset::lookup_test_rich_coverage_cached(
                base_core,
                &base_table,
                test_decl,
                schema_of(),
                c,
                tc,
                &scoped(cache_id),
                *limits,
            )
            .inspect_err(|err| {
                eprintln!("coverage cache lookup failed for {cache_id}, recomputing: {err}");
            })
        {
            per_slot[idx] = Some((witness.coverage, ds));
        } else {
            miss_indices.push(idx);
        }
    }

    // Reuse joint Native results only after the Holds filter and CAS lookup.
    if !miss_indices.is_empty() {
        let mut joint: BTreeMap<_, _> = miss_indices
            .iter()
            .filter_map(|&idx| native.remove(resolved[idx].0).map(|row| (idx, row)))
            .collect();
        let missing: Vec<_> = miss_indices
            .iter()
            .filter(|&&idx| {
                !joint.contains_key(&idx)
                    && crate::lang::compare::supports_native_request(base_core, resolved[idx].2)
            })
            .copied()
            .collect();
        let (calls, limits): (Vec<_>, Vec<_>) = missing
            .iter()
            .map(|&idx| (resolved[idx].2, resolved[idx].3))
            .unzip();
        if !calls.is_empty()
            && let Some(rows) = native_coverage_or_fallback(base_core, &calls, hooks, &limits, "CoreEval")
        {
            joint.extend(missing.into_iter().zip(rows));
        }
        let mut ready = Vec::new();
        miss_indices.retain(|&idx| {
            let Some((out, rc)) = joint.remove(&idx) else {
                return true;
            };
            let summary = match out {
                CanonicalOutcome::Finished { value } => format!("Finished({value})"),
                CanonicalOutcome::Refused { code, .. } => format!("Refused({code})"),
                _ => return true,
            };
            ready.push((idx, summary, rc, true));
            false
        });
        let eval_miss = |idx: usize| {
            let (_, _, test_decl, limits) = &resolved[idx];
            let (outcome, rc) = crate::lang::core_eval::eval_test_with_schema_and_limits(
                base_core,
                test_decl,
                schema_of(),
                hooks,
                *limits,
            );
            if matches!(
                outcome,
                crate::lang::core_eval::EvalOutcome::Incomplete { .. }
                    | crate::lang::core_eval::EvalOutcome::SoundnessFault { .. }
            ) {
                return None;
            }
            Some((
                idx,
                crate::lang::depset::format_outcome_summary(&outcome),
                rc,
                false,
            ))
        };

        let workers = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(8);
        let computed = kayo_par::map_chunks(&miss_indices, 4, workers, |chunk| {
            chunk.iter().map(|&idx| eval_miss(idx)).collect::<Vec<_>>()
        });

        for (idx, outcome, rc, from_native) in
            ready.into_iter().chain(computed.into_iter().flatten().flatten())
        {
            let (_, cache_id, test_decl, limits) = &resolved[idx];
            let mut ds = build_dep_set_from_rich(base_core, test_decl, &base_table, &rc);
            if from_native {
                retain_static_dependencies(base_core, test_decl, &base_table, &mut ds);
            }
            if let Some(c) = cache
                && let Err(err) = crate::lang::depset::store_coverage_witness(
                    ds.clone(),
                    outcome,
                    rc.clone(),
                    schema_of(),
                    c,
                    tc,
                    &scoped(cache_id),
                    *limits,
                )
            {
                eprintln!("coverage cache write failed for {cache_id}: {err}");
            }
            per_slot[idx] = Some((rc, ds));
        }
    }

    per_slot
}

// Native counters cannot prove that a CoreEval call was unreachable.
// Each root digest includes the full World-1 dependency graph, including recursive SCCs.
fn retain_static_dependencies(
    core: &CoreProgram,
    test: &crate::lang::core_ir::TestDecl,
    table: &CoreDigestTable,
    deps: &mut CaseDepSet,
) {
    for key in observer_refs(core, [test], table) {
        if let Some(def) = table.defs.get(&key) {
            deps.transitive_deps.insert(key, def.transitive);
        }
    }
}

fn observer_refs<'a>(
    core: &CoreProgram,
    tests: impl IntoIterator<Item = &'a crate::lang::core_ir::TestDecl>,
    table: &CoreDigestTable,
) -> std::collections::BTreeSet<DeclKey> {
    let known = table
        .defs
        .keys()
        .cloned()
        .chain(
            core.queries
                .iter()
                .map(|q| (crate::lang::core_ir::DeclNamespace::Query, q.name.clone())),
        )
        .collect();
    crate::lang::core_hash::collect_observer_refs(core, tests, &known)
}

/// Partitions the declarations into those that some vector in `[mutations].domain` reaches and
/// those that none does.
///
/// Every declaration counts as reached when the vectors cannot all be resolved.
fn split_by_vector_cone(
    core: &CoreProgram,
    loaded: &LoadedFlowSpec,
) -> (
    std::collections::BTreeSet<DeclKey>,
    std::collections::BTreeSet<DeclKey>,
) {
    let table = core.digest_table();
    let tests: Result<Vec<_>, _> = loaded
        .vectors
        .iter()
        .filter(|(entry, _)| entry.scope.mutations)
        .flat_map(|(_, vectors)| vectors)
        .map(|v| resolve_vector_test(loaded, core, v))
        .collect();
    let reached = tests
        .ok()
        .map(|tests| table.transitive_closure(&observer_refs(core, &tests, &table)));
    table
        .defs
        .into_keys()
        .partition(|key| reached.as_ref().is_none_or(|keys| keys.contains(key)))
}

fn build_dep_set_from_rich(
    base_core: &CoreProgram,
    test_decl: &crate::lang::core_ir::TestDecl,
    base_table: &crate::lang::core_hash::CoreDigestTable,
    rich_cov: &crate::lang::coverage::RichCaseCoverage,
) -> CaseDepSet {
    let r_hits: BTreeMap<String, usize> = rich_cov
        .rule_fired
        .iter()
        .map(|(k, &n)| (k.clone(), n as usize))
        .collect();
    let f_hits: BTreeMap<String, usize> = rich_cov
        .fn_hits
        .iter()
        .map(|(k, &n)| (k.clone(), n as usize))
        .collect();
    let mut g_hits: BTreeMap<String, usize> = rich_cov
        .grammar_label_hits
        .iter()
        .map(|(k, &n)| (k.clone(), n as usize))
        .collect();
    for (k, &n) in &rich_cov.grammar_parse_hits {
        g_hits.entry(k.clone()).or_insert(n as usize);
    }
    CaseDepSet::from_eval_for_test(base_core, test_decl, base_table, &r_hits, &f_hits, &g_hits)
}

/// Generate automatic surface-AST + Core-IR mutations of `[spec]` (`loaded.base_program`) and
/// test each mutant against the corpus vectors (killer-first!).
#[must_use]
pub fn run_spec_ast_mutations_against_flow(
    base_core: &CoreProgram,
    loaded: &LoadedFlowSpec,
    baseline: &KayoFlowReport,
    cap: usize,
) -> MutationKillReport {
    run_spec_ast_mutations_against_flow_with_coverage(base_core, loaded, baseline, None, cap)
}

/// Like [`run_spec_ast_mutations_against_flow`], using `spec_cov` for `CaseDepSet`-guided
/// `unreached` pruning and "Coverage Lies" detection (`covered_sites ∩ surviving_mutants`).
#[must_use]
pub fn run_spec_ast_mutations_against_flow_with_coverage(
    base_core: &CoreProgram,
    loaded: &LoadedFlowSpec,
    baseline: &KayoFlowReport,
    spec_cov: Option<&FlowSpecCoverage>,
    cap: usize,
) -> MutationKillReport {
    let mut campaign = schemata::Campaign::prepare(base_core, loaded, &[], 1, None);
    campaign.add_auto(loaded, cap);
    let guide = CandidateGuide::new(loaded, spec_cov.map(|c| &c.case_dep_sets));
    campaign.hunt(base_core, loaded, baseline, &[], &guide);
    grade_auto(loaded, baseline, spec_cov, &campaign, None)
}

/// Selects up to `cap` automatic mutants. `inspect` consumes each program before the next one is
/// built, so the campaign keeps only recipes and what `inspect` returns.
pub(crate) fn generate_auto<T>(
    base_core: &CoreProgram,
    loaded: &LoadedFlowSpec,
    cap: usize,
    inspect: &dyn Fn(CoreProgram) -> T,
) -> InspectedMutants<T> {
    let mut mutants = Vec::new();
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut admit = |generated: InspectedMutants<T>| {
        for (tag, mutant) in generated {
            if mutants.len() < cap && seen.insert(tag.clone()) {
                mutants.push((tag, mutant));
            }
        }
        cap - mutants.len()
    };
    // Reserve dedicated slots WITHIN `cap` for symmetric-Purdom `CoreGrammar` auto-mutants
    // (`GGEN-4`) so specs with many functions/machines never starve grammar mutants to zero,
    // while strictly honoring `mutants.len() <= cap`!
    let grammar_cap = if cap >= 2 { (cap / 2).min(4) } else { 0 };
    let mut remaining = admit(grammar_mutants_with(base_core, grammar_cap, inspect));
    if remaining == 0 {
        return mutants;
    }
    // Declarations that the vectors reach use the budget first. Dead declarations get the rest, so
    // the report still lists their mutants as unreached.
    let (reached, dead) = split_by_vector_cone(base_core, loaded);
    for excluded in [&dead, &reached] {
        remaining = admit(surface_mutants_with(
            &loaded.base_program,
            remaining,
            excluded,
            inspect,
        ));
        if remaining == 0 {
            break;
        }
        remaining = admit(core_mutants_with(base_core, cap, excluded, inspect));
    }
    mutants
}

pub(crate) struct AutoWitnesses<'a> {
    pub cache: &'a dyn ArtifactCache,
    pub toolchain: &'a ToolchainId,
    pub base: &'a CoreDigestTable,
    pub manifest: Option<&'a KayoFlowManifest>,
    /// `false` under `--paranoid`: every mutant is re-verified on `CoreEval`.
    pub reuse: bool,
}

impl AutoWitnesses<'_> {
    fn witness(
        &self,
        mutant: &MutantFingerprint,
        corpus_digest: ContentDigest,
    ) -> Option<MutantKillWitness> {
        self.reuse.then(|| self.stored_witness(mutant, corpus_digest))?
    }

    /// Key of the non-kill outcome of `mutant` on exactly the cases in `replayed`.
    ///
    /// Absent with live hooks, which can exhaust limits shared with concurrent calls, so their
    /// outcomes are not a function of the key.
    fn non_kill_key(
        &self,
        loaded: &LoadedFlowSpec,
        mutant: &MutantFingerprint,
        corpus_digest: ContentDigest,
        replayed: &[(usize, usize)],
    ) -> Option<CacheKey> {
        if !loaded.wasm_hooks.is_empty() {
            return None;
        }
        let mut h = blake3::Hasher::new();
        for &(si, vi) in replayed {
            let id = loaded.vectors[si].1[vi].id.as_bytes();
            h.update(&(id.len() as u64).to_le_bytes());
            h.update(id);
        }
        let key = AutoNonKillKey {
            baseline_world1: self.base.world1_digest,
            mutant_world1: mutant.world1_digest,
            mutant_world2: mutant.world2_digest,
            leg: CompareLeg::CoreEval.as_str(),
            corpus_digest,
            replayed_digest: ContentDigest::from_bytes(*h.finalize().as_bytes()),
        };
        Some(key.to_cache_key(self.toolchain.clone()))
    }

    fn stored_witness(
        &self,
        mutant: &MutantFingerprint,
        corpus_digest: ContentDigest,
    ) -> Option<MutantKillWitness> {
        MutantKillWitness::lookup(
            self.cache,
            self.toolchain,
            self.base.world1_digest,
            mutant.world1_digest,
            mutant.world2_digest,
            CompareLeg::CoreEval.as_str(),
            corpus_digest,
        )
        .inspect_err(|err| eprintln!("automatic witness lookup failed: {err}"))
        .ok()?
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "persists verified primary/secondary witness along with corpus digest and completeness flag"
    )]
    fn record(
        &self,
        mutant: &MutantFingerprint,
        tag: &str,
        before: &KayoFlowCaseReport,
        after: &KayoFlowCaseReport,
        extra_killer_case_ids: Vec<String>,
        corpus_digest: ContentDigest,
        kill_matrix_complete: bool,
    ) {
        let leg = CompareLeg::CoreEval.as_str();
        let (Some(baseline), Some(outcome)) = (
            before.legs.get(leg).or(before.oracle.as_ref()),
            after.legs.get(leg),
        ) else {
            return;
        };
        // A run that ignores stored witnesses must not replace a complete matrix with a partial one.
        if !self.reuse
            && !kill_matrix_complete
            && self
                .stored_witness(mutant, corpus_digest)
                .is_some_and(|stored| stored.kill_matrix_complete)
        {
            return;
        }
        let witness = MutantKillWitness {
            mutant_id: tag.to_owned(),
            baseline_world1_digest: self.base.world1_digest,
            mutant_world1_digest: mutant.world1_digest,
            mutant_world2_digest: Some(mutant.world2_digest),
            killer_case_id: before.id.clone(),
            extra_killer_case_ids,
            extra_killers_corpus_digest: Some(corpus_digest),
            kill_matrix_complete,
            leg: leg.to_owned(),
            baseline_outcome: baseline.clone(),
            mutant_outcome: outcome.clone(),
            killer_dep_set_digest: None,
        };
        if let Err(err) = witness.store(self.cache, self.toolchain) {
            eprintln!("automatic witness write failed: {err}");
        }
    }
}

fn auto_candidates(
    loaded: &LoadedFlowSpec,
    baseline_by_id: &BTreeMap<&str, &KayoFlowCaseReport>,
) -> Vec<(usize, usize)> {
    // Order baseline vectors deterministically (never sort by wall_ms).
    let mut candidates: Vec<(usize, usize)> = Vec::new();
    for (si, (entry, vecs)) in loaded.vectors.iter().enumerate() {
        if !entry.grades_mutants() {
            continue;
        }
        for (vi, v) in vecs.iter().enumerate() {
            if let Some(bc) = baseline_by_id.get(v.id.as_str())
                && kills_on(bc, CompareLeg::CoreEval)
            {
                candidates.push((si, vi));
            }
        }
    }
    candidates.sort_unstable();

    candidates
}

/// Candidates whose dependencies `mutant` changes, and whether it changes a declaration that one
/// of them executed. A transitive dependency alone justifies replay, not a coverage hit.
fn mutant_cone(
    loaded: &LoadedFlowSpec,
    spec_cov: Option<&FlowSpecCoverage>,
    candidates: &[(usize, usize)],
    mutant: &MutantFingerprint,
) -> (Vec<(usize, usize)>, bool) {
    let mut reached = false;
    let mut cone = Vec::with_capacity(candidates.len());
    for &(si, vi) in candidates {
        let id = &loaded.vectors[si].1[vi].id;
        if let Some(dep_set) = spec_cov.and_then(|sc| sc.case_dep_sets.get(id)) {
            if !dep_set.is_affected_by_fingerprint(mutant) {
                continue;
            }
            reached = reached
                || dep_set
                    .semantic_deps
                    .iter()
                    .any(|(key, digest)| mutant.semantic_digest(key) != Some(*digest));
        }
        cone.push((si, vi));
    }
    (cone, reached)
}

/// Whether an undecided hook-free `CoreEval` run stops identically on every rerun: it exhausted
/// steps or depth, never wall-clock time or memory.
fn stops_reproducibly(status: &str, mutant: &KayoFlowCaseReport) -> bool {
    status == "incomplete"
        && mutant
            .legs
            .get(CompareLeg::CoreEval.as_str())
            .is_some_and(|text| ExhaustReason::classify(text) == ExhaustReason::Fuel)
}

#[expect(
    clippy::too_many_lines,
    reason = "grades automatic mutants with witness caching, CoreEval verification of secondary killers, and reachability attribution"
)]
pub(crate) fn grade_auto(
    loaded: &LoadedFlowSpec,
    baseline: &KayoFlowReport,
    spec_cov: Option<&FlowSpecCoverage>,
    campaign: &schemata::Campaign<'_>,
    witnesses: Option<&AutoWitnesses<'_>>,
) -> MutationKillReport {
    let baseline_by_id: BTreeMap<&str, &KayoFlowCaseReport> =
        baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let corpus = BaselineCorpus::new(
        loaded,
        None,
        witnesses.and_then(|w| w.manifest),
        &baseline_by_id,
        CompareLeg::CoreEval,
    );
    let corpus_digest = corpus.digest;
    let kills = witnesses.map(|store| KillIndex {
        cache: store.cache,
        toolchain: store.toolchain,
        baseline_world1: store.base.world1_digest,
        base_world2: World2Digests::from_program(campaign.base),
        corpus: &corpus,
        baseline_by_id: &baseline_by_id,
        leg: CompareLeg::CoreEval,
        reuse: store.reuse,
    });
    let spec_label = loaded
        .entry_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("spec")
        .to_owned();

    let candidates = auto_candidates(loaded, &baseline_by_id);
    let mut report = MutationKillReport::default();
    let jobs = if loaded.wasm_hooks.is_empty() { 8 } else { 1 };
    let results = crate::lang::compare::ordered_workers(campaign.auto.len(), jobs, |index| {
        let schemata::AutoMutant {
            tag, fingerprint, ..
        } = &campaign.auto[index];
        let full_tag = format!("{spec_label}::{tag}");
        let (in_cone, any_reached) = mutant_cone(loaded, spec_cov, &candidates, fingerprint);
        let any_replayed = !in_cone.is_empty();
        let cached_witness = witnesses.and_then(|store| store.witness(fingerprint, corpus_digest));
        let non_kill = witnesses.and_then(|store| {
            Some((store, store.non_kill_key(loaded, fingerprint, corpus_digest, &in_cone)?))
        });
        if cached_witness.is_none()
            && let Some((store, key)) = &non_kill
            && store.reuse
            && let Some(outcome) = load_outcome_record(store.cache, key)
        {
            let issue = match outcome {
                AutoNonKill::Survived => None,
                AutoNonKill::Incomplete { detail } => Some(detail),
            };
            return (full_tag, None, Vec::new(), false, any_replayed, any_reached, issue, None);
        }
        let mutated_core = match campaign.elaborate_auto(index) {
            Ok(core) => core,
            Err(err) => {
                let issue = Some(format!("error: {err}"));
                return (full_tag, None, Vec::new(), false, false, false, issue, None);
            }
        };
        let native_killer = campaign.killers[campaign.curated.len() + index];
        let cached_witness = cached_witness.or_else(|| {
            let ids = in_cone
                .iter()
                .map(|&(si, vi)| loaded.vectors[si].1[vi].id.as_str());
            kills
                .as_ref()
                .filter(|_| native_killer.is_none())?
                .witness(&full_tag, fingerprint, ids)
        });
        let check = campaign.auto_check(index);
        let faulted = |tag, reason| {
            (tag, None, Vec::new(), false, false, false, None, Some(reason))
        };
        let mut killed_by_case: Option<String> = None;
        let mut issue = None;
        let mut reproducible = true;
        let cached = cached_witness.as_ref().map(|w| w.killer_case_id.clone());
        let cached_extras: &[String] = cached_witness
            .as_ref()
            .map_or(&[], |w| w.extra_killer_case_ids.as_slice());
        let cached_corpus_ok = cached_witness
            .as_ref()
            .is_some_and(|w| w.extra_killers_corpus_digest == Some(corpus_digest));
        let cached_complete = cached_witness
            .as_ref()
            .is_some_and(|w| w.kill_matrix_complete);
        let cached_candidate = cached.as_ref().and_then(|killer| {
            candidates
                .iter()
                .copied()
                .find(|&(si, vi)| loaded.vectors[si].1[vi].id == *killer)
        });
        let first = if cached_corpus_ok {
            cached_candidate.or(native_killer)
        } else {
            native_killer.or(cached_candidate)
        }
        .filter(|c| in_cone.contains(c));
        let mut primary_pair: Option<(&KayoFlowCaseReport, KayoFlowCaseReport)> = None;
        for (si, vi) in first
            .into_iter()
            .chain(in_cone.iter().copied().filter(|c| Some(*c) != first))
        {
            let (_, vecs) = &loaded.vectors[si];
            let v = &vecs[vi];
            let Some(bc) = baseline_by_id.get(v.id.as_str()) else {
                continue;
            };
            let res = eval_single_vector(
                loaded,
                &mutated_core,
                &loaded.wasm_hooks,
                &[CompareLeg::CoreEval],
                v,
                v.pinned_expect.as_deref(),
            );
            match mutation_changed(bc, &res, CompareLeg::CoreEval, check) {
                Err(Unjudged::Fault(reason)) => return faulted(full_tag, reason),
                Ok(true) => {
                    killed_by_case = Some(v.id.clone());
                    primary_pair = Some((bc, res));
                    break;
                }
                Ok(false) => {}
                Err(Unjudged::Undecided(status)) => {
                    reproducible &= stops_reproducibly(status, &res);
                    issue.get_or_insert_with(|| format!("{status} on {}: {:?}", v.id, res.detail));
                }
            }
        }
        if killed_by_case.is_none()
            && reproducible
            && let Some((store, key)) = &non_kill
        {
            let outcome = issue.clone().map_or(AutoNonKill::Survived, |detail| {
                AutoNonKill::Incomplete { detail }
            });
            store_outcome_record(store.cache, key, &outcome);
        }
        let mut all_killers: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let suggested_complete = campaign
            .matrix_complete
            .get(campaign.curated.len() + index)
            .copied()
            .unwrap_or(false);
        let mut matrix_complete = false;
        if let Some(k) = &killed_by_case {
            let suggested_extras = campaign
                .all_killers
                .get(campaign.curated.len() + index)
                .map_or(&[][..], Vec::as_slice);
            let can_upgrade = !cached_complete
                && (suggested_complete
                    || suggested_extras.iter().any(|&(si, vi)| {
                        loaded
                            .vectors
                            .get(si)
                            .and_then(|(_, vs)| vs.get(vi))
                            .is_some_and(|sv| sv.id != *k && !cached_extras.contains(&sv.id))
                    }));
            let (verified_extras, complete) = if cached_corpus_ok
                && cached.as_ref() == Some(k)
                && !can_upgrade
            {
                // 1-eval warm cache hit with exact corpus digest match and no richer matrix!
                (cached_extras.to_vec(), cached_complete)
            } else {
                let mut prior_all: Vec<String> =
                    Vec::with_capacity(usize::from(cached.is_some()) + cached_extras.len());
                if let Some(prev_primary) = &cached {
                    prior_all.push(prev_primary.clone());
                }
                prior_all.extend(cached_extras.iter().cloned());
                let (extras, proposals_ok) = match verify_secondary_killers_on_leg(
                    loaded,
                    &mutated_core,
                    &baseline_by_id,
                    CompareLeg::CoreEval,
                    k,
                    &prior_all,
                    suggested_extras,
                    suggested_complete,
                    check,
                ) {
                    Ok(extras) => extras,
                    Err(reason) => return faulted(full_tag, reason),
                };
                let all_prior_preserved =
                    prior_all.iter().all(|id| id == k || extras.contains_key(id));
                let comp =
                    (cached_corpus_ok && cached_complete && all_prior_preserved && issue.is_none())
                        || (suggested_complete && proposals_ok && issue.is_none());
                if let (Some(kills), Some((_, res))) = (&kills, primary_pair.as_ref()) {
                    let primary = res.legs.get(CompareLeg::CoreEval.as_str()).map(|out| (k, out));
                    kills.record(fingerprint, primary.into_iter().chain(&extras));
                }
                let extras: Vec<String> = extras.into_keys().collect();
                if let (Some(store), Some((bc, res))) = (witnesses, primary_pair.as_ref()) {
                    store.record(
                        fingerprint,
                        &full_tag,
                        bc,
                        res,
                        extras.clone(),
                        corpus_digest,
                        comp,
                    );
                }
                (extras, comp)
            };
            matrix_complete = complete;
            all_killers.extend(verified_extras);
            all_killers.insert(k.clone());
        }
        (
            full_tag,
            killed_by_case,
            all_killers.into_iter().collect::<Vec<String>>(),
            matrix_complete,
            any_replayed,
            any_reached,
            issue,
            None,
        )
    });
    for (
        full_tag,
        killed_by_case,
        all_killers,
        matrix_complete,
        any_replayed,
        any_reached,
        issue,
        fault,
    ) in results
    {
        report.total += 1;
        if let Some(reason) = fault {
            report.soundness_faults.insert(full_tag, reason);
        } else if let Some(killer) = killed_by_case {
            report.killed += 1;
            report.killed_tags.push(full_tag.clone());
            report.killed_by.push(Some(killer));
            if !all_killers.is_empty() {
                report.killed_by_all.insert(full_tag.clone(), all_killers);
            }
            if matrix_complete {
                report.complete_kill_matrix_tags.insert(full_tag);
            }
        } else if let Some(detail) = issue {
            report.inconclusive.insert(full_tag, detail);
        } else {
            report.survived.push(full_tag.clone());
            if spec_cov.is_some() {
                if any_reached {
                    report.coverage_lies.push(full_tag);
                } else if !any_replayed {
                    report.unreached.push(full_tag);
                }
            }
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::{
        BTreeMap, CanonicalOutcome, CasePins, CompareLeg, GapPin, KayoFlowCaseReport,
        KayoFlowEndSection, KayoFlowManifest, KayoFlowCaseEntry, LegVerdict, NormativeLimits,
        PreparedVector, RefusalPhase, VectorProjection, grade_vector_leg_outcomes,
        invoke_external_jsonl_oracle_with_timeout, settle_pinned_entry,
    };
    use kayo_verify::Determination;
    use std::path::Path;
    use std::time::{Duration, Instant};

    #[cfg(unix)]
    #[test]
    fn external_jsonl_oracle_answers_and_times_out() {
        let argv = |script: &str| vec!["sh".to_owned(), "-c".to_owned(), script.to_owned()];
        let file = Path::new("vec.txt");
        let answered = invoke_external_jsonl_oracle_with_timeout(
            &argv(r#"read -r line; printf '{"outcome":"ok:1"}\n'"#),
            "v",
            file,
            "input",
            Duration::from_secs(20),
        )
        .expect("oracle answers");
        assert_eq!(answered, "ok:1");

        let start = Instant::now();
        let err = invoke_external_jsonl_oracle_with_timeout(
            &argv("read -r line; sleep 30"),
            "v",
            file,
            "input",
            Duration::from_millis(200),
        )
        .expect_err("hung oracle must time out");
        assert!(err.to_string().contains("timed out"), "{err}");
        assert!(start.elapsed() < Duration::from_secs(10));
    }

    #[test]
    fn manifest_classifier_surfaces_toml_parse_errors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let malformed = dir.path().join("hillclimb.toml");
        std::fs::write(&malformed, "[spec\nentry = \"spec.kayo\"\n").expect("write manifest");
        let err = super::is_kayo_flow_manifest(&malformed)
            .expect_err("malformed TOML must not classify as `false`");
        let rendered = err.to_string();
        assert!(rendered.contains("TOML parse error"), "{rendered}");
        assert!(rendered.contains("line 1"), "{rendered}");
        assert!(rendered.contains("column"), "{rendered}");

        let kayo_flow = dir.path().join("FLOW.toml");
        std::fs::write(&kayo_flow, "[spec]\nentry = \"spec.kayo\"\n").expect("write manifest");
        assert!(super::is_kayo_flow_manifest(&kayo_flow).expect("valid manifest"));

        let k_flow = dir.path().join("k-flow.toml");
        std::fs::write(&k_flow, "[spec]\nentry = \"main.k\"\n").expect("write manifest");
        assert!(!super::is_kayo_flow_manifest(&k_flow).expect("valid manifest"));

        let source = dir.path().join("spec.kayo");
        std::fs::write(&source, "fn id(x: Int) -> Int { x }\n").expect("write source");
        assert!(!super::is_kayo_flow_manifest(&source).expect("sources are not manifests"));
        assert!(!super::is_kayo_flow_manifest(dir.path()).expect("directories are not manifests"));
    }

    fn graded(oracle: &str, pin: Option<&str>, spec_value: &str) -> super::KayoFlowCaseReport {
        grade_outcome(
            Some(oracle),
            pin,
            CanonicalOutcome::Finished {
                value: spec_value.to_owned(),
            },
        )
    }

    fn grade_outcome(
        oracle: Option<&str>,
        pin: Option<&str>,
        outcome: CanonicalOutcome,
    ) -> super::KayoFlowCaseReport {
        let vec = PreparedVector {
            id: "pin".to_owned(),
            kayo_test_src: String::new(),
            test_name: "t".to_owned(),
            oracle_outcome: oracle.map(str::to_owned),
            oracle_phase: None,
            pinned_expect: pin.map(str::to_owned),
            projection: VectorProjection::Raw,
            limits: NormativeLimits::DEFAULT,
        };
        let outs = BTreeMap::from([(CompareLeg::CoreEval, vec![outcome])]);
        grade_vector_leg_outcomes(
            &vec,
            pin,
            CasePins::default(),
            &[CompareLeg::CoreEval],
            &outs,
            0,
        )
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn exhausted_wasm_never_persists_or_kills() {
        use crate::lang::cache::{MemoryCache, ToolchainId};
        use crate::lang::compare::evaluate_core_leg_with_hooks;
        use crate::lang::depset::eval_test_rich_coverage_cached;
        use kayo_hooks::{GuestPoolConfig, WasmHookRuntime};
        use std::sync::Arc;

        let program = crate::lang::elaborate_spec(
            "
            effect BusMem { fn read(addr: U16) -> U8; }
            machine Cpu [BusMem] {
                tapes { x: U8 }
                rule step() { x: a => op } where { let op = BusMem::read(0); }
            }
            test t { Cpu::init({ x: 0 }).step().last.tapes.x }
        ",
        )
        .expect("spec");
        let schema = Arc::new(crate::lang::coverage::CoverageSchema::from_program(
            &program,
        ));
        let base = graded("finished:int(1)", None, "int(1)");
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let leg = CompareLeg::CoreEval;
        for wat in [
            r#"(component
                (core module $m (func (export "read") (param i32) (result i32)
                    (loop br 0) unreachable))
                (core instance $i (instantiate $m))
                (func $read (param "addr" u16) (result u8) (canon lift (core func $i "read")))
                (instance $bus (export "read" (func $read)))
                (export "kayo:spec/bus-mem@0.1.0" (instance $bus)))"#,
            r#"(module (memory (export "memory") 2)
                (func (export "kayo_alloc") (param i32) (result i32) i32.const 0)
                (func (export "kayo_hook_call") (param i32 i32 i32) (result i64) i64.const 0))"#,
        ] {
            let buf = wast::parser::ParseBuffer::new(wat).expect("lex");
            let bytes = wast::parser::parse::<wast::Wat>(&buf)
                .expect("wat")
                .encode()
                .expect("encode");
            let cfg = GuestPoolConfig {
                fuel_per_call: 100,
                max_memory_bytes: kayo_hooks::WASM_PAGE_BYTES,
                ..Default::default()
            };
            let runtime = WasmHookRuntime::from_wasm_bytes(&bytes, cfg).expect("hook");
            let hooks = BTreeMap::from([("BusMem".into(), Arc::new(runtime))]);
            for backend in [CompareLeg::Native, CompareLeg::Symbolic] {
                let result = evaluate_core_leg_with_hooks(backend, &program, &hooks);
                assert!(
                    matches!(result, CanonicalOutcome::Incomplete { .. }),
                    "{backend:?}: {result:?}"
                );
            }
            let out = evaluate_core_leg_with_hooks(leg, &program, &hooks);
            assert!(
                matches!(out, CanonicalOutcome::Incomplete { .. }),
                "{out:?}"
            );
            assert_eq!(
                super::mutation_changed(
                    &base,
                    &grade_outcome(None, None, out),
                    leg,
                    MutantCheck::Elaborated
                ),
                Err(super::Unjudged::Undecided("incomplete"))
            );
            for _ in 0..2 {
                let (witness, _, hit) = eval_test_rich_coverage_cached(
                    &program,
                    &program.digest_table(),
                    &program.tests[0],
                    &schema,
                    &hooks,
                    &cache,
                    &tc,
                    "limit",
                )
                .expect("coverage");
                assert!(!hit);
                assert!(witness.outcome_summary.starts_with("Incomplete("));
                let rows = super::collect_case_witnesses(
                    &program,
                    &[("t", "limit", &program.tests[0], NormativeLimits::DEFAULT)],
                    &hooks,
                    Some(&cache),
                    Some(&tc),
                    BTreeMap::new(),
                );
                assert!(rows[0].is_none());
                assert_eq!(cache.blob_count(), 0);
            }
        }
    }

    #[test]
    fn pinned_expect_is_graded_even_when_oracle_and_spec_agree() {
        let wrong = graded("finished:int(1)", Some("finished:int(2)"), "int(1)");
        assert!(
            !wrong.holds,
            "oracle and spec agree on a value that differs from the `expect` pin"
        );
        assert!(
            wrong
                .detail
                .as_deref()
                .is_some_and(|d| d.contains("pinned expect"))
        );

        assert!(graded("finished:int(2)", Some("finished:int(2)"), "int(2)").holds);
        assert!(graded("finished:int(1)", None, "int(1)").holds);
        assert!(!graded("finished:int(1)", None, "int(3)").holds);

        // External drivers (evm/wasm/mir) may leave `vec.pinned_expect = None` while `entry.expect`
        // supplies `explicit_expect`; grading must still reject a contradictory manifest pin (P0-04).
        let ext_vec = PreparedVector {
            id: "evm-pin".to_owned(),
            kayo_test_src: String::new(),
            test_name: "t".to_owned(),
            oracle_outcome: Some("finished:int(1)".to_owned()),
            oracle_phase: None,
            pinned_expect: None,
            projection: VectorProjection::Raw,
            limits: NormativeLimits::DEFAULT,
        };
        let mut ext_outs = BTreeMap::new();
        ext_outs.insert(
            CompareLeg::CoreEval,
            vec![CanonicalOutcome::Finished {
                value: "int(1)".to_owned(),
            }],
        );
        let ext_rep = grade_vector_leg_outcomes(
            &ext_vec,
            Some("finished:int(2)"),
            CasePins::default(),
            &[CompareLeg::CoreEval],
            &ext_outs,
            0,
        );
        assert!(
            !ext_rep.holds,
            "external driver vector must still honor explicit manifest expect pin"
        );
    }

    fn incomplete_ends() -> Vec<KayoFlowEndSection> {
        vec![KayoFlowEndSection {
            class: "incomplete".to_owned(),
            function: None,
            reason: None,
            prefix: Some("ok:unsupported:".to_owned()),
            incomplete: true,
        }]
    }

    fn grade_legs_pinned(
        expect: Option<&str>,
        gap: Option<&GapPin>,
        waived: bool,
        ends: &[KayoFlowEndSection],
        outcomes: &[(CompareLeg, CanonicalOutcome)],
    ) -> KayoFlowCaseReport {
        let vec = PreparedVector {
            id: "v".to_owned(),
            kayo_test_src: String::new(),
            test_name: "t".to_owned(),
            oracle_outcome: expect.map(str::to_owned),
            oracle_phase: None,
            pinned_expect: expect.map(str::to_owned),
            projection: VectorProjection::SourceOutcome,
            limits: NormativeLimits::DEFAULT,
        };
        let legs: Vec<_> = outcomes.iter().map(|(leg, _)| *leg).collect();
        let outs = outcomes
            .iter()
            .map(|(leg, out)| (*leg, vec![out.clone()]))
            .collect();
        let pins = CasePins { gap, waived, ends };
        let report = grade_vector_leg_outcomes(&vec, expect, pins, &legs, &outs, 0);
        let flags = [report.holds, report.gap, report.waived, report.xpass];
        assert!(flags.iter().filter(|f| **f).count() <= 1, "{report:?}");
        report
    }

    fn text(value: &str) -> CanonicalOutcome {
        CanonicalOutcome::Finished {
            value: format!("str(\"{value}\")"),
        }
    }

    fn both(value: &str) -> [(CompareLeg, CanonicalOutcome); 2] {
        [
            (CompareLeg::CoreEval, text(value)),
            (CompareLeg::Native, text(value)),
        ]
    }

    fn failed(report: &KayoFlowCaseReport) -> bool {
        !(report.holds || report.gap || report.waived || report.xpass)
    }

    #[test]
    fn no_pin_gap_or_waiver_accepts_a_fault() {
        let fault = |reason: &str| CanonicalOutcome::SoundnessFault {
            reason: reason.to_owned(),
        };
        let pins = [
            "incomplete:timeout",
            "soundness-fault:timeout",
            "timeout",
            "refused:timeout",
            "ok:done(1)",
        ];
        let expects = std::iter::once(None).chain(pins.into_iter().map(Some));
        for expect in expects {
            let gaps = (pins.into_iter().map(|p| GapPin::Exact(p.to_owned())))
                .chain([GapPin::Any(true)])
                .map(Some)
                .chain([None]);
            for gap in gaps {
                for ends in [incomplete_ends(), Vec::new()] {
                    for waived in [false, true] {
                        for (core, native) in [
                            (fault("timeout"), fault("timeout")),
                            (text("ok:done(1)"), fault("timeout")),
                            (fault("timeout"), text("ok:done(1)")),
                        ] {
                            let legs = [(CompareLeg::CoreEval, core), (CompareLeg::Native, native)];
                            let report = grade_legs_pinned(expect, gap.as_ref(), waived, &ends, &legs);
                            assert!(failed(&report), "{expect:?} {gap:?} {waived}: {report:?}");
                            let faults = (report.leg_verdicts.values())
                                .filter(|v| matches!(v, LegVerdict::SoundnessFault { .. }));
                            assert!(faults.count() > 0, "{report:?}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_fault_of_the_baseline_kills_no_mutant() {
        use kayo_verify::VerdictKind;
        let leg = CompareLeg::CoreEval;
        let grade = |out| grade_legs_pinned(None, None, false, &[], &[(leg, out)]);
        let fault = grade(CanonicalOutcome::SoundnessFault { reason: "r".to_owned() });
        let done = grade(text("ok:done(1)"));
        let judge = |a, b| super::leg_judgment(a, b, leg).verdict;
        assert_eq!(judge(&fault, &done), VerdictKind::ToolError);
        assert_eq!(judge(&fault, &fault), VerdictKind::ToolError);
        assert_eq!(judge(&done, &fault), VerdictKind::Fail);
    }

    #[test]
    fn a_fault_of_a_checked_mutant_is_no_kill() {
        use super::{MutantCheck, MutantJudgment, Unjudged, mutation_changed, mutation_judgment};
        let leg = CompareLeg::CoreEval;
        let grade = |out| grade_legs_pinned(None, None, false, &[], &[(leg, out)]);
        let fault = grade(CanonicalOutcome::SoundnessFault { reason: "r".to_owned() });
        let done = grade(text("ok:done(1)"));
        let reason = format!("{}: r", fault.id);
        for baseline in [&done, &fault] {
            assert_eq!(
                mutation_judgment(baseline, &fault, leg, MutantCheck::Elaborated),
                MutantJudgment::Fault(reason.clone())
            );
            assert_eq!(
                mutation_changed(baseline, &fault, leg, MutantCheck::Elaborated),
                Err(Unjudged::Fault(reason.clone()))
            );
        }
        assert_eq!(mutation_changed(&done, &fault, leg, MutantCheck::Resealed), Ok(true));
        for check in [MutantCheck::Elaborated, MutantCheck::Resealed] {
            assert_eq!(mutation_changed(&done, &done, leg, check), Ok(false));
        }
    }

    #[test]
    fn unpinned_unsupported_expectation_holds() {
        let expect = "ok:unsupported:x";
        let report =
            grade_legs_pinned(Some(expect), None, false, &incomplete_ends(), &both(expect));
        assert!(report.holds, "{report:?}");
        assert!(report.leg_verdicts.values().all(|v| *v == LegVerdict::Agree));
    }

    #[test]
    fn declared_gap_grades_every_transition() {
        let ends = incomplete_ends();
        let exact = GapPin::Exact("ok:unsupported:t1".to_owned());
        let expect = Some("ok:done(1)");
        for gap in [&exact, &GapPin::Any(true)] {
            let at_gap =
                grade_legs_pinned(expect, Some(gap), false, &ends, &both("ok:unsupported:t1"));
            assert!(at_gap.gap, "{at_gap:?}");
            assert!(at_gap.leg_verdicts.values().all(|v| *v == LegVerdict::GapAgree));

            let wrong = grade_legs_pinned(expect, Some(gap), false, &ends, &both("ok:done(2)"));
            assert!(failed(&wrong), "{wrong:?}");
            assert!(
                wrong
                    .leg_verdicts
                    .values()
                    .all(|v| matches!(v, LegVerdict::Disagree { .. }))
            );

            let fixed = grade_legs_pinned(expect, Some(gap), false, &ends, &both("ok:done(1)"));
            assert!(fixed.xpass, "{fixed:?}");
            assert_eq!(
                fixed.detail.as_deref(),
                Some("XPass: case declared gap now matches expect — remove gap pin")
            );
        }

        let other_ticket = both("ok:unsupported:t2");
        assert!(failed(&grade_legs_pinned(expect, Some(&exact), false, &ends, &other_ticket)));
        assert!(grade_legs_pinned(expect, Some(&GapPin::Any(true)), false, &ends, &other_ticket).gap);
        assert!(
            failed(&grade_legs_pinned(
                expect,
                Some(&GapPin::Any(false)),
                false,
                &ends,
                &other_ticket
            )),
            "`gap = false` declares no gap"
        );
    }

    #[test]
    fn declared_gap_requires_cross_leg_agreement_and_completed_legs() {
        let ends = incomplete_ends();
        let exact = GapPin::Exact("ok:unsupported:t1".to_owned());
        let expect = Some("ok:done(1)");
        let gap_out = || text("ok:unsupported:t1");
        let incomplete = CanonicalOutcome::Incomplete {
            reason: "fuel".to_owned(),
        };
        let error = CanonicalOutcome::Error {
            message: "crash".to_owned(),
        };
        for gap in [&exact, &GapPin::Any(true)] {
            for other in [
                text("ok:unsupported:t2"),
                text("ok:done(1)"),
                incomplete.clone(),
                error.clone(),
            ] {
                let legs = [(CompareLeg::CoreEval, gap_out()), (CompareLeg::Native, other)];
                let report = grade_legs_pinned(expect, Some(gap), false, &ends, &legs);
                assert!(failed(&report), "{report:?}");
                let waived = grade_legs_pinned(expect, Some(gap), true, &ends, &legs);
                assert!(waived.waived, "{waived:?}");
            }
            let stuck = [
                (CompareLeg::CoreEval, incomplete.clone()),
                (CompareLeg::Native, incomplete.clone()),
            ];
            assert!(failed(&grade_legs_pinned(expect, Some(gap), false, &ends, &stuck)));
            let absent = [(CompareLeg::CoreEval, CanonicalOutcome::NotApplicable)];
            assert!(failed(&grade_legs_pinned(expect, Some(gap), false, &ends, &absent)));
        }
    }

    #[test]
    fn exact_gap_must_match_a_declared_incomplete_end() {
        let gap = GapPin::Exact("ok:done(2)".to_owned());
        let expect = Some("ok:done(1)");
        let report =
            grade_legs_pinned(expect, Some(&gap), false, &incomplete_ends(), &both("ok:done(2)"));
        assert!(failed(&report), "{report:?}");
        assert!(
            report
                .leg_verdicts
                .values()
                .all(|v| matches!(v, LegVerdict::Disagree { .. }))
        );
        assert!(grade_legs_pinned(expect, Some(&gap), false, &[], &both("ok:done(2)")).gap);
        let any = GapPin::Any(true);
        assert!(failed(&grade_legs_pinned(
            expect,
            Some(&any),
            false,
            &[],
            &both("ok:unsupported:t1")
        )));
    }

    #[test]
    fn waived_case_ratchets_when_it_matches_its_expectation() {
        let expect = Some("ok:done(1)");
        let differs = grade_legs_pinned(expect, None, true, &[], &both("ok:done(2)"));
        assert!(differs.waived && !differs.holds, "{differs:?}");
        let agrees = grade_legs_pinned(expect, None, true, &[], &both("ok:done(1)"));
        assert!(agrees.xpass, "{agrees:?}");
        assert_eq!(
            agrees.detail.as_deref(),
            Some("XPass: waived case now matches expect — remove waive")
        );
    }

    #[test]
    fn entry_pin_stays_while_another_vector_still_needs_it() {
        let ends = incomplete_ends();
        let any = GapPin::Any(true);
        let expect = Some("ok:done(1)");
        let entry = |pin: &str| {
            toml::from_str::<KayoFlowCaseEntry>(&format!("id = \"e\"\n{pin}")).expect("entry")
        };
        let at_gap =
            grade_legs_pinned(expect, Some(&any), false, &ends, &both("ok:unsupported:t1"));
        let stale = grade_legs_pinned(expect, Some(&any), false, &ends, &both("ok:done(1)"));

        let mut mixed = [at_gap, stale.clone()];
        settle_pinned_entry(&entry("gap = true"), &mut mixed);
        assert!(mixed[0].gap && mixed[1].holds, "{mixed:?}");

        let mut all_stale = [stale.clone(), stale];
        settle_pinned_entry(&entry("gap = true"), &mut all_stale);
        assert!(all_stale.iter().all(|c| c.xpass));

        let mut waived = [
            grade_legs_pinned(expect, None, true, &[], &both("ok:done(2)")),
            grade_legs_pinned(expect, None, true, &[], &both("ok:done(1)")),
        ];
        settle_pinned_entry(&entry("waive = \"upstream\""), &mut waived);
        assert!(waived.iter().all(|c| c.waived));
    }

    fn refused(code: &str, phase: RefusalPhase) -> CanonicalOutcome {
        CanonicalOutcome::Refused {
            code: code.to_owned(),
            phase,
        }
    }

    #[test]
    fn refusal_phase_survives_a_source_projection() {
        let stat = refused("x", RefusalPhase::Static);
        let run = refused("x", RefusalPhase::Runtime);
        for expect in [None, Some("refused:x")] {
            for (first, second) in [(&stat, &run), (&run, &stat)] {
                let legs = [
                    (CompareLeg::CoreEval, first.clone()),
                    (CompareLeg::Native, second.clone()),
                ];
                let report = grade_legs_pinned(expect, None, false, &[], &legs);
                assert_eq!(report.legs["core-eval"], report.legs["native"]);
                assert!(failed(&report), "{report:?}");
                assert_eq!(
                    report.leg_verdicts["native"].determination(),
                    Determination::DoesNotHold
                );
            }
            let same = [
                (CompareLeg::CoreEval, run.clone()),
                (CompareLeg::Native, run.clone()),
            ];
            assert!(grade_legs_pinned(expect, None, false, &[], &same).holds);
        }

        let grade = |out: &CanonicalOutcome| {
            grade_legs_pinned(None, None, false, &[], &[(CompareLeg::CoreEval, out.clone())])
        };
        let judgment =
            super::leg_judgment(&grade(&run), &grade(&stat), CompareLeg::CoreEval);
        assert!(judgment.is_kill(), "{judgment:?}");
    }

    #[test]
    fn legs_that_stop_early_are_inconclusive_unless_the_case_declares_the_limit() {
        let stop = CanonicalOutcome::Incomplete {
            reason: "call-depth-limit:16".to_owned(),
        };
        let legs = [
            (CompareLeg::CoreEval, stop.clone()),
            (CompareLeg::Native, stop.clone()),
        ];
        let stuck = grade_legs_pinned(None, None, false, &[], &legs);
        assert!(failed(&stuck), "{stuck:?}");
        assert!(
            stuck
                .leg_verdicts
                .values()
                .all(|v| v.determination() == Determination::Inconclusive)
        );
        let pinned =
            grade_legs_pinned(Some("incomplete:call-depth-limit:16"), None, false, &[], &legs);
        assert!(pinned.holds, "{pinned:?}");
        let judgment = super::leg_judgment(&pinned, &pinned, CompareLeg::CoreEval);
        assert_eq!(judgment.determination(), Determination::Inconclusive);

        let returned = [
            (CompareLeg::CoreEval, text("incomplete:call-depth-limit:16")),
            (CompareLeg::Native, stop),
        ];
        let mixed = grade_legs_pinned(None, None, false, &[], &returned);
        assert!(failed(&mixed), "a returned value is not a stopped leg: {mixed:?}");
    }

    #[test]
    fn end_and_gap_sections_parse_and_reject_unusable_classifiers() {
        let parse = |tail: &str| {
            KayoFlowManifest::parse_str(
                &format!("[spec]\nentry = \"spec.kayo\"\n{tail}"),
                "hillclimb.toml",
            )
        };
        let manifest = parse(
            r#"
[[end]]
class = "refused"
function = "isRefused"
reason = "refusalReason"

[[end]]
class = "incomplete"
prefix = "ok:unsupported:"
incomplete = true

[[case]]
id = "any"
gap = true

[[case]]
id = "exact"
gap = "ok:unsupported:t1"

[[case]]
id = "inactive"
gap = false
"#,
        )
        .expect("manifest");
        assert_eq!(manifest.end[1], incomplete_ends()[0]);
        let pins: Vec<_> = manifest.cases.iter().map(|p| p.gap_pin().cloned()).collect();
        assert_eq!(
            pins,
            [
                Some(GapPin::Any(true)),
                Some(GapPin::Exact("ok:unsupported:t1".to_owned())),
                None
            ]
        );
        assert!(!manifest.cases[2].has_deficit_pin());

        for bad in [
            "[[end]]\nclass = \"x\"\nprefix = \"\"\nincomplete = true\n",
            "[[end]]\nclass = \"x\"\nincomplete = true\n",
            "[[case]]\nid = \"p\"\ngap = 3\n",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn manifest_rejects_unknown_fields_and_accepts_repo_manifests() {
        let unknown_top = r#"
[spec]
entry = "spec/main.kayo"
[bogus_section]
foo = 1
"#;
        assert!(
            super::KayoFlowManifest::parse_str(unknown_top, "unknown-top.toml").is_err(),
            "unknown top-level manifest table must be rejected"
        );

        let unknown_spec = r#"
[spec]
entry = "spec/main.kayo"
bogus_key = true
"#;
        assert!(
            super::KayoFlowManifest::parse_str(unknown_spec, "unknown-spec.toml").is_err(),
            "unknown field inside [spec] must be rejected"
        );

        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        for rel in [
            "semantics/kayo-lang/hillclimb.toml",
            "semantics/kayo-lang-ir/hillclimb.toml",
        ] {
            let path = root.join(rel);
            super::KayoFlowManifest::load(&path)
                .unwrap_or_else(|e| panic!("expected {} to load cleanly: {e}", path.display()));
        }
    }

    #[test]
    fn kayo_lang_program_numeric_prefixes_are_unique() {
        const LEGACY_DUPLICATE_PREFIXES: &[&str] = &["140", "225", "226", "227", "228", "229", "230"];
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let manifest = super::KayoFlowManifest::load(&root.join("semantics/kayo-lang/hillclimb.toml"))
            .expect("semantics/kayo-lang/hillclimb.toml must load");
        let mut owners: std::collections::BTreeMap<&str, Vec<&str>> =
            std::collections::BTreeMap::new();
        for prog in &manifest.cases {
            let digits = prog
                .id
                .find(|c: char| !c.is_ascii_digit())
                .unwrap_or(prog.id.len());
            if digits > 0 {
                owners.entry(&prog.id[..digits]).or_default().push(&prog.id);
            }
        }
        for (prefix, ids) in &owners {
            if ids.len() > 1 {
                assert!(
                    LEGACY_DUPLICATE_PREFIXES.contains(prefix),
                    "numeric prefix `{prefix}` is shared by {ids:?}; every new [[case]] needs a fresh prefix"
                );
                assert_eq!(ids.len(), 2, "legacy prefix `{prefix}` gained another program: {ids:?}");
            }
        }
        for prefix in LEGACY_DUPLICATE_PREFIXES {
            assert!(
                owners.get(prefix).is_some_and(|ids| ids.len() == 2),
                "legacy prefix `{prefix}` is no longer duplicated; remove it from LEGACY_DUPLICATE_PREFIXES"
            );
        }
    }

    #[test]
    fn load_mutations_toml_rejects_empty_ambiguous_noop_and_duplicate_entries() {
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let kayo_muts = super::load_mutations_toml(
            &root.join("semantics/kayo-lang/MUTATIONS.toml"),
            &root.join("semantics/kayo-lang/spec"),
        )
        .expect("kayo-lang MUTATIONS.toml must load cleanly");
        assert!(!kayo_muts.is_empty());

        let tmp_dir = std::env::temp_dir().join(format!(
            "kayo-mutation-catalog-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("mkdir");
        std::fs::write(tmp_dir.join("a.kayo"), "fn f() -> Int { 1 + 1 }\n").expect("write");

        // Ambiguous find (`1` appears twice) must fail loudly.
        let ambig = tmp_dir.join("ambig.toml");
        std::fs::write(
            &ambig,
            r#"
[[mutation]]
id = "ambig"
[[mutation.edit]]
file = "a.kayo"
find = "1"
replace = "2"
"#,
        )
        .expect("write ambig");
        assert!(super::load_mutations_toml(&ambig, &tmp_dir).is_err());

        // No-op find == replace must fail loudly.
        let noop = tmp_dir.join("noop.toml");
        std::fs::write(
            &noop,
            r#"
[[mutation]]
id = "noop"
[[mutation.edit]]
file = "a.kayo"
find = "1 + 1"
replace = "1 + 1"
"#,
        )
        .expect("write noop");
        assert!(super::load_mutations_toml(&noop, &tmp_dir).is_err());

        // Empty catalog must fail loudly.
        let empty = tmp_dir.join("empty.toml");
        std::fs::write(&empty, "").expect("write empty");
        assert!(super::load_mutations_toml(&empty, &tmp_dir).is_err());

        // Unknown field in MUTATIONS.toml must fail loudly.
        let unknown = tmp_dir.join("unknown.toml");
        std::fs::write(
            &unknown,
            r#"
[[mutation]]
id = "bad"
extra_typo = true
[[mutation.edit]]
file = "a.kayo"
find = "1 + 1"
replace = "1 + 2"
"#,
        )
        .expect("write unknown");
        assert!(super::load_mutations_toml(&unknown, &tmp_dir).is_err());

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}

#[cfg(test)]
mod spec_root_tests {
    use super::{
        KayoFlowManifest, find_sibling_mutations_toml, load_mutations_toml, resolve_spec_root_dir,
    };
    use std::fs;
    use std::path::Path;

    fn write(root: &Path, rel: &str, contents: &str) {
        let path = root.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, contents).expect("write");
    }

    const MUTATION: &str = "[[mutation]]\nid = \"m\"\nmisunderstanding = \"m\"\n[[mutation.edit]]\nfile = \"lib.kayo\"\nfind = \"x + 1\"\nreplace = \"x + 2\"\n";

    #[test]
    fn kayo_toml_spec_entry_resolves_to_the_package_module_dir() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path();
        write(root, "hillclimb.toml", "[spec]\nentry = \"kayo.toml\"\n");
        write(
            root,
            "kayo.toml",
            "[package]\nname = \"rx\"\nversion = \"0.1.0\"\nentry = \"spec/main.kayo\"\n",
        );
        write(root, "spec/main.kayo", "import lib::{f};\ntest t { f(1) }\n");
        write(root, "spec/lib.kayo", "pub fn f(x: Int) -> Int { x + 1 }\n");
        write(root, "MUTATIONS.toml", MUTATION);

        let manifest_path = root.join("hillclimb.toml");
        let manifest = KayoFlowManifest::load(&manifest_path).expect("manifest");
        let spec_root = resolve_spec_root_dir(&manifest_path, &manifest);
        assert_eq!(spec_root, root.join("spec"));
        let catalog = find_sibling_mutations_toml(&manifest_path).expect("catalog");
        assert_eq!(catalog, root.join("MUTATIONS.toml"));
        assert_eq!(load_mutations_toml(&catalog, &spec_root).expect("edits").len(), 1);
    }

    #[test]
    fn mutations_catalog_is_found_beside_the_spec_package_or_in_its_module_dir() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path();
        write(root, "flow/hillclimb.toml", "[spec]\nentry = \"../pkg/kayo.toml\"\n");
        write(
            root,
            "pkg/kayo.toml",
            "[package]\nname = \"rx\"\nversion = \"0.1.0\"\nentry = \"spec/main.kayo\"\n",
        );
        write(root, "pkg/spec/main.kayo", "pub fn f(x: Int) -> Int { x + 1 }\n");
        let manifest_path = root.join("flow/hillclimb.toml");
        let found = || {
            find_sibling_mutations_toml(&manifest_path)
                .map(|p| fs::canonicalize(p).expect("canonical catalog"))
        };
        let at = |rel: &str| Some(fs::canonicalize(root.join(rel)).expect("canonical"));
        assert_eq!(found(), None);

        write(root, "pkg/spec/MUTATIONS.toml", MUTATION);
        assert_eq!(found(), at("pkg/spec/MUTATIONS.toml"));
        write(root, "pkg/MUTATIONS.toml", MUTATION);
        assert_eq!(found(), at("pkg/MUTATIONS.toml"));
        write(root, "flow/mutations.toml", MUTATION);
        assert_eq!(found(), at("flow/mutations.toml"));
    }

    #[test]
    fn repository_mutation_catalogs_resolve_against_the_spec_root() {
        let semantics = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics");
        for (pkg, spec_dir, apply) in [
            ("kayo-regex", "kayo-regex/spec", true),
            ("kayo-lang-ir", "kayo-lang-ir/spec", true),
            ("kayo-lang", "kayo-lang/spec", false),
            ("kore-in-kayo", "kore-in-kayo/spec", false),
        ] {
            let manifest_path = semantics.join(pkg).join("hillclimb.toml");
            let manifest = KayoFlowManifest::load(&manifest_path).expect("manifest");
            let spec_root = resolve_spec_root_dir(&manifest_path, &manifest);
            assert_eq!(
                fs::canonicalize(&spec_root).expect("spec root"),
                fs::canonicalize(semantics.join(spec_dir)).expect("spec dir"),
                "{pkg}"
            );
            let catalog = find_sibling_mutations_toml(&manifest_path).expect("catalog");
            assert_eq!(catalog, semantics.join(pkg).join("MUTATIONS.toml"), "{pkg}");
            let raw: toml::Table =
                toml::from_str(&fs::read_to_string(&catalog).expect("read")).expect("toml");
            let files: std::collections::BTreeSet<&str> = raw["mutation"]
                .as_array()
                .expect("mutations")
                .iter()
                .flat_map(|m| m["edit"].as_array().expect("edits"))
                .map(|e| e["file"].as_str().expect("file"))
                .collect();
            assert!(!files.is_empty(), "{pkg}");
            for file in files {
                assert!(spec_root.join(file).is_file(), "{pkg}: {file}");
            }
            if apply {
                let edits = load_mutations_toml(&catalog, &spec_root)
                    .unwrap_or_else(|e| panic!("{pkg}: {e}"));
                assert!(!edits.is_empty(), "{pkg}");
            }
        }
    }
}
