//! Strongly-typed `MUTATIONS.toml` catalog parser, source-level patcher, incremental rule-patch
//! handoff boundary, and killer-first [`MutationCampaign`] runner integrated with [`HintsFile`]
//! and [`CasStore`].

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use kayo_bundle::{NullTelemetrySink, StageTimer, TelemetryEvent, TelemetrySink};
use kayo_frontend::{
    BubbleKind, CompileOptions, CompiledWorkspace, OuterFile, OuterSentence, RuleBubble,
    SourceFile, load_sources_from_disk, parse_outer_file,
};
use kayo_kore::ContentDigest;
use kayo_symbolic::RunRequest;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::cas::{ArtifactKind, CasStore, atomic_write, parse_digest_hex};
use crate::coverage::CoverageModel;
use crate::flow_gate::FlowConfig;
use crate::lockfile::HintsFile;
use crate::model::{
    CaseId, CheckDefinition, CheckError, EvaluatorId, JudgeMode, JudgePolicy, ProjectedValue,
    ProjectionKind, SpecId,
};
use crate::runner::{BatchRunner, CaseEvaluator, check_thread_pool};

/// Default relative target filename used when a [`MutationEdit`] or [`MutationInsert`]
/// omits `file`.
pub const DEFAULT_MUTATION_FILE: &str = "definition.k";

/// Machine-readable schema identifier for [`MutationCampaignReport::summary_json`].
pub const MUTATION_CAMPAIGN_SCHEMA: &str = "kayo-mutation-campaign";

/// Machine-readable schema version for [`MutationCampaignReport::summary_json`].
pub const MUTATION_CAMPAIGN_SCHEMA_VERSION: u32 = 1;

const MUTATION_SPEC_DIGEST_DOMAIN: &[u8] = b"kayo-check:v1:mutation-spec-digest\0";
const MUTATION_CAS_KEY_DOMAIN: &[u8] = b"kayo-check:v1:mutation-case-cache-key\0";
const MUTATION_CACHE_DIR: &str = "mutation-cache";

static NULL_TELEMETRY_SINK: NullTelemetrySink = NullTelemetrySink;

/// Expected survival outcome declared on a [`MutationSpec`] in `MUTATIONS.toml`.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
#[serde(rename_all = "snake_case")]
pub enum MutationExpectation {
    /// Mutant is expected to be killed by at least one corpus program.
    #[default]
    Kill,
    /// Mutant is declared semantically equivalent (`expect = "survive"`).
    Survive,
}

/// Structural edit classification derived from a [`MutationSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MutationKind {
    /// Single non-empty find-and-replace edit with no module inserts.
    SingleEdit,
    /// Two or more non-empty find-and-replace edits with no module inserts.
    MultiEdit,
    /// One or more edits that delete matched text or an entire rule/production
    /// (`delete = true` or `replace = ""`).
    DeleteEdit,
    /// One or more module-level source insertions with no find-and-replace edits.
    ModuleInsert,
    /// Combines both find-and-replace edits and module-level insertions.
    Composite,
    /// Declares neither edits nor module insertions (invalid under [`MutationCatalog::validate`]).
    Empty,
}

/// Single anchored text replacement or deletion (`[[mutation.edit]]`) in `MUTATIONS.toml`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MutationEdit {
    /// Optional relative target source path (for example `"kore.k"`).
    /// Defaults to [`DEFAULT_MUTATION_FILE`] when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    /// Optional exact text anchor searched in `file` (or within `rule` / `production` when set).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub find: Option<String>,
    /// Optional replacement text (`Some("")` or `delete = true` represents deletion).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub replace: Option<String>,
    /// When `true`, deletes the matched `find` span or the entire targeted `rule` / `production`.
    #[serde(default, skip_serializing_if = "is_false")]
    pub delete: bool,
    /// Optional K rule label scoping this edit or deletion to a labeled rule.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule: Option<String>,
    /// Optional K grammar production label or text scoping this edit or deletion to a `syntax`
    /// production.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub production: Option<String>,
    /// Optional 1-based source line hint.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
}

impl MutationEdit {
    /// Returns `true` when this edit deletes its matched anchor or targeted rule/production
    /// (`delete == true` or `replace == Some("")`).
    #[must_use]
    pub const fn is_deletion(&self) -> bool {
        self.delete || matches!(&self.replace, Some(text) if text.is_empty())
    }

    /// Resolves the target file path, falling back to `default_file` when `file` is omitted.
    #[must_use]
    pub fn resolved_file<'a>(&'a self, default_file: &'a Path) -> &'a Path {
        self.file.as_deref().map_or(default_file, Path::new)
    }

    /// Resolves the target file path using [`DEFAULT_MUTATION_FILE`] when `file` is omitted.
    #[must_use]
    pub fn effective_file(&self) -> &Path {
        self.resolved_file(Path::new(DEFAULT_MUTATION_FILE))
    }
}

/// Module-level K source insertion (`[[mutation.insert]]`) in `MUTATIONS.toml`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MutationInsert {
    /// Optional relative target source path (for example `"kore.k"`).
    /// Defaults to [`DEFAULT_MUTATION_FILE`] when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    /// Target K module name into which `text` is inserted before `endmodule`.
    pub module: String,
    /// K source declarations and rules inserted into `module`.
    pub text: String,
}

impl MutationInsert {
    /// Resolves the target file path, falling back to `default_file` when `file` is omitted.
    #[must_use]
    pub fn resolved_file<'a>(&'a self, default_file: &'a Path) -> &'a Path {
        self.file.as_deref().map_or(default_file, Path::new)
    }

    /// Resolves the target file path using [`DEFAULT_MUTATION_FILE`] when `file` is omitted.
    #[must_use]
    pub fn effective_file(&self) -> &Path {
        self.resolved_file(Path::new(DEFAULT_MUTATION_FILE))
    }
}

/// Single mutation specification (`[[mutation]]`) parsed from `MUTATIONS.toml`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MutationSpec {
    /// Unique stable mutation identifier.
    pub id: String,
    /// Prose description of the semantic misunderstanding this mutant models.
    pub misunderstanding: String,
    /// Optional declared expectation (`expect = "survive"` for equivalent mutants).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expect: Option<MutationExpectation>,
    /// Anchored find-and-replace edits (`[[mutation.edit]]`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub edit: Vec<MutationEdit>,
    /// Module-level insertions (`[[mutation.insert]]`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub insert: Vec<MutationInsert>,
    /// Optional inline waiver rationale skipping or waiving this mutant.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub waived: Option<String>,
    /// Optional linked expectation waiver reference (`while_waived`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub while_waived: Option<String>,
    /// Optional expected or hinted killer case identifiers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub killers: Vec<CaseId>,
}

impl MutationSpec {
    /// Returns the effective expectation, defaulting to [`MutationExpectation::Kill`].
    #[must_use]
    pub fn effective_expectation(&self) -> MutationExpectation {
        self.expect.unwrap_or(MutationExpectation::Kill)
    }

    /// Returns `true` when this mutant is declared equivalent (`expect = "survive"`).
    #[must_use]
    pub fn is_equivalent(&self) -> bool {
        self.effective_expectation() == MutationExpectation::Survive
    }

    /// Classifies this mutation's structural edit kind.
    #[must_use]
    pub fn kind(&self) -> MutationKind {
        let has_edits = !self.edit.is_empty();
        let has_inserts = !self.insert.is_empty();
        match (has_edits, has_inserts) {
            (false, false) => MutationKind::Empty,
            (false, true) => MutationKind::ModuleInsert,
            (true, true) => MutationKind::Composite,
            (true, false) => {
                if self.edit.iter().any(MutationEdit::is_deletion) {
                    MutationKind::DeleteEdit
                } else if self.edit.len() == 1 {
                    MutationKind::SingleEdit
                } else {
                    MutationKind::MultiEdit
                }
            }
        }
    }

    /// Returns the deterministic set of distinct target files touched by this mutant,
    /// resolving omitted `file` fields to [`DEFAULT_MUTATION_FILE`].
    #[must_use]
    pub fn target_files(&self) -> BTreeSet<&Path> {
        self.target_files_with_default(Path::new(DEFAULT_MUTATION_FILE))
    }

    /// Returns the deterministic set of distinct target files touched by this mutant,
    /// resolving omitted `file` fields to `default_file`.
    #[must_use]
    pub fn target_files_with_default<'a>(&'a self, default_file: &'a Path) -> BTreeSet<&'a Path> {
        let mut files = BTreeSet::new();
        for edit in &self.edit {
            files.insert(edit.resolved_file(default_file));
        }
        for ins in &self.insert {
            files.insert(ins.resolved_file(default_file));
        }
        files
    }

    /// Returns all explicit rule labels referenced by `[[mutation.edit]]` entries.
    #[must_use]
    pub fn referenced_rules(&self) -> Vec<&str> {
        self.edit
            .iter()
            .filter_map(|edit| edit.rule.as_deref())
            .collect()
    }

    /// Returns all explicit grammar production anchors referenced by `[[mutation.edit]]` entries.
    #[must_use]
    pub fn referenced_productions(&self) -> Vec<&str> {
        self.edit
            .iter()
            .filter_map(|edit| edit.production.as_deref())
            .collect()
    }

    /// Computes a deterministic domain-separated `BLAKE3` content digest of this mutant spec.
    #[must_use]
    pub fn content_digest(&self) -> ContentDigest {
        let mut hasher = blake3::Hasher::new();
        hasher.update(MUTATION_SPEC_DIGEST_DOMAIN);
        update_len_prefixed(&mut hasher, self.id.as_bytes());
        let expect_byte = match self.effective_expectation() {
            MutationExpectation::Kill => 0_u8,
            MutationExpectation::Survive => 1_u8,
        };
        hasher.update(&[expect_byte]);

        let edit_count = u64::try_from(self.edit.len()).unwrap_or(u64::MAX);
        hasher.update(&edit_count.to_le_bytes());
        for edit in &self.edit {
            update_opt_str(&mut hasher, edit.file.as_deref());
            update_opt_str(&mut hasher, edit.find.as_deref());
            update_opt_str(&mut hasher, edit.replace.as_deref());
            hasher.update(&[u8::from(edit.delete)]);
            update_opt_str(&mut hasher, edit.rule.as_deref());
            update_opt_str(&mut hasher, edit.production.as_deref());
        }

        let insert_count = u64::try_from(self.insert.len()).unwrap_or(u64::MAX);
        hasher.update(&insert_count.to_le_bytes());
        for ins in &self.insert {
            update_opt_str(&mut hasher, ins.file.as_deref());
            update_len_prefixed(&mut hasher, ins.module.as_bytes());
            update_len_prefixed(&mut hasher, ins.text.as_bytes());
        }

        ContentDigest::from_bytes(*hasher.finalize().as_bytes())
    }

    /// Applies all edits and insertions targeting `file` to `source`, resolving omitted `file`
    /// fields to [`DEFAULT_MUTATION_FILE`], and verifying that every anchor matches uniquely.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if an anchor is missing, ambiguous, invalid, or a
    /// target rule, production, or module cannot be located in `source`.
    pub fn apply_to_source(&self, file: &Path, source: &str) -> Result<String, CheckError> {
        self.apply_to_source_with_default(file, Path::new(DEFAULT_MUTATION_FILE), source)
    }

    /// Applies all edits and insertions targeting `file` to `source`, resolving omitted `file`
    /// fields to `default_file`, and verifying that every anchor matches uniquely.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if an anchor is missing, ambiguous, invalid, or a
    /// target rule, production, or module cannot be located in `source`.
    pub fn apply_to_source_with_default(
        &self,
        file: &Path,
        default_file: &Path,
        source: &str,
    ) -> Result<String, CheckError> {
        let mut current = source.to_owned();

        for (idx, edit) in self.edit.iter().enumerate() {
            if edit.resolved_file(default_file) != file {
                continue;
            }
            current = apply_edit(&self.id, idx, &current, edit)?;
        }

        for (idx, ins) in self.insert.iter().enumerate() {
            if ins.resolved_file(default_file) != file {
                continue;
            }
            current = apply_module_insert(&self.id, idx, &current, &ins.module, &ins.text)?;
        }

        Ok(current)
    }
}

/// Summary statistics computed across a parsed [`MutationCatalog`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationCatalogStats {
    /// Total `[[mutation]]` entries in the catalog.
    pub total_mutations: usize,
    /// Mutation counts grouped by [`MutationKind`].
    pub by_kind: BTreeMap<MutationKind, usize>,
    /// Mutation counts grouped by effective [`MutationExpectation`].
    pub by_expectation: BTreeMap<MutationExpectation, usize>,
    /// Total `[[mutation.edit]]` entries across all mutants.
    pub total_edits: usize,
    /// Number of edits that delete matched text or an entire rule/production.
    pub deletion_edits: usize,
    /// Number of edits scoped to an explicit `rule` label.
    pub rule_anchored_edits: usize,
    /// Number of edits scoped to an explicit `production` anchor.
    #[serde(default)]
    pub production_anchored_edits: usize,
    /// Total `[[mutation.insert]]` entries across all mutants.
    pub total_inserts: usize,
    /// Distinct target source files referenced across all edits and inserts.
    pub target_files: BTreeSet<PathBuf>,
}

/// Complete mutation catalog parsed from `MUTATIONS.toml` with zero dropped fields.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MutationCatalog {
    /// Ordered list of `[[mutation]]` entries.
    #[serde(default)]
    pub mutation: Vec<MutationSpec>,
}

impl MutationCatalog {
    /// Parses a [`MutationCatalog`] from `MUTATIONS.toml` text, rejecting any unknown fields.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if TOML decoding fails.
    pub fn from_toml_str(input: &str) -> Result<Self, CheckError> {
        toml::from_str(input)
            .map_err(|err| CheckError::Serialization(format!("MUTATIONS.toml decode: {err}")))
    }

    /// Loads and parses a [`MutationCatalog`] from `path`.
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] or [`CheckError::Serialization`] if reading or parsing fails.
    pub fn load(path: &Path) -> Result<Self, CheckError> {
        let content = fs::read_to_string(path)?;
        Self::from_toml_str(&content)
    }

    /// Serializes this catalog back to canonical pretty-printed TOML.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if TOML encoding fails.
    pub fn to_canonical_toml(&self) -> Result<String, CheckError> {
        toml::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("MUTATIONS.toml encode: {err}")))
    }

    /// Validates structural invariants across every mutant in the catalog:
    /// non-empty unique IDs, non-empty `misunderstanding`, at least one `edit` or `insert`,
    /// non-empty `find` anchors, and non-empty insert module/text.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] describing the first violated invariant.
    pub fn validate(&self) -> Result<(), CheckError> {
        let mut seen = BTreeSet::new();
        for spec in &self.mutation {
            if spec.id.trim().is_empty() {
                return Err(CheckError::Serialization(
                    "mutation entry has empty `id`".to_owned(),
                ));
            }
            if !seen.insert(spec.id.as_str()) {
                return Err(CheckError::Serialization(format!(
                    "duplicate mutation id `{}`",
                    spec.id
                )));
            }
            if spec.misunderstanding.trim().is_empty() {
                return Err(CheckError::Serialization(format!(
                    "mutation `{}` has empty `misunderstanding`",
                    spec.id
                )));
            }
            if spec.edit.is_empty() && spec.insert.is_empty() {
                return Err(CheckError::Serialization(format!(
                    "mutation `{}` declares neither `edit` nor `insert`",
                    spec.id
                )));
            }
            for (idx, edit) in spec.edit.iter().enumerate() {
                validate_edit(&spec.id, idx, edit)?;
            }
            for (idx, ins) in spec.insert.iter().enumerate() {
                if let Some(file) = &ins.file
                    && file.trim().is_empty()
                {
                    return Err(CheckError::Serialization(format!(
                        "mutation `{}` insert #{idx} has empty `file`",
                        spec.id
                    )));
                }
                if ins.module.trim().is_empty() {
                    return Err(CheckError::Serialization(format!(
                        "mutation `{}` insert #{idx} has empty `module`",
                        spec.id
                    )));
                }
                if ins.text.trim().is_empty() {
                    return Err(CheckError::Serialization(format!(
                        "mutation `{}` insert #{idx} has empty `text`",
                        spec.id
                    )));
                }
            }
        }
        Ok(())
    }

    /// Returns the number of mutations in this catalog.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.mutation.len()
    }

    /// Returns `true` when the catalog contains no mutations.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.mutation.is_empty()
    }

    /// Looks up a mutation by its exact `id`.
    #[must_use]
    pub fn get(&self, id: &str) -> Option<&MutationSpec> {
        self.mutation.iter().find(|spec| spec.id == id)
    }

    /// Computes aggregate structural statistics across all mutations in this catalog,
    /// resolving omitted `file` fields to [`DEFAULT_MUTATION_FILE`].
    #[must_use]
    pub fn stats(&self) -> MutationCatalogStats {
        self.stats_with_default(Path::new(DEFAULT_MUTATION_FILE))
    }

    /// Computes aggregate structural statistics across all mutations in this catalog,
    /// resolving omitted `file` fields to `default_file`.
    #[must_use]
    pub fn stats_with_default(&self, default_file: &Path) -> MutationCatalogStats {
        let mut stats = MutationCatalogStats {
            total_mutations: self.mutation.len(),
            ..MutationCatalogStats::default()
        };
        for spec in &self.mutation {
            *stats.by_kind.entry(spec.kind()).or_insert(0) += 1;
            *stats
                .by_expectation
                .entry(spec.effective_expectation())
                .or_insert(0) += 1;
            stats.total_edits += spec.edit.len();
            stats.total_inserts += spec.insert.len();
            for edit in &spec.edit {
                if edit.is_deletion() {
                    stats.deletion_edits += 1;
                }
                if edit.rule.is_some() {
                    stats.rule_anchored_edits += 1;
                }
                if edit.production.is_some() {
                    stats.production_anchored_edits += 1;
                }
                stats
                    .target_files
                    .insert(edit.resolved_file(default_file).to_path_buf());
            }
            for ins in &spec.insert {
                stats
                    .target_files
                    .insert(ins.resolved_file(default_file).to_path_buf());
            }
        }
        stats
    }
}

/// Decision returned by a [`MutationPatcher`] when preparing a mutant for campaign execution.
pub enum MutantPatchDecision {
    /// Execute the mutant using the supplied patched evaluator leg.
    Evaluate(Arc<dyn CaseEvaluator>),
    /// Prune the mutant without running corpus cases (for example, static equivalence or
    /// zero rule-coverage overlap with the active corpus).
    Pruned {
        /// Explanation for pruning without executing cases.
        reason: String,
    },
    /// Mutant failed to patch, parse, or compile into an executable evaluator.
    BuildError {
        /// Diagnostic explaining why the mutant could not be built.
        reason: String,
    },
}

impl fmt::Debug for MutantPatchDecision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Evaluate(eval) => f
                .debug_tuple("Evaluate")
                .field(eval.evaluator_id())
                .finish(),
            Self::Pruned { reason } => f.debug_struct("Pruned").field("reason", reason).finish(),
            Self::BuildError { reason } => {
                f.debug_struct("BuildError").field("reason", reason).finish()
            }
        }
    }
}

/// Engine-agnostic incremental rule-patch handoff trait.
///
/// Accepts a parsed [`MutationSpec`] and yields either a patched [`CaseEvaluator`] leg, a static
/// prune decision, or a typed build error without coupling `kayo-check` to internal compilation
/// details.
pub trait MutationPatcher: Send + Sync {
    /// Prepares a mutant for evaluation, returning a [`MutantPatchDecision`].
    fn prepare_mutant(&self, mutation: &MutationSpec) -> MutantPatchDecision;
}

/// Closure-backed adapter implementing [`MutationPatcher`].
pub struct FnMutationPatcher<F> {
    func: F,
}

impl<F> FnMutationPatcher<F>
where
    F: Fn(&MutationSpec) -> MutantPatchDecision + Send + Sync,
{
    /// Wraps a closure `func` as a [`MutationPatcher`].
    #[must_use]
    pub const fn new(func: F) -> Self {
        Self { func }
    }
}

impl<F> MutationPatcher for FnMutationPatcher<F>
where
    F: Fn(&MutationSpec) -> MutantPatchDecision + Send + Sync,
{
    fn prepare_mutant(&self, mutation: &MutationSpec) -> MutantPatchDecision {
        (self.func)(mutation)
    }
}

impl<F> fmt::Debug for FnMutationPatcher<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FnMutationPatcher").finish_non_exhaustive()
    }
}

/// Coarse outcome classification for a single mutant in a [`MutationCampaign`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MutationOutcomeKind {
    /// Killed by at least one corpus case.
    Killed,
    /// Survived across all evaluated corpus cases.
    Survived,
    /// Explicitly waived by catalog or campaign waiver configuration.
    Waived,
    /// Could not be decisively judged (for example incomplete mutant execution without a killer).
    Inconclusive,
    /// Failed to patch, parse, or compile before execution.
    BuildError,
}

/// Typed outcome recorded for a single mutant in a [`MutationCampaign`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum MutationOutcome {
    /// Mutant diverged from the baseline on `killer`.
    Killed {
        /// First case that distinguished the mutant from the baseline.
        killer: CaseId,
        /// Baseline projected value on `killer`.
        baseline: ProjectedValue,
        /// Mutant projected value on `killer`.
        mutant: ProjectedValue,
        /// Number of cases evaluated before reaching the kill.
        tried_cases: usize,
    },
    /// Mutant agreed with the baseline across all evaluated cases (or was pruned).
    Survived {
        /// Number of cases evaluated before concluding survival.
        tried_cases: usize,
        /// `true` when the mutant declared `expect = "survive"`.
        expected_survive: bool,
    },
    /// Mutant was intentionally waived.
    Waived {
        /// Waiver rationale.
        reason: String,
    },
    /// Mutant did not produce a kill and encountered at least one incomplete evaluation.
    Inconclusive {
        /// Diagnostic explaining why judgment was inconclusive.
        reason: String,
        /// Number of cases attempted.
        tried_cases: usize,
    },
    /// Mutant could not be patched or built into an evaluator.
    BuildError {
        /// Diagnostic returned by the [`MutationPatcher`].
        reason: String,
    },
}

impl MutationOutcome {
    /// Returns the coarse [`MutationOutcomeKind`] discriminant.
    #[must_use]
    pub const fn kind(&self) -> MutationOutcomeKind {
        match self {
            Self::Killed { .. } => MutationOutcomeKind::Killed,
            Self::Survived { .. } => MutationOutcomeKind::Survived,
            Self::Waived { .. } => MutationOutcomeKind::Waived,
            Self::Inconclusive { .. } => MutationOutcomeKind::Inconclusive,
            Self::BuildError { .. } => MutationOutcomeKind::BuildError,
        }
    }

    /// Returns the killing [`CaseId`] when this outcome is [`MutationOutcome::Killed`].
    #[must_use]
    pub const fn killer(&self) -> Option<&CaseId> {
        match self {
            Self::Killed { killer, .. } => Some(killer),
            Self::Survived { .. }
            | Self::Waived { .. }
            | Self::Inconclusive { .. }
            | Self::BuildError { .. } => None,
        }
    }
}

/// Configuration governing a [`MutationCampaign`] run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MutationCampaignConfig {
    /// Identifier of the baseline specification being mutated.
    pub spec_id: SpecId,
    /// Projection under which baseline and mutant outputs are compared.
    pub projection: ProjectionKind,
    /// Stop evaluating remaining cases for a mutant immediately after its first kill.
    pub stop_on_first_kill: bool,
    /// External mutation waivers keyed by mutation ID (for example from `kayo.toml` or `FLOW.toml`).
    pub waivers: BTreeMap<String, String>,
    /// When `true`, waived mutants return [`MutationOutcome::Waived`] without building or running.
    pub waive_without_running: bool,
}

impl MutationCampaignConfig {
    /// Creates a standard first-kill campaign configuration for `spec_id` and `projection`.
    #[must_use]
    pub fn new(spec_id: SpecId, projection: ProjectionKind) -> Self {
        Self {
            spec_id,
            projection,
            stop_on_first_kill: true,
            waivers: BTreeMap::new(),
            waive_without_running: true,
        }
    }

    /// Registers a waiver rationale for `mutation_id`.
    #[must_use]
    pub fn with_waiver(
        mut self,
        mutation_id: impl Into<String>,
        reason: impl Into<String>,
    ) -> Self {
        self.waivers.insert(mutation_id.into(), reason.into());
        self
    }

    /// Configures whether a mutant stops on its first killing case (`true` by default).
    #[must_use]
    pub const fn with_stop_on_first_kill(mut self, stop: bool) -> Self {
        self.stop_on_first_kill = stop;
        self
    }
}

/// Per-mutant execution record emitted by [`MutationCampaign::run`] in catalog order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationCampaignResult {
    /// Mutation identifier.
    pub mutation_id: String,
    /// Structural mutation kind.
    pub kind: MutationKind,
    /// Declared survival expectation.
    pub expected: MutationExpectation,
    /// Final mutation outcome.
    pub outcome: MutationOutcome,
    /// Number of mutant case evaluations served from [`CasStore`] or evaluator cache.
    pub cache_hits: usize,
    /// Number of mutant case evaluations executed live.
    pub cache_misses: usize,
    /// Exact sequence of cases evaluated for this mutant (reflecting killer-first ordering).
    pub evaluated_cases: Vec<CaseId>,
}

/// Deterministic summary report returned by [`MutationCampaign::run`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationCampaignReport {
    /// Machine-readable schema identifier.
    pub schema: String,
    /// Machine-readable schema version.
    pub schema_version: u32,
    /// Total mutants evaluated.
    pub total: usize,
    /// Mutants killed by at least one corpus case.
    pub killed: usize,
    /// Unexpected survivors (`expect != "survive"`).
    pub survived: usize,
    /// Expected equivalent survivors (`expect = "survive"`).
    pub equivalent_survived: usize,
    /// Waived mutants.
    pub waived: usize,
    /// Inconclusive mutants.
    pub inconclusive: usize,
    /// Mutants that failed to patch or build.
    pub build_errors: usize,
    /// Total mutant case evaluations executed (cache hits + misses).
    pub total_cases_evaluated: usize,
    /// Total mutant case evaluations served from cache.
    pub cache_hits: usize,
    /// Total mutant case evaluations executed live.
    pub cache_misses: usize,
    /// Per-mutant results in deterministic catalog order.
    pub results: Vec<MutationCampaignResult>,
}

impl MutationCampaignReport {
    /// Returns `true` when there are zero unexpected survivors, zero inconclusive verdicts,
    /// and zero build errors.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.survived == 0 && self.inconclusive == 0 && self.build_errors == 0
    }

    /// Serializes this campaign report to deterministic pretty-printed JSON.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if JSON serialization fails.
    pub fn summary_json(&self) -> Result<String, CheckError> {
        serde_json::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("mutation campaign JSON: {err}")))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedMutantObservation {
    cache_key: ContentDigest,
    value: ProjectedValue,
}

/// Mutation campaign orchestrator integrating killer-first [`HintsFile`] scheduling,
/// [`CasStore`] caching, parallel baseline execution via [`BatchRunner`], and incremental
/// rule-patch handoff via [`MutationPatcher`].
pub struct MutationCampaign<'a> {
    config: MutationCampaignConfig,
    cas: Option<&'a CasStore>,
    telemetry: &'a dyn TelemetrySink,
}

impl MutationCampaign<'static> {
    /// Creates a [`MutationCampaign`] with a no-op telemetry sink.
    #[must_use]
    pub const fn new(config: MutationCampaignConfig) -> Self {
        Self {
            config,
            cas: None,
            telemetry: &NULL_TELEMETRY_SINK,
        }
    }
}

impl<'a> MutationCampaign<'a> {
    /// Creates a [`MutationCampaign`] emitting observational events to `telemetry`.
    #[must_use]
    pub const fn with_telemetry(
        config: MutationCampaignConfig,
        telemetry: &'a dyn TelemetrySink,
    ) -> Self {
        Self {
            config,
            cas: None,
            telemetry,
        }
    }

    /// Attaches a content-addressed store for warm caching of mutant case projections.
    #[must_use]
    pub const fn with_cas(mut self, cas: &'a CasStore) -> Self {
        self.cas = Some(cas);
        self
    }

    /// Executes `catalog` against `baseline` and `patcher` over `cases`, honoring killer-first
    /// scheduling in `hints`, caching mutant projections in the configured [`CasStore`], and
    /// recording baseline execution coverage in `coverage`.
    ///
    /// Whenever a mutant is killed, `hints` is updated via [`HintsFile::record_fastest_killer`]
    /// so subsequent campaigns try the winning killer first.
    ///
    /// # Errors
    /// Returns an error if baseline evaluation, CAS access, or mutant execution returns an error.
    pub fn run(
        &self,
        catalog: &MutationCatalog,
        baseline: &Arc<dyn CaseEvaluator>,
        patcher: &dyn MutationPatcher,
        cases: &[(CaseId, RunRequest, JudgePolicy)],
        hints: &mut HintsFile,
        coverage: Option<&mut CoverageModel>,
    ) -> Result<MutationCampaignReport, CheckError> {
        let timer = StageTimer::start(self.telemetry, "check.mutation.campaign");
        let baseline_values = self.evaluate_baseline(baseline, cases, coverage)?;

        let case_index: FxHashMap<&CaseId, usize> = cases
            .iter()
            .enumerate()
            .map(|(idx, (id, _, _))| (id, idx))
            .collect();

        let mut results = Vec::with_capacity(catalog.mutation.len());
        let mut killed = 0_usize;
        let mut survived = 0_usize;
        let mut equivalent_survived = 0_usize;
        let mut waived = 0_usize;
        let mut inconclusive = 0_usize;
        let mut build_errors = 0_usize;
        let mut total_cases_evaluated = 0_usize;
        let mut cache_hits = 0_usize;
        let mut cache_misses = 0_usize;

        for spec in &catalog.mutation {
            let result = self.run_single_mutant(
                spec,
                baseline.evaluator_id(),
                patcher,
                cases,
                &case_index,
                &baseline_values,
                hints,
            )?;

            if let Some(killer) = result.outcome.killer() {
                hints.record_fastest_killer(spec.id.clone(), killer.clone());
            }

            match &result.outcome {
                MutationOutcome::Killed { .. } => killed += 1,
                MutationOutcome::Survived {
                    expected_survive: true,
                    ..
                } => equivalent_survived += 1,
                MutationOutcome::Survived {
                    expected_survive: false,
                    ..
                } => survived += 1,
                MutationOutcome::Waived { .. } => waived += 1,
                MutationOutcome::Inconclusive { .. } => inconclusive += 1,
                MutationOutcome::BuildError { .. } => build_errors += 1,
            }

            total_cases_evaluated += result.evaluated_cases.len();
            cache_hits += result.cache_hits;
            cache_misses += result.cache_misses;
            results.push(result);
        }

        let count = u64::try_from(results.len()).unwrap_or(u64::MAX);
        let _elapsed = timer.with_count(count).finish();

        Ok(MutationCampaignReport {
            schema: MUTATION_CAMPAIGN_SCHEMA.to_owned(),
            schema_version: MUTATION_CAMPAIGN_SCHEMA_VERSION,
            total: results.len(),
            killed,
            survived,
            equivalent_survived,
            waived,
            inconclusive,
            build_errors,
            total_cases_evaluated,
            cache_hits,
            cache_misses,
            results,
        })
    }

    fn evaluate_baseline(
        &self,
        baseline: &Arc<dyn CaseEvaluator>,
        cases: &[(CaseId, RunRequest, JudgePolicy)],
        coverage: Option<&mut CoverageModel>,
    ) -> Result<FxHashMap<CaseId, ProjectedValue>, CheckError> {
        let check = CheckDefinition {
            name: format!("mutation-baseline:{}", self.config.spec_id),
            projection: self.config.projection.clone(),
            evaluators: vec![baseline.evaluator_id().clone()],
        };
        let batch = BatchRunner::new(self.telemetry).run_check_batch(
            &check,
            std::slice::from_ref(baseline),
            cases,
            coverage,
        )?;
        let mut map = FxHashMap::default();
        for entry in batch.verdicts {
            if let Some(obs) = entry.observations.into_iter().next() {
                map.insert(entry.case, obs.value);
            }
        }
        Ok(map)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal helper threads precomputed baseline index and campaign state cleanly"
    )]
    fn run_single_mutant(
        &self,
        spec: &MutationSpec,
        baseline_id: &EvaluatorId,
        patcher: &dyn MutationPatcher,
        cases: &[(CaseId, RunRequest, JudgePolicy)],
        case_index: &FxHashMap<&CaseId, usize>,
        baseline_values: &FxHashMap<CaseId, ProjectedValue>,
        hints: &HintsFile,
    ) -> Result<MutationCampaignResult, CheckError> {
        let waiver_reason = self
            .config
            .waivers
            .get(&spec.id)
            .cloned()
            .or_else(|| spec.waived.clone());

        if let Some(reason) = &waiver_reason
            && self.config.waive_without_running
        {
            return Ok(empty_mutant_result(
                spec,
                MutationOutcome::Waived {
                    reason: reason.clone(),
                },
            ));
        }

        let mutant_eval = match patcher.prepare_mutant(spec) {
            MutantPatchDecision::Evaluate(eval) => eval,
            MutantPatchDecision::Pruned { reason } => {
                let outcome = waiver_reason.map_or_else(
                    || {
                        let _ = reason;
                        MutationOutcome::Survived {
                            tried_cases: 0,
                            expected_survive: spec.is_equivalent(),
                        }
                    },
                    |waived_reason| MutationOutcome::Waived {
                        reason: waived_reason,
                    },
                );
                return Ok(empty_mutant_result(spec, outcome));
            }
            MutantPatchDecision::BuildError { reason } => {
                return Ok(empty_mutant_result(
                    spec,
                    MutationOutcome::BuildError { reason },
                ));
            }
        };

        let schedule = build_case_schedule(spec, cases, case_index, hints);
        self.evaluate_mutant_schedule(
            spec,
            baseline_id,
            mutant_eval.as_ref(),
            cases,
            &schedule,
            baseline_values,
            waiver_reason,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal schedule loop avoids redundant allocations across mutant runs"
    )]
    fn evaluate_mutant_schedule(
        &self,
        spec: &MutationSpec,
        baseline_id: &EvaluatorId,
        mutant_eval: &dyn CaseEvaluator,
        cases: &[(CaseId, RunRequest, JudgePolicy)],
        schedule: &[usize],
        baseline_values: &FxHashMap<CaseId, ProjectedValue>,
        waiver_reason: Option<String>,
    ) -> Result<MutationCampaignResult, CheckError> {
        let spec_digest = spec.content_digest();
        let mut evaluated_cases = Vec::new();
        let mut cache_hits = 0_usize;
        let mut cache_misses = 0_usize;
        let mut first_kill: Option<(CaseId, ProjectedValue, ProjectedValue, usize)> = None;
        let mut inconclusive_reason: Option<String> = None;

        for &idx in schedule {
            let (case_id, request, policy) = &cases[idx];
            let Some(baseline_val) = baseline_values.get(case_id) else {
                continue;
            };
            if baseline_val.incomplete_reason().is_some() {
                continue;
            }

            let (observed_value, hit) = self.evaluate_mutant_case(
                &spec_digest,
                baseline_id,
                mutant_eval,
                case_id,
                request,
            )?;

            evaluated_cases.push(case_id.clone());
            if hit {
                cache_hits += 1;
            } else {
                cache_misses += 1;
            }

            if let Some(reason) = observed_value.incomplete_reason() {
                if matches!(policy.mode, JudgeMode::NonIncomplete) {
                    if first_kill.is_none() {
                        first_kill = Some((
                            case_id.clone(),
                            baseline_val.clone(),
                            observed_value.clone(),
                            evaluated_cases.len(),
                        ));
                    }
                    if self.config.stop_on_first_kill {
                        break;
                    }
                } else if inconclusive_reason.is_none() {
                    inconclusive_reason = Some(format!(
                        "mutant `{}` incomplete on case `{case_id}`: {reason}",
                        spec.id
                    ));
                }
                continue;
            }

            if &observed_value != baseline_val {
                if first_kill.is_none() {
                    first_kill = Some((
                        case_id.clone(),
                        baseline_val.clone(),
                        observed_value,
                        evaluated_cases.len(),
                    ));
                }
                if self.config.stop_on_first_kill {
                    break;
                }
            }
        }

        let outcome = if let Some((killer, baseline, mutant, tried_cases)) = first_kill {
            MutationOutcome::Killed {
                killer,
                baseline,
                mutant,
                tried_cases,
            }
        } else if let Some(reason) = waiver_reason {
            MutationOutcome::Waived { reason }
        } else if let Some(reason) = inconclusive_reason {
            MutationOutcome::Inconclusive {
                reason,
                tried_cases: evaluated_cases.len(),
            }
        } else {
            MutationOutcome::Survived {
                tried_cases: evaluated_cases.len(),
                expected_survive: spec.is_equivalent(),
            }
        };

        Ok(MutationCampaignResult {
            mutation_id: spec.id.clone(),
            kind: spec.kind(),
            expected: spec.effective_expectation(),
            outcome,
            cache_hits,
            cache_misses,
            evaluated_cases,
        })
    }

    fn evaluate_mutant_case(
        &self,
        spec_digest: &ContentDigest,
        baseline_id: &EvaluatorId,
        mutant_eval: &dyn CaseEvaluator,
        case_id: &CaseId,
        request: &RunRequest,
    ) -> Result<(ProjectedValue, bool), CheckError> {
        let cache_key = compute_mutant_case_cache_key(
            spec_digest,
            baseline_id,
            mutant_eval.evaluator_id(),
            &self.config.projection,
            case_id,
            request,
        )?;

        if let Some(store) = self.cas
            && let Some(cached) = lookup_cached_mutant_value(store, &cache_key)?
        {
            self.telemetry.record(TelemetryEvent {
                stage: "check.mutation.cache_hit".to_owned(),
                duration_micros: 0,
                count: Some(1),
            });
            return Ok((cached, true));
        }

        let obs = mutant_eval.evaluate_projected(
            case_id,
            request,
            &self.config.projection,
            self.telemetry,
        )?;

        if let Some(store) = self.cas {
            store_cached_mutant_value(store, &cache_key, &obs.value)?;
        }

        Ok((obs.value, obs.cache_hit))
    }
}

fn empty_mutant_result(spec: &MutationSpec, outcome: MutationOutcome) -> MutationCampaignResult {
    MutationCampaignResult {
        mutation_id: spec.id.clone(),
        kind: spec.kind(),
        expected: spec.effective_expectation(),
        outcome,
        cache_hits: 0,
        cache_misses: 0,
        evaluated_cases: Vec::new(),
    }
}

impl fmt::Debug for MutationCampaign<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MutationCampaign")
            .field("config", &self.config)
            .finish_non_exhaustive()
    }
}

/// Computes killer-first case index ordering for `spec` using `hints` and `spec.killers`.
fn build_case_schedule(
    spec: &MutationSpec,
    cases: &[(CaseId, RunRequest, JudgePolicy)],
    case_index: &FxHashMap<&CaseId, usize>,
    hints: &HintsFile,
) -> Vec<usize> {
    let mut schedule = Vec::with_capacity(cases.len());
    let mut scheduled = vec![false; cases.len()];

    if let Some(fastest) = hints.fastest_killers.get(&spec.id) {
        for case_id in fastest {
            if let Some(&idx) = case_index.get(case_id)
                && !scheduled[idx]
            {
                scheduled[idx] = true;
                schedule.push(idx);
            }
        }
    }

    for case_id in &spec.killers {
        if let Some(&idx) = case_index.get(case_id)
            && !scheduled[idx]
        {
            scheduled[idx] = true;
            schedule.push(idx);
        }
    }

    let mut remaining: Vec<usize> = (0..cases.len()).filter(|&idx| !scheduled[idx]).collect();
    remaining.sort_by_key(|&idx| {
        let hint = hints.cases.get(&cases[idx].0);
        let polls = hint.and_then(|h| h.polls).unwrap_or(u64::MAX);
        let steps = hint.and_then(|h| h.steps).unwrap_or(u64::MAX);
        (polls, steps, idx)
    });
    schedule.extend(remaining);
    schedule
}

fn compute_mutant_case_cache_key(
    spec_digest: &ContentDigest,
    baseline_id: &EvaluatorId,
    mutant_id: &EvaluatorId,
    projection: &ProjectionKind,
    case_id: &CaseId,
    request: &RunRequest,
) -> Result<ContentDigest, CheckError> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(MUTATION_CAS_KEY_DOMAIN);
    hasher.update(spec_digest.as_bytes());
    update_len_prefixed(&mut hasher, baseline_id.to_string().as_bytes());
    update_len_prefixed(&mut hasher, mutant_id.to_string().as_bytes());
    let proj_bytes = postcard::to_stdvec(projection)
        .map_err(|err| CheckError::Serialization(format!("projection cache key encode: {err}")))?;
    update_len_prefixed(&mut hasher, &proj_bytes);
    update_len_prefixed(&mut hasher, case_id.0.as_bytes());
    let req_bytes = postcard::to_stdvec(request)
        .map_err(|err| CheckError::Serialization(format!("request cache key encode: {err}")))?;
    update_len_prefixed(&mut hasher, &req_bytes);
    Ok(ContentDigest::from_bytes(*hasher.finalize().as_bytes()))
}

fn mutation_pointer_path(cas: &CasStore, cache_key: &ContentDigest) -> PathBuf {
    let hex = cache_key.to_string();
    cas.root()
        .join(MUTATION_CACHE_DIR)
        .join(&hex[..2])
        .join(format!("{hex}.digest"))
}

fn lookup_cached_mutant_value(
    cas: &CasStore,
    cache_key: &ContentDigest,
) -> Result<Option<ProjectedValue>, CheckError> {
    let pointer = mutation_pointer_path(cas, cache_key);
    let raw_hex = match fs::read_to_string(&pointer) {
        Ok(text) => text,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(CheckError::Io(err)),
    };
    let blob_digest = parse_digest_hex(raw_hex.trim())?;
    let Some(entry) = cas.get_typed::<CachedMutantObservation>(
        ArtifactKind::ProjectionValue,
        &blob_digest,
    )?
    else {
        return Ok(None);
    };
    if entry.cache_key != *cache_key {
        return Ok(None);
    }
    Ok(Some(entry.value))
}

fn store_cached_mutant_value(
    cas: &CasStore,
    cache_key: &ContentDigest,
    value: &ProjectedValue,
) -> Result<(), CheckError> {
    let entry = CachedMutantObservation {
        cache_key: *cache_key,
        value: value.clone(),
    };
    let blob_digest = cas.put_typed(ArtifactKind::ProjectionValue, &entry)?;
    let pointer = mutation_pointer_path(cas, cache_key);
    atomic_write(&pointer, blob_digest.to_string().as_bytes())
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde skip_serializing_if requires &bool signature"
)]
const fn is_false(value: &bool) -> bool {
    !*value
}

fn validate_edit(mutation_id: &str, idx: usize, edit: &MutationEdit) -> Result<(), CheckError> {
    if let Some(file) = &edit.file
        && file.trim().is_empty()
    {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{idx} has empty `file`"
        )));
    }
    if let Some(rule) = &edit.rule
        && rule.trim().is_empty()
    {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{idx} has empty `rule`"
        )));
    }
    if let Some(production) = &edit.production
        && production.trim().is_empty()
    {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{idx} has empty `production`"
        )));
    }
    if edit.rule.is_some() && edit.production.is_some() {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{idx} cannot specify both `rule` and `production`"
        )));
    }
    if edit.delete {
        if let Some(find) = &edit.find
            && find.is_empty()
        {
            return Err(CheckError::Serialization(format!(
                "mutation `{mutation_id}` edit #{idx} has empty `find`"
            )));
        }
        if edit.find.is_none() && edit.rule.is_none() && edit.production.is_none() {
            return Err(CheckError::Serialization(format!(
                "mutation `{mutation_id}` edit #{idx} has `delete = true` without `find`, `rule`, or `production`"
            )));
        }
        if let Some(replace) = &edit.replace
            && !replace.is_empty()
        {
            return Err(CheckError::Serialization(format!(
                "mutation `{mutation_id}` edit #{idx} cannot specify non-empty `replace` with `delete = true`"
            )));
        }
        return Ok(());
    }
    let Some(find) = &edit.find else {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{idx} is missing `find`"
        )));
    };
    if find.is_empty() {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{idx} has empty `find`"
        )));
    }
    if edit.replace.is_none() {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{idx} is missing `replace`"
        )));
    }
    Ok(())
}

fn apply_edit(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    edit: &MutationEdit,
) -> Result<String, CheckError> {
    validate_edit(mutation_id, edit_idx, edit)?;

    if edit.delete && edit.find.is_none() {
        if let Some(rule_label) = &edit.rule {
            return apply_rule_deletion(mutation_id, edit_idx, source, rule_label);
        }
        if let Some(prod_label) = &edit.production {
            return apply_production_deletion(mutation_id, edit_idx, source, prod_label);
        }
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: `delete = true` requires `find`, `rule`, or `production`"
        )));
    }

    let find = edit.find.as_deref().ok_or_else(|| {
        CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: missing `find`"
        ))
    })?;
    let replace = if edit.delete {
        ""
    } else {
        edit.replace.as_deref().ok_or_else(|| {
            CheckError::Serialization(format!(
                "mutation `{mutation_id}` edit #{edit_idx}: missing `replace`"
            ))
        })?
    };

    if let Some(rule_label) = &edit.rule {
        apply_rule_scoped_edit(mutation_id, edit_idx, source, rule_label, find, replace)
    } else if let Some(prod_label) = &edit.production {
        apply_production_scoped_edit(mutation_id, edit_idx, source, prod_label, find, replace)
    } else {
        apply_unique_edit(mutation_id, edit_idx, source, find, replace)
    }
}

fn apply_unique_edit(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    find: &str,
    replace: &str,
) -> Result<String, CheckError> {
    let mut matches = source.match_indices(find);
    let Some((pos, _)) = matches.next() else {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: anchor not found in source"
        )));
    };
    if matches.next().is_some() {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: anchor matched multiple locations without a `rule` or `production` scope"
        )));
    }
    let mut out = String::with_capacity(source.len().saturating_sub(find.len()) + replace.len());
    out.push_str(&source[..pos]);
    out.push_str(replace);
    out.push_str(&source[pos + find.len()..]);
    Ok(out)
}

fn apply_span_scoped_edit(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    span: (usize, usize),
    scope_desc: &str,
    find: &str,
    replace: &str,
) -> Result<String, CheckError> {
    let (start, end) = span;
    let slice = &source[start..end];
    let mut matches = slice.match_indices(find);
    let Some((rel_pos, _)) = matches.next() else {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: anchor not found inside {scope_desc}"
        )));
    };
    if matches.next().is_some() {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: anchor matched multiple locations inside {scope_desc}"
        )));
    }

    let abs_pos = start + rel_pos;
    let mut out = String::with_capacity(source.len().saturating_sub(find.len()) + replace.len());
    out.push_str(&source[..abs_pos]);
    out.push_str(replace);
    out.push_str(&source[abs_pos + find.len()..]);
    Ok(out)
}

fn apply_rule_scoped_edit(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    rule_label: &str,
    find: &str,
    replace: &str,
) -> Result<String, CheckError> {
    let span = find_rule_span(mutation_id, edit_idx, source, rule_label)?;
    apply_span_scoped_edit(
        mutation_id,
        edit_idx,
        source,
        span,
        &format!("rule `[{rule_label}]`"),
        find,
        replace,
    )
}

fn apply_rule_deletion(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    rule_label: &str,
) -> Result<String, CheckError> {
    let (start, end) = find_rule_span(mutation_id, edit_idx, source, rule_label)?;
    let mut out = String::with_capacity(source.len().saturating_sub(end - start));
    out.push_str(&source[..start]);
    out.push_str(&source[end..]);
    Ok(out)
}

fn apply_production_scoped_edit(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    prod_label: &str,
    find: &str,
    replace: &str,
) -> Result<String, CheckError> {
    let span = find_production_span(mutation_id, edit_idx, source, prod_label)?;
    apply_span_scoped_edit(
        mutation_id,
        edit_idx,
        source,
        (span.start, span.end),
        &format!("production `{prod_label}`"),
        find,
        replace,
    )
}

fn apply_production_deletion(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    prod_label: &str,
) -> Result<String, CheckError> {
    let span = find_production_span(mutation_id, edit_idx, source, prod_label)?;
    if span.alt_index == 0
        && let Some(next_start) = span.next_alt_start
        && let Some(assign_rel) = source[span.start..span.end].find("::=")
    {
        let assign_end = span.start + assign_rel + 3;
        let next_slice = &source[next_start..];
        if let Some(sep_rel) = next_slice.find(['|', '>']) {
            let sep_end = next_start + sep_rel + 1;
            let needs_space = source
                .as_bytes()
                .get(sep_end)
                .is_some_and(|&b| b != b' ' && b != b'\t');
            let mut out = String::with_capacity(source.len());
            out.push_str(&source[..assign_end]);
            if needs_space {
                out.push(' ');
            }
            out.push_str(&source[sep_end..]);
            return Ok(out);
        }
    }

    let mut out = String::with_capacity(source.len().saturating_sub(span.end - span.start));
    out.push_str(&source[..span.start]);
    out.push_str(&source[span.end..]);
    Ok(out)
}

#[derive(Clone, Copy, Debug)]
struct ProductionSpan {
    start: usize,
    end: usize,
    alt_index: usize,
    next_alt_start: Option<usize>,
}

fn find_rule_span(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    rule_label: &str,
) -> Result<(usize, usize), CheckError> {
    let spaced_prefix = format!("rule [{rule_label}]:");
    let compact_prefix = format!("rule[{rule_label}]:");
    let mut matches = Vec::new();
    let mut current_start: Option<usize> = None;
    let mut offset = 0_usize;

    for segment in source.split_inclusive('\n') {
        let trimmed = segment.trim_start();
        if let Some(start) = current_start
            && offset > start
            && is_top_level_k_decl(trimmed)
        {
            let end = trim_trailing_non_code_lines(source, start, offset);
            if rule_span_matches(&source[start..end], &spaced_prefix, &compact_prefix, rule_label) {
                matches.push((start, end));
            }
            current_start = None;
        }
        if current_start.is_none()
            && (trimmed.starts_with("rule ") || trimmed.starts_with("rule["))
        {
            current_start = Some(offset);
        }
        offset += segment.len();
    }

    if let Some(start) = current_start {
        let end = trim_trailing_non_code_lines(source, start, source.len());
        if rule_span_matches(&source[start..end], &spaced_prefix, &compact_prefix, rule_label) {
            matches.push((start, end));
        }
    }

    match matches.as_slice() {
        [] => Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: rule label `[{rule_label}]` not found"
        ))),
        [single] => Ok(*single),
        _ => Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: rule label `[{rule_label}]` matched multiple rules"
        ))),
    }
}

fn rule_span_matches(
    span_text: &str,
    spaced_prefix: &str,
    compact_prefix: &str,
    rule_label: &str,
) -> bool {
    let trimmed = span_text.trim_start();
    trimmed.starts_with(spaced_prefix)
        || trimmed.starts_with(compact_prefix)
        || has_k_attr_arg(span_text, "label", rule_label)
}

fn collect_production_spans(source: &str) -> Vec<ProductionSpan> {
    let mut decl_ranges = Vec::new();
    let mut current_start: Option<usize> = None;
    let mut offset = 0_usize;

    for segment in source.split_inclusive('\n') {
        let trimmed = segment.trim_start();
        if let Some(start) = current_start
            && offset > start
            && is_top_level_k_decl(trimmed)
        {
            decl_ranges.push((start, trim_trailing_non_code_lines(source, start, offset)));
            current_start = None;
        }
        if current_start.is_none() && trimmed.starts_with("syntax ") {
            current_start = Some(offset);
        }
        offset += segment.len();
    }

    if let Some(start) = current_start {
        decl_ranges.push((start, trim_trailing_non_code_lines(source, start, source.len())));
    }

    let mut spans = Vec::new();
    for (decl_start, decl_end) in decl_ranges {
        let decl_text = &source[decl_start..decl_end];
        let mut alt_starts = vec![decl_start];
        let mut rel = 0_usize;
        for (line_idx, segment) in decl_text.split_inclusive('\n').enumerate() {
            if line_idx > 0 {
                let trimmed = segment.trim_start();
                if trimmed.starts_with('|') || trimmed.starts_with('>') {
                    alt_starts.push(decl_start + rel);
                }
            }
            rel += segment.len();
        }

        let alt_count = alt_starts.len();
        for (alt_index, &start) in alt_starts.iter().enumerate() {
            let raw_end = alt_starts.get(alt_index + 1).copied().unwrap_or(decl_end);
            let end = trim_trailing_non_code_lines(source, start, raw_end);
            let next_alt_start = if alt_index == 0 && alt_count > 1 {
                alt_starts.get(1).copied()
            } else {
                None
            };
            spans.push(ProductionSpan {
                start,
                end,
                alt_index,
                next_alt_start,
            });
        }
    }
    spans
}

fn find_production_span(
    mutation_id: &str,
    edit_idx: usize,
    source: &str,
    prod_label: &str,
) -> Result<ProductionSpan, CheckError> {
    let spans = collect_production_spans(source);
    let attr_matches: Vec<ProductionSpan> = spans
        .iter()
        .copied()
        .filter(|span| matches_production_attr(&source[span.start..span.end], prod_label))
        .collect();

    if !attr_matches.is_empty() {
        return match attr_matches.as_slice() {
            [single] => Ok(*single),
            _ => Err(CheckError::Serialization(format!(
                "mutation `{mutation_id}` edit #{edit_idx}: production `{prod_label}` matched multiple syntax productions"
            ))),
        };
    }

    let text_matches: Vec<ProductionSpan> = spans
        .into_iter()
        .filter(|span| source[span.start..span.end].contains(prod_label))
        .collect();

    match text_matches.as_slice() {
        [] => Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: production `{prod_label}` not found"
        ))),
        [single] => Ok(*single),
        _ => Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` edit #{edit_idx}: production `{prod_label}` matched multiple syntax productions"
        ))),
    }
}

fn matches_production_attr(span_text: &str, prod_label: &str) -> bool {
    has_k_attr_arg(span_text, "symbol", prod_label)
        || has_k_attr_arg(span_text, "klabel", prod_label)
        || has_k_attr_arg(span_text, "label", prod_label)
}

fn trim_trailing_non_code_lines(source: &str, start: usize, end: usize) -> usize {
    let mut trimmed_end = end;
    while trimmed_end > start {
        let prefix = &source[start..trimmed_end];
        let search_end = prefix.strip_suffix('\n').unwrap_or(prefix);
        let line_rel_start = search_end.rfind('\n').map_or(0, |idx| idx + 1);
        let line = &prefix[line_rel_start..];
        let stripped = line.trim();
        if stripped.is_empty() || stripped.starts_with("//") {
            trimmed_end = start + line_rel_start;
        } else {
            break;
        }
    }
    trimmed_end
}

fn has_k_attr_arg(text: &str, attr_name: &str, expected_value: &str) -> bool {
    let bytes = text.as_bytes();
    let mut idx = 0_usize;
    while idx < bytes.len() {
        match bytes[idx] {
            b'"' => idx = skip_string_literal(bytes, idx),
            b'/' if bytes.get(idx + 1) == Some(&b'/') => idx = skip_line_comment(bytes, idx),
            b'/' if bytes.get(idx + 1) == Some(&b'*') => idx = skip_block_comment(bytes, idx),
            b'[' => {
                let open = idx + 1;
                let close = find_matching_bracket(bytes, idx);
                if let Some(end) = close {
                    if attr_block_has_arg(&text[open..end], attr_name, expected_value) {
                        return true;
                    }
                    idx = end + 1;
                } else {
                    break;
                }
            }
            _ => idx += 1,
        }
    }
    false
}

fn attr_block_has_arg(block: &str, attr_name: &str, expected_value: &str) -> bool {
    let bytes = block.as_bytes();
    let needle = attr_name.as_bytes();
    let mut idx = 0_usize;
    while idx + needle.len() < bytes.len() {
        match bytes[idx] {
            b'"' => {
                idx = skip_string_literal(bytes, idx);
                continue;
            }
            b'/' if bytes.get(idx + 1) == Some(&b'/') => {
                idx = skip_line_comment(bytes, idx);
                continue;
            }
            b'/' if bytes.get(idx + 1) == Some(&b'*') => {
                idx = skip_block_comment(bytes, idx);
                continue;
            }
            _ => {}
        }

        let boundary_ok = idx == 0 || !is_attr_ident_byte(bytes[idx - 1]);
        if boundary_ok
            && bytes[idx..].starts_with(needle)
            && bytes.get(idx + needle.len()) == Some(&b'(')
        {
            let paren_open = idx + needle.len();
            if let Some(paren_close) = find_matching_paren(bytes, paren_open) {
                let raw_arg = block[paren_open + 1..paren_close].trim();
                if raw_arg == expected_value
                    || raw_arg
                        .strip_prefix('"')
                        .and_then(|s| s.strip_suffix('"'))
                        == Some(expected_value)
                {
                    return true;
                }
                idx = paren_close + 1;
                continue;
            }
        }
        idx += 1;
    }
    false
}

const fn is_attr_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn skip_string_literal(bytes: &[u8], start: usize) -> usize {
    let mut idx = start + 1;
    while idx < bytes.len() {
        if bytes[idx] == b'\\' {
            idx = (idx + 2).min(bytes.len());
        } else if bytes[idx] == b'"' {
            return idx + 1;
        } else {
            idx += 1;
        }
    }
    bytes.len()
}

fn skip_line_comment(bytes: &[u8], start: usize) -> usize {
    let mut idx = start + 2;
    while idx < bytes.len() {
        if bytes[idx] == b'\n' {
            return idx + 1;
        }
        idx += 1;
    }
    bytes.len()
}

fn skip_block_comment(bytes: &[u8], start: usize) -> usize {
    let mut idx = start + 2;
    while idx + 1 < bytes.len() {
        if bytes[idx] == b'*' && bytes[idx + 1] == b'/' {
            return idx + 2;
        }
        idx += 1;
    }
    bytes.len()
}

fn find_matching_bracket(bytes: &[u8], open_idx: usize) -> Option<usize> {
    let mut depth = 0_usize;
    let mut idx = open_idx;
    while idx < bytes.len() {
        match bytes[idx] {
            b'"' => idx = skip_string_literal(bytes, idx),
            b'/' if bytes.get(idx + 1) == Some(&b'/') => idx = skip_line_comment(bytes, idx),
            b'/' if bytes.get(idx + 1) == Some(&b'*') => idx = skip_block_comment(bytes, idx),
            b'[' => {
                depth += 1;
                idx += 1;
            }
            b']' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(idx);
                }
                idx += 1;
            }
            _ => idx += 1,
        }
    }
    None
}

fn find_matching_paren(bytes: &[u8], open_idx: usize) -> Option<usize> {
    let mut depth = 0_usize;
    let mut idx = open_idx;
    while idx < bytes.len() {
        match bytes[idx] {
            b'"' => idx = skip_string_literal(bytes, idx),
            b'(' => {
                depth += 1;
                idx += 1;
            }
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(idx);
                }
                idx += 1;
            }
            _ => idx += 1,
        }
    }
    None
}

fn apply_module_insert(
    mutation_id: &str,
    insert_idx: usize,
    source: &str,
    module_name: &str,
    text: &str,
) -> Result<String, CheckError> {
    let mut in_module = false;
    let mut insert_pos: Option<usize> = None;
    let mut offset = 0_usize;

    for segment in source.split_inclusive('\n') {
        let trimmed = segment.trim();
        if !in_module {
            if let Some(rest) = trimmed.strip_prefix("module")
                && let Some(first_token) = rest.split_whitespace().next()
                && first_token == module_name
            {
                in_module = true;
            }
        } else if trimmed == "endmodule" {
            insert_pos = Some(offset);
            break;
        }
        offset += segment.len();
    }

    let Some(pos) = insert_pos else {
        return Err(CheckError::Serialization(format!(
            "mutation `{mutation_id}` insert #{insert_idx}: module `{module_name}` / `endmodule` not found"
        )));
    };

    let mut out = String::with_capacity(source.len() + text.len() + 2);
    out.push_str(&source[..pos]);
    out.push_str(text);
    if !text.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(&source[pos..]);
    Ok(out)
}

fn is_top_level_k_decl(line: &str) -> bool {
    let trimmed = line.trim();
    trimmed.starts_with("rule ")
        || trimmed.starts_with("rule[")
        || trimmed.starts_with("claim ")
        || trimmed.starts_with("claim[")
        || trimmed.starts_with("context ")
        || trimmed.starts_with("context[")
        || trimmed.starts_with("syntax ")
        || trimmed.starts_with("configuration ")
        || trimmed.starts_with("imports ")
        || trimmed.starts_with("module ")
        || trimmed == "endmodule"
        || trimmed.starts_with("endmodule ")
        || trimmed.starts_with("endmodule//")
}

fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

fn update_opt_str(hasher: &mut blake3::Hasher, value: Option<&str>) {
    match value {
        Some(text) => {
            hasher.update(&[1_u8]);
            update_len_prefixed(hasher, text.as_bytes());
        }
        None => {
            hasher.update(&[0_u8]);
        }
    }
}

// =============================================================================
// Fast parallel mutant parse-checking (`--resolve-only --parse`)
// =============================================================================

/// Single mutation row whose patched specification failed outer or rule-level parsing.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationParseFailure {
    /// Mutation identifier from `MUTATIONS.toml`.
    pub id: String,
    /// Target `.k` file associated with the parse or resolution failure.
    pub file: PathBuf,
    /// Parse, lowering, or anchor-resolution diagnostic.
    pub error: String,
}

/// Summary report returned by [`parse_check_flow_mutations`] and
/// [`parse_check_mutations_with_workspace`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationParseReport {
    /// Total mutations checked.
    pub total: usize,
    /// Mutations whose patched spec parsed cleanly.
    pub passed: usize,
    /// Mutations whose patched spec failed to resolve or parse.
    pub failed: usize,
    /// Mutations verified via incremental rule-bubble patching against the compiled baseline grammar.
    pub incremental_checked: usize,
    /// Mutations verified via full frontend compilation fallback (e.g. inserts, deletions, syntax edits).
    pub full_compile_checked: usize,
    /// Wall-clock duration in milliseconds (including baseline grammar compilation when applicable).
    pub elapsed_ms: u64,
    /// Detailed failure diagnostics in deterministic catalog order.
    pub failures: Vec<MutationParseFailure>,
}

impl MutationParseReport {
    /// Returns `true` when every mutation in the checked catalog parsed without error.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.failed == 0
    }
}

/// Compiles `flow`'s baseline K specification grammar once, then applies and parse-checks every
/// mutation in `catalog` in parallel without executing any corpus cases.
///
/// For each mutant:
/// 1. Applies all `[[mutation.edit]]` and `[[mutation.insert]]` operations in memory.
/// 2. Runs outer K syntax parsing ([`parse_outer_file`]) on every modified `.k` file.
/// 3. Parse-checks every modified rule bubble against the compiled baseline grammar via
///    [`CompiledWorkspace::patch_rules_to_workspace`], falling back to full
///    [`CompiledWorkspace::compile_from_sources`] whenever declarations, syntax productions,
///    unlabeled rules, deletions, or module inserts are involved.
///
/// # Errors
/// Returns [`CheckError`] if loading or compiling the baseline specification fails or if the
/// worker thread pool cannot be initialized.
pub fn parse_check_flow_mutations(
    flow: &FlowConfig,
    catalog: &MutationCatalog,
) -> Result<MutationParseReport, CheckError> {
    let started = Instant::now();
    let compile_opts = flow.compile_options();
    let sources = load_sources_from_disk(&compile_opts)?;
    let workspace =
        CompiledWorkspace::compile_from_sources(&sources, &compile_opts, &NULL_TELEMETRY_SINK)?;
    let default_entry = flow
        .spec
        .entry_relative
        .file_name()
        .map_or_else(|| flow.spec.entry_relative.clone(), PathBuf::from);
    let mut report = parse_check_mutations_with_workspace(
        &workspace,
        &sources,
        &compile_opts,
        &default_entry,
        catalog,
    )?;
    report.elapsed_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
    Ok(report)
}

/// Applies and parse-checks every mutation in `catalog` in parallel against an already-compiled
/// baseline [`CompiledWorkspace`] and its loaded [`SourceFile`] closure.
///
/// # Errors
/// Returns [`CheckError`] only if the persistent check worker pool cannot be initialized; per-mutant
/// resolution, outer-syntax, and inner rule-parse errors are reported in
/// [`MutationParseReport::failures`].
pub fn parse_check_mutations_with_workspace(
    workspace: &CompiledWorkspace,
    sources: &[SourceFile],
    compile_options: &CompileOptions,
    default_entry: &Path,
    catalog: &MutationCatalog,
) -> Result<MutationParseReport, CheckError> {
    let started = Instant::now();
    // Pre-parse each baseline disk `.k` file once so every mutant can diff its outer AST
    // against the baseline and incrementally check only the changed/inserted rule bubbles.
    let baseline_outer: Vec<Option<OuterFile>> = sources
        .iter()
        .map(|sf| {
            is_disk_k_source(&sf.path)
                .then(|| parse_outer_file(&sf.contents).ok())
                .flatten()
        })
        .collect();

    let pool = check_thread_pool()?;
    let outcomes: Vec<SingleMutationParseOutcome> = pool.install(|| {
        catalog
            .mutation
            .par_iter()
            .map(|spec| {
                parse_check_single_mutation(
                    spec,
                    workspace,
                    sources,
                    &baseline_outer,
                    compile_options,
                    default_entry,
                )
            })
            .collect()
    });

    let mut passed = 0_usize;
    let mut failed = 0_usize;
    let mut incremental_checked = 0_usize;
    let mut full_compile_checked = 0_usize;
    let mut failures = Vec::new();

    for outcome in outcomes {
        match outcome {
            SingleMutationParseOutcome::PassedIncremental => {
                passed += 1;
                incremental_checked += 1;
            }
            SingleMutationParseOutcome::PassedFullCompile => {
                passed += 1;
                full_compile_checked += 1;
            }
            SingleMutationParseOutcome::Failed {
                failure,
                incremental,
            } => {
                failed += 1;
                if incremental {
                    incremental_checked += 1;
                } else {
                    full_compile_checked += 1;
                }
                failures.push(failure);
            }
        }
    }

    Ok(MutationParseReport {
        total: catalog.mutation.len(),
        passed,
        failed,
        incremental_checked,
        full_compile_checked,
        elapsed_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
        failures,
    })
}

enum SingleMutationParseOutcome {
    PassedIncremental,
    PassedFullCompile,
    Failed {
        failure: MutationParseFailure,
        incremental: bool,
    },
}

struct ParseCheckPatchedSources {
    sources: Vec<SourceFile>,
    modified_indices: Vec<usize>,
}

fn is_disk_k_source(path: &Path) -> bool {
    !path.starts_with("builtin/")
}

fn find_k_source_index(sources: &[SourceFile], target: &Path) -> Option<usize> {
    if let Some(pos) = sources
        .iter()
        .position(|s| is_disk_k_source(&s.path) && s.path.ends_with(target))
    {
        return Some(pos);
    }
    let target_name = target.file_name()?;
    sources
        .iter()
        .position(|s| is_disk_k_source(&s.path) && s.path.file_name() == Some(target_name))
}

fn outer_sentence_slice<'a>(src: &'a str, sent: &OuterSentence) -> Option<&'a str> {
    let span = match sent {
        OuterSentence::Syntax(s) => s.span,
        OuterSentence::Priority(p) => p.span,
        OuterSentence::Associativity(a) => a.span,
        OuterSentence::Lexical(l) => l.span,
        OuterSentence::Bubble(b) => b.span,
    };
    let start = usize::try_from(span.start).ok()?;
    let end = usize::try_from(span.end).ok()?;
    src.get(start..end)
}

const fn is_rule_or_claim_bubble(sent: &OuterSentence) -> bool {
    matches!(
        sent,
        OuterSentence::Bubble(b) if matches!(b.kind, BubbleKind::Rule | BubbleKind::Claim)
    )
}

/// Compares a patched `.k` file's outer AST against the baseline.
/// Returns `Some(changed_bubbles)` when only `rule`/`claim` bubbles changed (edited, inserted,
/// or deleted) and all `requires`, module headers, `imports`, `syntax`, `configuration`, and
/// `context` declarations are unchanged; returns `None` when full recompilation is required.
fn diff_outer_file_for_rule_bubbles(
    base_src: &str,
    base_outer: &OuterFile,
    patched_src: &str,
    patched_outer: &OuterFile,
) -> Option<Vec<RuleBubble>> {
    if base_outer.requires.len() != patched_outer.requires.len()
        || base_outer
            .requires
            .iter()
            .zip(&patched_outer.requires)
            .any(|(a, b)| a.path != b.path)
    {
        return None;
    }
    if base_outer.modules.len() != patched_outer.modules.len() {
        return None;
    }

    let mut changed_bubbles = Vec::new();
    for (base_mod, patch_mod) in base_outer.modules.iter().zip(&patched_outer.modules) {
        if base_mod.name != patch_mod.name || base_mod.attributes != patch_mod.attributes {
            return None;
        }
        if base_mod.imports.len() != patch_mod.imports.len()
            || base_mod
                .imports
                .iter()
                .zip(&patch_mod.imports)
                .any(|(a, b)| a.module != b.module || a.public != b.public)
        {
            return None;
        }

        // Verify every non-rule declaration (syntax, priority, assoc, lexical, configuration,
        // context) is unchanged in order and source text.
        let mut base_non_rules = base_mod
            .sentences
            .iter()
            .filter(|s| !is_rule_or_claim_bubble(s));
        let mut patch_non_rules = patch_mod
            .sentences
            .iter()
            .filter(|s| !is_rule_or_claim_bubble(s));
        loop {
            match (base_non_rules.next(), patch_non_rules.next()) {
                (Some(a), Some(b)) => {
                    if outer_sentence_slice(base_src, a) != outer_sentence_slice(patched_src, b) {
                        return None;
                    }
                }
                (None, None) => break,
                _ => return None,
            }
        }

        // Collect all baseline rule/claim bubbles by semantic key (ignoring byte spans) so we
        // only parse-check newly edited or inserted bubbles.
        let base_bubbles: FxHashSet<(
            BubbleKind,
            Option<&str>,
            &str,
            &[kayo_frontend::OuterAttribute],
        )> = base_mod
            .sentences
            .iter()
            .filter_map(|s| match s {
                OuterSentence::Bubble(b) if matches!(b.kind, BubbleKind::Rule | BubbleKind::Claim) => {
                    Some((
                        b.kind,
                        b.label.as_deref(),
                        b.raw_content.as_str(),
                        b.attributes.as_slice(),
                    ))
                }
                _ => None,
            })
            .collect();

        for sent in &patch_mod.sentences {
            if let OuterSentence::Bubble(b) = sent
                && matches!(b.kind, BubbleKind::Rule | BubbleKind::Claim)
            {
                let key = (
                    b.kind,
                    b.label.as_deref(),
                    b.raw_content.as_str(),
                    b.attributes.as_slice(),
                );
                if !base_bubbles.contains(&key) {
                    changed_bubbles.push(b.clone());
                }
            }
        }
    }

    Some(changed_bubbles)
}

fn parse_check_single_mutation(
    spec: &MutationSpec,
    workspace: &CompiledWorkspace,
    sources: &[SourceFile],
    baseline_outer: &[Option<OuterFile>],
    compile_options: &CompileOptions,
    default_entry: &Path,
) -> SingleMutationParseOutcome {
    let patched = match apply_mutation_for_parse_check(spec, sources, default_entry) {
        Ok(patched) => patched,
        Err((file, error)) => {
            return SingleMutationParseOutcome::Failed {
                failure: MutationParseFailure {
                    id: spec.id.clone(),
                    file,
                    error,
                },
                incremental: false,
            };
        }
    };

    // Step 1: Outer K parse on every modified `.k` file immediately catches unclosed brackets,
    // missing `endmodule`, malformed module/rule headers, and broken top-level declarations.
    // Simultaneously diff against the pre-parsed baseline outer AST to collect only changed
    // or inserted rule/claim bubbles.
    let mut incremental_eligible = true;
    let mut changed_by_file: Vec<(PathBuf, Vec<RuleBubble>)> = Vec::new();
    for &idx in &patched.modified_indices {
        let sf = &patched.sources[idx];
        let patched_outer = match parse_outer_file(&sf.contents) {
            Ok(outer) => outer,
            Err(err) => {
                return SingleMutationParseOutcome::Failed {
                    failure: MutationParseFailure {
                        id: spec.id.clone(),
                        file: sf.path.clone(),
                        error: err.to_string(),
                    },
                    incremental: true,
                };
            }
        };
        if incremental_eligible {
            if let Some(base_outer) = baseline_outer.get(idx).and_then(Option::as_ref)
                && let Some(changed) = diff_outer_file_for_rule_bubbles(
                    &sources[idx].contents,
                    base_outer,
                    &sf.contents,
                    &patched_outer,
                )
            {
                if !changed.is_empty() {
                    changed_by_file.push((sf.path.clone(), changed));
                }
            } else {
                incremental_eligible = false;
            }
        }
    }

    // Step 2: Fast incremental rule-bubble parse + lowering against the compiled baseline
    // grammar, handling labeled rules, unlabeled rules, rule deletions, and rule insertions
    // without cloning the definition or recompiling unchanged rules.
    if incremental_eligible {
        for (file, bubbles) in &changed_by_file {
            if let Err(err) = workspace.check_rule_bubbles(bubbles) {
                return SingleMutationParseOutcome::Failed {
                    failure: MutationParseFailure {
                        id: spec.id.clone(),
                        file: file.clone(),
                        error: err.to_string(),
                    },
                    incremental: true,
                };
            }
        }
        return SingleMutationParseOutcome::PassedIncremental;
    }

    let primary_file = patched
        .modified_indices
        .first()
        .map_or_else(|| default_entry.to_path_buf(), |&i| patched.sources[i].path.clone());

    // Step 3: Full frontend parse + lowering fallback when a syntax, configuration, context,
    // import, or module header declaration changed.
    match CompiledWorkspace::compile_from_sources(
        &patched.sources,
        compile_options,
        &NULL_TELEMETRY_SINK,
    ) {
        Ok(_) => SingleMutationParseOutcome::PassedFullCompile,
        Err(err) => SingleMutationParseOutcome::Failed {
            failure: MutationParseFailure {
                id: spec.id.clone(),
                file: primary_file,
                error: err.to_string(),
            },
            incremental: false,
        },
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "applies single-file and multi-module fallback edits and inserts for parse checking"
)]
fn apply_mutation_for_parse_check(
    spec: &MutationSpec,
    sources: &[SourceFile],
    default_entry: &Path,
) -> Result<ParseCheckPatchedSources, (PathBuf, String)> {
    let mut working: Vec<SourceFile> = sources.to_vec();
    let mut modified: BTreeSet<usize> = BTreeSet::new();

    for (edit_idx, edit) in spec.edit.iter().enumerate() {
        let single_edit_spec = MutationSpec {
            id: spec.id.clone(),
            misunderstanding: spec.misunderstanding.clone(),
            expect: spec.expect,
            edit: vec![edit.clone()],
            insert: Vec::new(),
            waived: None,
            while_waived: None,
            killers: Vec::new(),
        };
        let requested_file = edit.resolved_file(default_entry);

        let direct_idx = find_k_source_index(&working, requested_file);
        let applied_idx = if let Some(idx) = direct_idx
            && let Ok(updated) = single_edit_spec.apply_to_source_with_default(
                requested_file,
                default_entry,
                &working[idx].contents,
            ) {
            working[idx].contents = updated;
            idx
        } else {
            let mut matches: Vec<(usize, String)> = Vec::new();
            for (idx, sf) in working.iter().enumerate() {
                if !is_disk_k_source(&sf.path) {
                    continue;
                }
                if let Ok(updated) = single_edit_spec.apply_to_source_with_default(
                    requested_file,
                    default_entry,
                    &sf.contents,
                ) {
                    matches.push((idx, updated));
                }
            }
            match matches.len() {
                1 => {
                    let (idx, updated) = matches.remove(0);
                    working[idx].contents = updated;
                    idx
                }
                0 => {
                    return Err((
                        requested_file.to_path_buf(),
                        format!(
                            "mutation `{}` edit #{edit_idx}: anchor not found in `{}` or any required spec module",
                            spec.id,
                            requested_file.display()
                        ),
                    ));
                }
                n => {
                    return Err((
                        requested_file.to_path_buf(),
                        format!(
                            "mutation `{}` edit #{edit_idx}: anchor matched {n} spec modules ambiguously",
                            spec.id
                        ),
                    ));
                }
            }
        };
        modified.insert(applied_idx);
    }

    for (ins_idx, ins) in spec.insert.iter().enumerate() {
        let single_ins_spec = MutationSpec {
            id: spec.id.clone(),
            misunderstanding: spec.misunderstanding.clone(),
            expect: spec.expect,
            edit: Vec::new(),
            insert: vec![ins.clone()],
            waived: None,
            while_waived: None,
            killers: Vec::new(),
        };
        let requested_file = ins.resolved_file(default_entry);
        let direct_idx = find_k_source_index(&working, requested_file);
        if let Some(idx) = direct_idx
            && let Ok(updated) = single_ins_spec.apply_to_source_with_default(
                requested_file,
                default_entry,
                &working[idx].contents,
            )
        {
            working[idx].contents = updated;
            modified.insert(idx);
            continue;
        }
        let mut matches = Vec::new();
        for (idx, sf) in working.iter().enumerate() {
            if !is_disk_k_source(&sf.path) {
                continue;
            }
            if let Ok(updated) = single_ins_spec.apply_to_source_with_default(
                requested_file,
                default_entry,
                &sf.contents,
            ) {
                matches.push((idx, updated));
            }
        }
        if matches.len() == 1 {
            let (idx, updated) = matches.remove(0);
            working[idx].contents = updated;
            modified.insert(idx);
        } else {
            return Err((
                requested_file.to_path_buf(),
                format!(
                    "mutation `{}` insert #{ins_idx} into module `{}` matched {} files",
                    spec.id,
                    ins.module,
                    matches.len()
                ),
            ));
        }
    }

    Ok(ParseCheckPatchedSources {
        sources: working,
        modified_indices: modified.into_iter().collect(),
    })
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use kayo_kore::{Identifier, Pattern, Sort};
    use kayo_symbolic::RunRequest;
    use tempfile::tempdir;

    use super::{
        DEFAULT_MUTATION_FILE, FnMutationPatcher, MutantPatchDecision, MutationCampaign,
        MutationCampaignConfig, MutationCatalog, MutationExpectation, MutationKind,
        MutationOutcome, MutationOutcomeKind,
    };
    use crate::adapter::AdapterResponse;
    use crate::cas::CasStore;
    use crate::lockfile::{CaseHint, HintsFile};
    use crate::model::{CaseId, EvaluatorId, JudgePolicy, ProjectedValue, ProjectionKind, SpecId};
    use crate::runner::{AdapterEvaluator, CaseEvaluator};

    fn sample_request(tag: &str) -> RunRequest {
        RunRequest::single_path(Pattern::DomainValue {
            sort: Sort::Actual {
                name: Identifier::new("SortInt"),
                args: Box::new([]),
            },
            value: tag.to_owned(),
        })
    }

    #[test]
    fn parses_all_mutation_variants_and_applies_source_patches() {
        let toml = r#"
[[mutation]]
id = "single-edit"
misunderstanding = "replaces a guard"
  [[mutation.edit]]
  file = "kore.k"
  find = "rule foo(X) => ok"
  replace = "rule foo(X) => bad"

[[mutation]]
id = "rule-anchored-edit"
misunderstanding = "scoped to labeled rule"
  [[mutation.edit]]
  file = "kore.k"
  rule = "r-two"
  find = "=> true"
  replace = "=> false"

[[mutation]]
id = "delete-edit"
misunderstanding = "drops check clause"
  [[mutation.edit]]
  file = "kore.k"
  find = " andBool guard(X)"
  replace = ""

[[mutation]]
id = "equiv-mutant"
misunderstanding = "equivalent rewrite"
expect = "survive"
  [[mutation.edit]]
  file = "kore.k"
  find = "rule foo(X) => ok"
  replace = "rule foo(X) => ok"

[[mutation]]
id = "insert-mutant"
misunderstanding = "adds extra cut rule"
  [[mutation.insert]]
  file = "kore.k"
  module = "DEMO-SPEC"
  text = "  rule cut(X) => done"
"#;

        let catalog = MutationCatalog::from_toml_str(toml).expect("parse catalog");
        catalog.validate().expect("catalog valid");
        assert_eq!(catalog.len(), 5);

        let stats = catalog.stats();
        assert_eq!(stats.total_mutations, 5);
        assert_eq!(stats.by_kind.get(&MutationKind::SingleEdit), Some(&3));
        assert_eq!(stats.by_kind.get(&MutationKind::DeleteEdit), Some(&1));
        assert_eq!(stats.by_kind.get(&MutationKind::ModuleInsert), Some(&1));
        assert_eq!(
            stats.by_expectation.get(&MutationExpectation::Survive),
            Some(&1)
        );
        assert_eq!(stats.deletion_edits, 1);
        assert_eq!(stats.rule_anchored_edits, 1);
        assert_eq!(stats.total_inserts, 1);

        let source = "\
module DEMO-SPEC
  rule foo(X) => ok
  rule [r-one]: check(X) => true requires ok(X) andBool guard(X)
  rule [r-two]: check(X) => true
endmodule
";
        let p = Path::new("kore.k");

        let patched_single = catalog
            .get("single-edit")
            .expect("single-edit")
            .apply_to_source(p, source)
            .expect("apply single");
        assert!(patched_single.contains("rule foo(X) => bad"));

        let patched_rule = catalog
            .get("rule-anchored-edit")
            .expect("rule-anchored-edit")
            .apply_to_source(p, source)
            .expect("apply rule-anchored");
        assert!(patched_rule.contains("rule [r-one]: check(X) => true"));
        assert!(patched_rule.contains("rule [r-two]: check(X) => false"));

        let patched_delete = catalog
            .get("delete-edit")
            .expect("delete-edit")
            .apply_to_source(p, source)
            .expect("apply delete");
        assert!(!patched_delete.contains(" andBool guard(X)"));

        let patched_insert = catalog
            .get("insert-mutant")
            .expect("insert-mutant")
            .apply_to_source(p, source)
            .expect("apply insert");
        assert!(patched_insert.contains("  rule cut(X) => done\nendmodule"));
    }

    fn sample_campaign_catalog() -> MutationCatalog {
        MutationCatalog::from_toml_str(
            r#"
[[mutation]]
id = "m-killed"
misunderstanding = "diverges on case c3"
  [[mutation.edit]]
  file = "kore.k"
  find = "a"
  replace = "b"

[[mutation]]
id = "m-equiv"
misunderstanding = "equivalent"
expect = "survive"
  [[mutation.edit]]
  file = "kore.k"
  find = "a"
  replace = "a"

[[mutation]]
id = "m-waived"
misunderstanding = "waived mutant"
  [[mutation.edit]]
  file = "kore.k"
  find = "c"
  replace = "d"

[[mutation]]
id = "m-build-err"
misunderstanding = "fails to patch"
  [[mutation.edit]]
  file = "kore.k"
  find = "e"
  replace = "f"
"#,
        )
        .expect("parse catalog")
    }

    fn build_sample_cases_and_hints() -> (Vec<(CaseId, RunRequest, JudgePolicy)>, HintsFile) {
        let mut cases = Vec::new();
        let mut hints = HintsFile::default();
        for (idx, name) in ["c1", "c2", "c3"].iter().enumerate() {
            let id = CaseId((*name).to_owned());
            let polls = u64::try_from((idx + 1) * 10).unwrap_or(10);
            let steps = u64::try_from(idx + 1).unwrap_or(1);
            hints.record_case_hint(
                id.clone(),
                CaseHint {
                    polls: Some(polls),
                    steps: Some(steps),
                },
            );
            cases.push((
                id,
                sample_request(&(idx + 1).to_string()),
                JudgePolicy::baseline_agreement(),
            ));
        }
        (cases, hints)
    }

    #[test]
    fn mutation_campaign_honors_killer_first_hints_and_cas_caching() {
        let dir = tempdir().expect("create tempdir");
        let cas = CasStore::open(dir.path().join("cas")).expect("open cas");
        let catalog = sample_campaign_catalog();

        let baseline_id = EvaluatorId::Baseline(SpecId("kore".to_owned()));
        let baseline: Arc<dyn CaseEvaluator> =
            Arc::new(AdapterEvaluator::new(baseline_id, |req| {
                Ok(AdapterResponse::ok(
                    req.id,
                    ProjectedValue::Text(format!("base:{}", req.case.0)),
                    1,
                    1,
                ))
            }));

        let live_mutant_calls = Arc::new(AtomicUsize::new(0));
        let calls_ref = Arc::clone(&live_mutant_calls);
        let patcher = FnMutationPatcher::new(move |spec| match spec.id.as_str() {
            "m-killed" => {
                let counter = Arc::clone(&calls_ref);
                let eval: Arc<dyn CaseEvaluator> = Arc::new(AdapterEvaluator::new(
                    EvaluatorId::Mutant {
                        spec: SpecId("kore".to_owned()),
                        mutation: spec.id.clone(),
                    },
                    move |req| {
                        counter.fetch_add(1, Ordering::Relaxed);
                        let value = if req.case.0 == "c3" {
                            "mutated:c3".to_owned()
                        } else {
                            format!("base:{}", req.case.0)
                        };
                        Ok(AdapterResponse::ok(req.id, ProjectedValue::Text(value), 1, 1))
                    },
                ));
                MutantPatchDecision::Evaluate(eval)
            }
            "m-equiv" => MutantPatchDecision::Pruned {
                reason: "equivalent mutant".to_owned(),
            },
            _ => MutantPatchDecision::BuildError {
                reason: "synthetic parse error".to_owned(),
            },
        });

        let (cases, mut hints) = build_sample_cases_and_hints();
        let config = MutationCampaignConfig::new(
            SpecId("kore".to_owned()),
            ProjectionKind::Cell {
                name: "answer".to_owned(),
            },
        )
        .with_waiver("m-waived", "temporary corpus waiver");

        let campaign = MutationCampaign::new(config).with_cas(&cas);
        let cold = campaign
            .run(&catalog, &baseline, &patcher, &cases, &mut hints, None)
            .expect("cold campaign succeeds");

        assert_eq!(cold.total, 4);
        assert_eq!(cold.killed, 1);
        assert_eq!(cold.equivalent_survived, 1);
        assert_eq!(cold.waived, 1);
        assert_eq!(cold.build_errors, 1);
        assert_eq!(cold.results[0].outcome.kind(), MutationOutcomeKind::Killed);
        assert_eq!(live_mutant_calls.load(Ordering::Relaxed), 3);
        assert_eq!(
            hints.fastest_killers.get("m-killed"),
            Some(&vec![CaseId("c3".to_owned())])
        );

        live_mutant_calls.store(0, Ordering::Relaxed);
        let warm = campaign
            .run(&catalog, &baseline, &patcher, &cases, &mut hints, None)
            .expect("warm campaign succeeds");

        assert_eq!(warm.killed, 1);
        assert_eq!(warm.results[0].evaluated_cases, vec![CaseId("c3".to_owned())]);
        assert_eq!(warm.cache_hits, 1);
        assert_eq!(warm.cache_misses, 0);
        assert_eq!(live_mutant_calls.load(Ordering::Relaxed), 0);
        assert!(matches!(
            warm.results[0].outcome,
            MutationOutcome::Killed { tried_cases: 1, .. }
        ));
    }

    #[test]
    fn optional_file_defaults_and_custom_default_file_work_on_edits_and_inserts() {
        let toml = r#"
[[mutation]]
id = "implicit-edit"
misunderstanding = "omits file to target corpus default definition"
expect = "kill"
  [[mutation.edit]]
  rule = "step-one"
  find = "=> ok"
  replace = "=> err"

[[mutation]]
id = "implicit-insert"
misunderstanding = "omits file on module insert"
  [[mutation.insert]]
  module = "SPEC"
  text = "  rule extra() => done"

[[mutation]]
id = "explicit-file"
misunderstanding = "keeps explicit file targeting intact"
  [[mutation.edit]]
  file = "kore.k"
  find = "=> ok"
  replace = "=> bad"
"#;

        let catalog = MutationCatalog::from_toml_str(toml).expect("parse optional-file catalog");
        catalog.validate().expect("catalog validates");

        let default_stats = catalog.stats();
        assert!(default_stats.target_files.contains(Path::new(DEFAULT_MUTATION_FILE)));
        assert!(default_stats.target_files.contains(Path::new("kore.k")));

        let custom_default = Path::new("semantics.k");
        let custom_stats = catalog.stats_with_default(custom_default);
        assert!(custom_stats.target_files.contains(custom_default));
        assert!(!custom_stats.target_files.contains(Path::new(DEFAULT_MUTATION_FILE)));
        assert!(custom_stats.target_files.contains(Path::new("kore.k")));

        let source = "\
module SPEC
  rule [step-one]: run(X) => ok
endmodule
";
        let implicit_edit = catalog.get("implicit-edit").expect("implicit-edit");
        assert!(implicit_edit.edit[0].file.is_none());
        assert!(implicit_edit.target_files().contains(Path::new("definition.k")));
        assert!(
            implicit_edit
                .target_files_with_default(custom_default)
                .contains(custom_default)
        );

        let patched_default = implicit_edit
            .apply_to_source(Path::new("definition.k"), source)
            .expect("apply using default definition.k");
        assert!(patched_default.contains("rule [step-one]: run(X) => err"));

        let untouched = implicit_edit
            .apply_to_source(Path::new("kore.k"), source)
            .expect("skip unrelated explicit file");
        assert_eq!(untouched, source);

        let patched_custom = implicit_edit
            .apply_to_source_with_default(custom_default, custom_default, source)
            .expect("apply using custom default file");
        assert!(patched_custom.contains("rule [step-one]: run(X) => err"));

        let implicit_insert = catalog.get("implicit-insert").expect("implicit-insert");
        let patched_ins = implicit_insert
            .apply_to_source(Path::new("definition.k"), source)
            .expect("apply implicit-file insert");
        assert!(patched_ins.contains("  rule extra() => done\nendmodule"));

        let explicit = catalog.get("explicit-file").expect("explicit-file");
        let patched_explicit = explicit
            .apply_to_source_with_default(Path::new("kore.k"), custom_default, source)
            .expect("explicit file overrides custom default");
        assert!(patched_explicit.contains("rule [step-one]: run(X) => bad"));

        let roundtrip = catalog.to_canonical_toml().expect("encode canonical toml");
        let reparsed = MutationCatalog::from_toml_str(&roundtrip).expect("reparse canonical toml");
        assert_eq!(reparsed, catalog);
        assert!(reparsed.get("implicit-edit").expect("reparse").edit[0].file.is_none());
    }

    #[test]
    fn delete_true_removes_rules_and_find_spans() {
        let toml = r#"
[[mutation]]
id = "delete-rule-prefix"
misunderstanding = "deletes entire labeled rule"
expect = "kill"
  [[mutation.edit]]
  rule = "invalid-read"
  delete = true

[[mutation]]
id = "delete-rule-attr"
misunderstanding = "deletes rule matched via [label(...)] attribute"
  [[mutation.edit]]
  rule = "attr-rule"
  delete = true

[[mutation]]
id = "delete-find-only"
misunderstanding = "deletes matched guard without specifying replace"
  [[mutation.edit]]
  rule = "keep-rule"
  find = " andBool guard(X)"
  delete = true
"#;

        let catalog = MutationCatalog::from_toml_str(toml).expect("parse rule delete catalog");
        catalog.validate().expect("rule delete catalog valid");
        let stats = catalog.stats();
        assert_eq!(stats.deletion_edits, 3);
        assert_eq!(stats.rule_anchored_edits, 3);
        assert_eq!(stats.by_kind.get(&MutationKind::DeleteEdit), Some(&3));

        let source = "\
module SPEC
  // comment before invalid-read
  rule [invalid-read]:
    read(X) => trap
    requires bad(X)

  // comment before keep-rule
  rule [keep-rule]:
    read(X) => ok
    requires valid(X) andBool guard(X)

  rule finish(X) => done [owise, label(attr-rule)]
endmodule
";
        let def_path = Path::new(DEFAULT_MUTATION_FILE);

        let del_rule = catalog
            .get("delete-rule-prefix")
            .expect("delete-rule-prefix")
            .apply_to_source(def_path, source)
            .expect("delete prefixed rule");
        assert!(!del_rule.contains("rule [invalid-read]:"));
        assert!(!del_rule.contains("read(X) => trap"));
        assert!(del_rule.contains("// comment before invalid-read"));
        assert!(del_rule.contains("// comment before keep-rule"));
        assert!(del_rule.contains("rule [keep-rule]:"));

        let del_attr_rule = catalog
            .get("delete-rule-attr")
            .expect("delete-rule-attr")
            .apply_to_source(def_path, source)
            .expect("delete attr-labeled rule");
        assert!(!del_attr_rule.contains("finish(X) => done"));
        assert!(del_attr_rule.contains("rule [keep-rule]:"));
        assert!(del_attr_rule.contains("endmodule"));

        let del_find = catalog
            .get("delete-find-only")
            .expect("delete-find-only")
            .apply_to_source(def_path, source)
            .expect("delete find span inside rule");
        assert!(!del_find.contains(" andBool guard(X)"));
        assert!(del_find.contains("requires valid(X)"));

        let roundtrip = catalog.to_canonical_toml().expect("encode delete catalog");
        let reparsed = MutationCatalog::from_toml_str(&roundtrip).expect("reparse delete catalog");
        assert_eq!(reparsed, catalog);
    }

    #[test]
    fn delete_true_removes_productions_in_single_and_multi_alt_blocks() {
        let toml = r#"
[[mutation]]
id = "delete-first-alt-prod"
misunderstanding = "deletes first alternative of multi-alternative syntax block"
  [[mutation.edit]]
  production = "done"
  delete = true

[[mutation]]
id = "delete-middle-alt-prod"
misunderstanding = "deletes middle alternative of multi-alternative syntax block"
  [[mutation.edit]]
  production = "open"
  delete = true

[[mutation]]
id = "delete-standalone-prod"
misunderstanding = "deletes standalone syntax production"
  [[mutation.edit]]
  production = "extraOp"
  delete = true
"#;

        let catalog = MutationCatalog::from_toml_str(toml).expect("parse prod delete catalog");
        catalog.validate().expect("prod delete catalog valid");
        let stats = catalog.stats();
        assert_eq!(stats.deletion_edits, 3);
        assert_eq!(stats.production_anchored_edits, 3);
        assert_eq!(stats.by_kind.get(&MutationKind::DeleteEdit), Some(&3));

        let source = "\
module SPEC
  syntax Answer ::= done(Set)           [symbol(done)]
                  | open(Set)           [symbol(open)]
                  | refused(String)     [symbol(refused)]

  syntax Extra ::= extraOp(Int) [klabel(extraOp)]
endmodule
";
        let def_path = Path::new(DEFAULT_MUTATION_FILE);

        let del_first = catalog
            .get("delete-first-alt-prod")
            .expect("delete-first-alt-prod")
            .apply_to_source(def_path, source)
            .expect("delete first production alternative");
        assert!(!del_first.contains("done(Set)"));
        assert!(del_first.contains("syntax Answer ::= open(Set)"));
        assert!(del_first.contains("| refused(String)"));

        let del_mid = catalog
            .get("delete-middle-alt-prod")
            .expect("delete-middle-alt-prod")
            .apply_to_source(def_path, source)
            .expect("delete middle production alternative");
        assert!(del_mid.contains("syntax Answer ::= done(Set)"));
        assert!(!del_mid.contains("open(Set)"));
        assert!(del_mid.contains("| refused(String)"));

        let del_standalone = catalog
            .get("delete-standalone-prod")
            .expect("delete-standalone-prod")
            .apply_to_source(def_path, source)
            .expect("delete standalone production");
        assert!(!del_standalone.contains("extraOp"));
        assert!(del_standalone.contains("syntax Answer ::="));
    }

    #[test]
    fn production_anchoring_scopes_edits_across_symbol_klabel_and_text_forms() {
        let toml = r#"
[[mutation]]
id = "right-shift-multi-edit"
misunderstanding = "changes >> token and format attribute in one production"
expect = "kill"
  [[mutation.edit]]
  production = "exprShiftRight"
  find = 'SourceExpr ">>" SourceExpr'
  replace = 'SourceExpr ">" ">" SourceExpr'

  [[mutation.edit]]
  production = "exprShiftRight"
  find = "format(%1 %2 %3)"
  replace = "format(%1 %2%3 %4)"

[[mutation]]
id = "prefix-safe-symbol"
misunderstanding = "matches exact symbol(shift) without colliding with symbol(shiftAssign)"
  [[mutation.edit]]
  production = "shift"
  find = '">>"'
  replace = '"<<"'

[[mutation]]
id = "text-fallback-production"
misunderstanding = "scopes to unlabeled syntax production by text"
  [[mutation.edit]]
  production = 'Exp "+" Exp'
  find = '"+"'
  replace = '"-"'
"#;

        let catalog = MutationCatalog::from_toml_str(toml).expect("parse production catalog");
        catalog.validate().expect("production catalog valid");
        let stats = catalog.stats();
        assert_eq!(stats.production_anchored_edits, 4);
        assert_eq!(
            catalog
                .get("right-shift-multi-edit")
                .expect("right-shift")
                .referenced_productions(),
            vec!["exprShiftRight", "exprShiftRight"]
        );

        let source = r#"module SYNTAX
  syntax SourceExpr ::= SourceExpr ">>" SourceExpr
                        [symbol(exprShiftRight), format(%1 %2 %3)]
                      | SourceExpr ">>=" SourceExpr
                        [symbol(exprShiftRightAssign), format(%1 %2 %3)]

  syntax Op ::= ">>" [klabel(shift)]
              | ">>=" [klabel(shiftAssign)]

  syntax Exp ::= Exp "+" Exp
               | Exp "*" Exp
endmodule
"#;
        let def_path = Path::new(DEFAULT_MUTATION_FILE);

        let patched_shift = catalog
            .get("right-shift-multi-edit")
            .expect("right-shift-multi-edit")
            .apply_to_source(def_path, source)
            .expect("apply multi-edit to production");
        assert!(patched_shift.contains(r#"SourceExpr ">" ">" SourceExpr"#));
        assert!(patched_shift.contains("[symbol(exprShiftRight), format(%1 %2%3 %4)]"));
        assert!(patched_shift.contains("[symbol(exprShiftRightAssign), format(%1 %2 %3)]"));

        let patched_prefix = catalog
            .get("prefix-safe-symbol")
            .expect("prefix-safe-symbol")
            .apply_to_source(def_path, source)
            .expect("apply exact klabel match");
        assert!(patched_prefix.contains(r#"syntax Op ::= "<<" [klabel(shift)]"#));
        assert!(patched_prefix.contains(r#"| ">>=" [klabel(shiftAssign)]"#));

        let patched_text = catalog
            .get("text-fallback-production")
            .expect("text-fallback-production")
            .apply_to_source(def_path, source)
            .expect("apply text-fallback production edit");
        assert!(patched_text.contains(r#"syntax Exp ::= Exp "-" Exp"#));
        assert!(patched_text.contains(r#"| Exp "*" Exp"#));
    }

    #[test]
    fn validates_invalid_edit_combinations_and_distinguishes_digests() {
        let invalid_cases = [
            r#"
[[mutation]]
id = "empty-delete"
misunderstanding = "delete with no target"
  [[mutation.edit]]
  delete = true
"#,
            r#"
[[mutation]]
id = "delete-with-replace"
misunderstanding = "delete with non-empty replace"
  [[mutation.edit]]
  rule = "r1"
  delete = true
  replace = "foo"
"#,
            r#"
[[mutation]]
id = "both-rule-and-production"
misunderstanding = "conflicting scopes"
  [[mutation.edit]]
  rule = "r1"
  production = "p1"
  find = "a"
  replace = "b"
"#,
            r#"
[[mutation]]
id = "missing-replace"
misunderstanding = "non-delete edit missing replace"
  [[mutation.edit]]
  find = "a"
"#,
            r#"
[[mutation]]
id = "blank-file"
misunderstanding = "explicit empty file string"
  [[mutation.edit]]
  file = "   "
  find = "a"
  replace = "b"
"#,
        ];

        for case in invalid_cases {
            let catalog = MutationCatalog::from_toml_str(case).expect("toml syntax valid");
            assert!(
                catalog.validate().is_err(),
                "expected validation failure for:\n{case}"
            );
        }

        let pair = MutationCatalog::from_toml_str(
            r#"
[[mutation]]
id = "m1"
misunderstanding = "delete rule"
  [[mutation.edit]]
  rule = "r1"
  delete = true

[[mutation]]
id = "m2"
misunderstanding = "delete production"
  [[mutation.edit]]
  production = "r1"
  delete = true
"#,
        )
        .expect("parse pair");
        assert_ne!(
            pair.mutation[0].content_digest(),
            pair.mutation[1].content_digest()
        );
    }

    #[test]
    fn empty_replace_multiline_and_single_line_deletes_matched_text() {
        let catalog = MutationCatalog::from_toml_str(
            r#"
[[mutation]]
id = "empty-triple-single-quote"
misunderstanding = "deleting matched text with empty literal multiline string"
  [[mutation.edit]]
  find = "  rule [drop-me]: foo => bar\n"
  replace = ''''''

[[mutation]]
id = "empty-double-quote"
misunderstanding = "deleting matched text with empty basic string"
  [[mutation.edit]]
  find = " requires X >Int 0"
  replace = ""
"#,
        )
        .expect("parse empty replace catalog");
        catalog.validate().expect("empty replace must validate");

        assert_eq!(catalog.mutation[0].edit[0].replace.as_deref(), Some(""));
        assert!(catalog.mutation[0].edit[0].is_deletion());
        assert_eq!(catalog.mutation[0].kind(), MutationKind::DeleteEdit);

        let src = "module M\n  rule [keep]: a => b\n  rule [drop-me]: foo => bar\n  rule [other]: x => y requires X >Int 0\nendmodule\n";
        let after_first = catalog.mutation[0]
            .apply_to_source(Path::new(DEFAULT_MUTATION_FILE), src)
            .expect("empty '''''' replace applies");
        assert_ne!(after_first, src, "empty replace must not be a no-op");
        assert!(!after_first.contains("drop-me"));
        assert!(after_first.contains("rule [keep]: a => b"));

        let after_second = catalog.mutation[1]
            .apply_to_source(Path::new(DEFAULT_MUTATION_FILE), src)
            .expect("empty \"\" replace applies");
        assert_ne!(after_second, src, "empty replace must not be a no-op");
        assert!(!after_second.contains("requires X >Int 0"));
        assert!(after_second.contains("rule [other]: x => y\n"));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end parse-check test covering clean, stray-andBool, broken-outer, and module-insert cases"
    )]
    fn parse_check_accepts_clean_mutations_and_rejects_stray_andbool_and_outer_syntax_errors() {
        let dir = tempfile::TempDir::new().expect("tempdir");
        let spec_path = dir.path().join("mini.k");
        let spec_source = r"module MINI-SYNTAX
  imports INT
  imports BOOL
  syntax Val ::= makeItems(Int) [function, total]
               | ok(Int)
               | fallback(Int)
               | makePast(Int) [function, total]
  syntax Bool ::= guardPast(Int) [function, total]
endmodule

module MINI
  imports MINI-SYNTAX
  rule [guard-past]: guardPast(N:Int) => N >Int 100
  rule [k224-make-items-read]: makeItems(N:Int) => ok(N) requires 0 <=Int N andBool notBool guardPast(N)
  rule [k224-make-items-fallback]: makeItems(N:Int) => fallback(N) [owise]
endmodule
";
        std::fs::write(&spec_path, spec_source).expect("write mini.k");

        let flow_path = dir.path().join("FLOW.toml");
        std::fs::write(
            &flow_path,
            r#"[spec]
entry = "mini.k"
main_module = "MINI"
syntax_module = "MINI-SYNTAX"

[corpus]
root = "."
"#,
        )
        .expect("write FLOW.toml");

        let catalog = MutationCatalog::from_toml_str(
            r#"
[[mutation]]
id = "clean-guard-flip"
misunderstanding = "valid mutation flipping the bound guard"
  [[mutation.edit]]
  file = "mini.k"
  find = "requires 0 <=Int N andBool notBool guardPast(N)"
  replace = "requires 0 <=Int N"

[[mutation]]
id = "k224-reader-takes-writer-unwritable"
misunderstanding = "prefix-only match leaves stray andBool in requires clause"
  [[mutation.edit]]
  file = "mini.k"
  find = "rule [k224-make-items-read]: makeItems(N:Int) => ok(N) requires 0 <=Int N"
  replace = "rule [k224-make-items-read]: makeItems(N:Int) => fallback(N)"

[[mutation]]
id = "broken-outer-missing-endmodule"
misunderstanding = "drops endmodule causing outer K parse error"
  [[mutation.edit]]
  file = "mini.k"
  find = "  rule [k224-make-items-fallback]: makeItems(N:Int) => fallback(N) [owise]\nendmodule"
  replace = "  rule [k224-make-items-fallback]: makeItems(N:Int) => fallback(N) [owise"

[[mutation]]
id = "clean-module-insert"
misunderstanding = "inserts a valid extra rule into MINI"
  [[mutation.insert]]
  file = "mini.k"
  module = "MINI"
  text = "  rule [extra-ok]: makeItems(0) => ok(0)"

[[mutation]]
id = "broken-module-insert"
misunderstanding = "inserts an unparseable rule into MINI"
  [[mutation.insert]]
  file = "mini.k"
  module = "MINI"
  text = "  rule [extra-bad]: makeItems(N:Int) => ok(N) requires andBool"
"#,
        )
        .expect("parse catalog");
        catalog.validate().expect("catalog validates");

        let flow = crate::flow_gate::FlowConfig::load(&flow_path).expect("load flow");
        let report = super::parse_check_flow_mutations(&flow, &catalog)
            .expect("parse_check_flow_mutations runs");

        assert_eq!(report.total, 5);
        assert_eq!(report.passed, 2, "report: {report:#?}");
        assert_eq!(report.failed, 3, "report: {report:#?}");
        assert!(!report.is_clean());
        assert_eq!(
            report.incremental_checked, 5,
            "expected all rule edits and rule inserts to run incrementally: {report:#?}"
        );
        assert_eq!(
            report.full_compile_checked, 0,
            "expected zero full-compile fallbacks for rule-only mutations: {report:#?}"
        );

        let failed_ids: Vec<&str> = report.failures.iter().map(|f| f.id.as_str()).collect();
        assert_eq!(
            failed_ids,
            vec![
                "k224-reader-takes-writer-unwritable",
                "broken-outer-missing-endmodule",
                "broken-module-insert",
            ]
        );
        for failure in &report.failures {
            assert!(
                failure.file.ends_with("mini.k"),
                "expected failing file mini.k, got {:?}",
                failure.file
            );
            assert!(
                !failure.error.trim().is_empty(),
                "expected non-empty error for {}",
                failure.id
            );
        }
    }
}
