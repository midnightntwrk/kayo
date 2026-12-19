//! Declarative corpus manifests, convention-based directory discovery (zero sidecar TOML files),
//! and structural KORE-to-KAST fast-path integration with malformed-input fallback classification.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use kayo_kore::{
    KastBridgeError, KastTerm, parse_definition_to_kast, parse_pattern_to_kast,
};
use serde::{Deserialize, Serialize};

use crate::cas::parse_digest_hex;
use crate::model::{
    CaseId, CheckDefinition, CheckError, EvaluatorId, JudgeMode, JudgePolicy,
    MetamorphicRelation, ProjectedValue, ProjectionKind, PropertyCheck, SpecId,
};

/// Default KORE definition filename inside a convention-based case directory.
pub const DEFAULT_DEFINITION_FILE: &str = "definition.kore";

/// Default candidate KORE program filenames inside a convention-based case directory.
pub const DEFAULT_PROGRAM_FILES: [&str; 2] = ["program.kore", "start.kore"];

/// Default candidate expectation filenames inside a convention-based case directory.
pub const DEFAULT_EXPECTATION_FILES: [&str; 3] = ["expect.kore", "expected.kore", "expect.txt"];

/// Outcome of loading a KORE pattern or definition via the structural KORE-to-KAST fast path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KastLoadOutcome {
    /// Input parsed strictly and bridged directly into a [`KastTerm`] without invoking a fallback parser.
    FastPath(KastTerm),
    /// Input is malformed KORE and must be routed to the `kore-syntax.k` refusal parser.
    RequiresFallbackParser {
        /// Diagnostic reason explaining why strict structural parsing rejected the input.
        reason: String,
    },
}

impl KastLoadOutcome {
    /// Returns the bridged [`KastTerm`] when the structural fast path succeeded.
    #[must_use]
    pub const fn as_fast_path(&self) -> Option<&KastTerm> {
        match self {
            Self::FastPath(term) => Some(term),
            Self::RequiresFallbackParser { .. } => None,
        }
    }

    /// Returns `true` when the input requires the fallback refusal parser.
    #[must_use]
    pub const fn requires_fallback_parser(&self) -> bool {
        matches!(self, Self::RequiresFallbackParser { .. })
    }
}

/// Parses a textual KORE program pattern via [`kayo_kore::parse_pattern_to_kast`],
/// returning [`KastLoadOutcome::RequiresFallbackParser`] when malformed KORE must be routed
/// to the `kore-syntax.k` refusal parser.
///
/// # Errors
/// Returns [`CheckError::Serialization`] if an unexpected structural bridge error occurs.
pub fn parse_program_pattern_fast(source: &str) -> Result<KastLoadOutcome, CheckError> {
    match parse_pattern_to_kast(source) {
        Ok(term) => Ok(KastLoadOutcome::FastPath(term)),
        Err(KastBridgeError::RequiresFallbackParser(err)) => {
            Ok(KastLoadOutcome::RequiresFallbackParser {
                reason: err.to_string(),
            })
        }
        Err(other) => Err(CheckError::Serialization(format!(
            "KORE pattern KAST bridge error: {other}"
        ))),
    }
}

/// Parses a textual KORE definition via [`kayo_kore::parse_definition_to_kast`],
/// returning [`KastLoadOutcome::RequiresFallbackParser`] when malformed KORE must be routed
/// to the `kore-syntax.k` refusal parser.
///
/// # Errors
/// Returns [`CheckError::Serialization`] if an unexpected structural bridge error occurs.
pub fn parse_definition_fast(source: &str) -> Result<KastLoadOutcome, CheckError> {
    match parse_definition_to_kast(source) {
        Ok(term) => Ok(KastLoadOutcome::FastPath(term)),
        Err(KastBridgeError::RequiresFallbackParser(err)) => {
            Ok(KastLoadOutcome::RequiresFallbackParser {
                reason: err.to_string(),
            })
        }
        Err(other) => Err(CheckError::Serialization(format!(
            "KORE definition KAST bridge error: {other}"
        ))),
    }
}

/// Convention-based discovery rule for locating executable KORE cases without per-case sidecar TOMLs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DiscoveryRule {
    /// Relative directory or glob pattern under the corpus root (supports `*`, `?`, and `**`).
    pub pattern: String,
    /// Filename of the KORE definition inside each discovered case directory.
    #[serde(default = "default_definition_file")]
    pub definition_file: String,
    /// Ordered candidate filenames for the KORE start/program pattern inside each case directory.
    #[serde(default = "default_program_files")]
    pub program_files: Vec<String>,
    /// Ordered candidate filenames for an optional expectation file inside each case directory.
    #[serde(default = "default_expectation_files")]
    pub expectation_files: Vec<String>,
    /// Optional prefix prepended to discovered [`CaseId`] values.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub id_prefix: Option<String>,
    /// Optional shared KORE definition path (relative to corpus root) for standalone `.kore` program files.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub shared_definition: Option<PathBuf>,
}

impl DiscoveryRule {
    /// Creates a convention-based discovery rule for `pattern` with standard KORE filenames.
    #[must_use]
    pub fn new(pattern: impl Into<String>) -> Self {
        Self {
            pattern: pattern.into(),
            definition_file: default_definition_file(),
            program_files: default_program_files(),
            expectation_files: default_expectation_files(),
            id_prefix: None,
            shared_definition: None,
        }
    }

    /// Overrides the expected KORE definition filename inside each case directory.
    #[must_use]
    pub fn with_definition_file(mut self, name: impl Into<String>) -> Self {
        self.definition_file = name.into();
        self
    }

    /// Overrides the ordered candidate program filenames inside each case directory.
    #[must_use]
    pub fn with_program_files(mut self, names: Vec<String>) -> Self {
        self.program_files = names;
        self
    }

    /// Overrides the ordered candidate expectation filenames inside each case directory.
    #[must_use]
    pub fn with_expectation_files(mut self, names: Vec<String>) -> Self {
        self.expectation_files = names;
        self
    }

    /// Sets a prefix prepended to every discovered [`CaseId`].
    #[must_use]
    pub fn with_id_prefix(mut self, prefix: impl Into<String>) -> Self {
        self.id_prefix = Some(prefix.into());
        self
    }

    /// Configures a shared KORE definition path for standalone `.kore` program files.
    #[must_use]
    pub fn with_shared_definition(mut self, path: impl Into<PathBuf>) -> Self {
        self.shared_definition = Some(path.into());
        self
    }
}

/// Single executable corpus case discovered from directory conventions without sidecar TOMLs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiscoveredCase {
    /// Deterministic case identifier.
    pub id: CaseId,
    /// Path to the case's KORE definition file.
    pub definition_path: PathBuf,
    /// Path to the case's start or program KORE pattern file.
    pub program_path: PathBuf,
    /// Optional path to an expectation file discovered alongside the case.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expectation_path: Option<PathBuf>,
    /// Optional trimmed expectation text read from `expectation_path`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expectation: Option<String>,
    /// Optional per-case judging policy resolved from a [`CorpusManifest`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub judge_policy: Option<JudgePolicy>,
}

impl DiscoveredCase {
    /// Reads and bridges this case's program file through the structural KORE-to-KAST fast path.
    ///
    /// # Errors
    /// Returns an error if the program file cannot be read or bridging fails unexpectedly.
    pub fn load_program_kast(&self) -> Result<KastLoadOutcome, CheckError> {
        let source = fs::read_to_string(&self.program_path)?;
        parse_program_pattern_fast(&source)
    }

    /// Reads and bridges this case's definition file through the structural KORE-to-KAST fast path.
    ///
    /// # Errors
    /// Returns an error if the definition file cannot be read or bridging fails unexpectedly.
    pub fn load_definition_kast(&self) -> Result<KastLoadOutcome, CheckError> {
        let source = fs::read_to_string(&self.definition_path)?;
        parse_definition_fast(&source)
    }
}

/// Discovers executable corpus cases under `root` matching `rule`, sorted deterministically by [`CaseId`].
///
/// Supports both per-case directory layouts (`<case_dir>/definition.kore` + `program.kore`/`start.kore`
/// and optional expectation file) and flat `.kore` program files paired with [`DiscoveryRule::shared_definition`].
///
/// Requires zero per-case sidecar TOML files.
///
/// # Errors
/// Returns [`CheckError::Io`] if directory traversal or reading an expectation file fails.
pub fn discover_corpus_cases(
    root: &Path,
    rule: &DiscoveryRule,
) -> Result<Vec<DiscoveredCase>, CheckError> {
    let matched_paths = match_rule_paths(root, &rule.pattern)?;
    let shared_def = rule.shared_definition.as_ref().map(|rel| {
        if rel.is_absolute() {
            rel.clone()
        } else {
            root.join(rel)
        }
    });

    let base_prefix = static_prefix_dir(root, &rule.pattern);
    let mut by_id: BTreeMap<CaseId, DiscoveredCase> = BTreeMap::new();

    for path in matched_paths {
        if path.is_dir() {
            if let Some(case) = inspect_case_dir(&path, &base_prefix, rule)? {
                by_id.entry(case.id.clone()).or_insert(case);
            } else if !pattern_has_wildcards(&rule.pattern) {
                for child in sorted_dir_entries(&path)? {
                    if child.is_dir() {
                        if let Some(case) = inspect_case_dir(&child, &path, rule)? {
                            by_id.entry(case.id.clone()).or_insert(case);
                        }
                    } else if let Some(def_path) = &shared_def
                        && is_kore_file(&child)
                        && let Some(case) =
                            inspect_standalone_program(&child, &path, def_path, rule)?
                    {
                        by_id.entry(case.id.clone()).or_insert(case);
                    }
                }
            }
        } else if path.is_file() {
            if path.file_name().and_then(std::ffi::OsStr::to_str)
                == Some(rule.definition_file.as_str())
                && let Some(parent) = path.parent()
                && let Some(case) = inspect_case_dir(parent, &base_prefix, rule)?
            {
                by_id.entry(case.id.clone()).or_insert(case);
            } else if let Some(def_path) = &shared_def
                && is_kore_file(&path)
                && let Some(case) =
                    inspect_standalone_program(&path, &base_prefix, def_path, rule)?
            {
                by_id.entry(case.id.clone()).or_insert(case);
            }
        }
    }

    Ok(by_id.into_values().collect())
}

/// Optional `[spec]` metadata section in a declarative [`CorpusManifest`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecSection {
    /// Entry K or KORE specification source path.
    pub entry: PathBuf,
    /// Main semantics module name.
    pub main_module: String,
    /// Optional syntax module name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub syntax_module: Option<String>,
}

/// Optional `[corpus]` root directory section in a declarative [`CorpusManifest`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorpusSection {
    /// Relative or absolute corpus root directory.
    pub root: PathBuf,
}

/// Declarative `[citations]` configuration governing waiver and catalogue citation extraction.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CitationConfig {
    /// Citation identifier family (for example `"kk"`).
    pub form: String,
    /// Whether waivers must carry a citation matching `form`.
    #[serde(default)]
    pub required: bool,
    /// Optional token pattern used to match citations in outputs or waivers.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pattern: Option<String>,
}

/// Projection kind discriminant used in declarative TOML `[[projection]]` entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ManifestProjectionKind {
    /// Compare canonical KORE output digests directly.
    CanonicalOutput,
    /// Classify output into a named finite bucket.
    Classify,
    /// Extract a named cell or subterm projection.
    Cell,
    /// Extract ordered citation tokens matching a pattern.
    RegexCitation,
}

/// Declarative `[[projection]]` entry in a [`CorpusManifest`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestProjection {
    /// Unique projection name referenced by `[[check]]` and `[[property]]` entries.
    pub name: String,
    /// Projection strategy kind.
    pub kind: ManifestProjectionKind,
    /// Target cell name, classifier name, or citation pattern (omitted for `canonical_output`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
}

impl ManifestProjection {
    /// Converts this declarative entry into a typed [`ProjectionKind`].
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] when a required `target` field is missing.
    pub fn to_projection_kind(&self) -> Result<ProjectionKind, CheckError> {
        match self.kind {
            ManifestProjectionKind::CanonicalOutput => Ok(ProjectionKind::CanonicalOutput),
            ManifestProjectionKind::Classify => Ok(ProjectionKind::Classify {
                name: self.target.clone().unwrap_or_else(|| self.name.clone()),
            }),
            ManifestProjectionKind::Cell => Ok(ProjectionKind::Cell {
                name: self.target.clone().unwrap_or_else(|| self.name.clone()),
            }),
            ManifestProjectionKind::RegexCitation => {
                let Some(pattern) = self.target.clone() else {
                    return Err(CheckError::Serialization(format!(
                        "projection `{}` with kind `regex_citation` requires a `target` pattern",
                        self.name
                    )));
                };
                Ok(ProjectionKind::RegexCitation { pattern })
            }
        }
    }
}

/// Declarative `[[check]]` entry in a [`CorpusManifest`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestCheck {
    /// Unique check identifier.
    pub name: String,
    /// Name of a declared `[[projection]]`, or `"canonical_output"`.
    pub projection: String,
    /// Participating evaluator identifiers (`baseline:<spec>`, `mutant:<spec>:<mut>`, `adapter:<name>`).
    pub evaluators: Vec<String>,
}

/// Declarative `[[property]]` entry in a [`CorpusManifest`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestProperty {
    /// Unique property identifier.
    pub name: String,
    /// Name of a declared `[[projection]]`, or `"canonical_output"`.
    pub projection: String,
    /// Metamorphic relation required across `cases`.
    pub relation: MetamorphicRelation,
    /// Participating evaluator identifiers.
    pub evaluators: Vec<String>,
    /// Related case identifiers participating in the metamorphic group.
    pub cases: Vec<String>,
}

/// Judging mode discriminant used in declarative TOML policy entries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ManifestJudgeMode {
    /// Participating evaluators must agree with the reference evaluator.
    #[default]
    BaselineAgreement,
    /// Every evaluator must match an explicit expected digest, bucket, or text value.
    Expectation,
    /// Every evaluator must complete without returning an incomplete outcome.
    NonIncomplete,
}

/// Declarative per-case or default judging policy entry in a [`CorpusManifest`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestJudgePolicy {
    /// Judging rule applied to projected outputs.
    #[serde(default)]
    pub mode: ManifestJudgeMode,
    /// Optional explicit reference evaluator for `baseline_agreement`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reference: Option<String>,
    /// Optional expected 64-char hex digest for `expectation`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_digest: Option<String>,
    /// Optional expected classifier bucket for `expectation`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_bucket: Option<String>,
    /// Optional expected textual value for `expectation`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_text: Option<String>,
    /// Optional waiver rationale converting a mismatching failure into `Verdict::Waived`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub waiver: Option<String>,
}

impl ManifestJudgePolicy {
    /// Converts this declarative entry into a typed [`JudgePolicy`].
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if an evaluator identifier or expected digest is malformed.
    pub fn to_judge_policy(&self) -> Result<JudgePolicy, CheckError> {
        let mode = match self.mode {
            ManifestJudgeMode::BaselineAgreement => {
                let reference = self
                    .reference
                    .as_deref()
                    .map(parse_evaluator_id)
                    .transpose()?;
                JudgeMode::BaselineAgreement { reference }
            }
            ManifestJudgeMode::Expectation => {
                let expected = if let Some(hex) = &self.expected_digest {
                    ProjectedValue::Digest(parse_digest_hex(hex)?)
                } else if let Some(bucket) = &self.expected_bucket {
                    ProjectedValue::Bucket(bucket.clone())
                } else if let Some(text) = &self.expected_text {
                    ProjectedValue::Text(text.clone())
                } else {
                    return Err(CheckError::Serialization(
                        "expectation judge policy requires one of `expected_digest`, `expected_bucket`, or `expected_text`".to_owned(),
                    ));
                };
                JudgeMode::Expectation { expected }
            }
            ManifestJudgeMode::NonIncomplete => JudgeMode::NonIncomplete,
        };
        Ok(JudgePolicy {
            mode,
            waiver: self.waiver.clone(),
        })
    }
}

/// Declarative `FLOW.toml`-style corpus manifest combining specifications, projections, checks,
/// metamorphic properties, citations, per-case judging policies, and convention-based discovery rules.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorpusManifest {
    /// Optional `[spec]` metadata block.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spec: Option<SpecSection>,
    /// Optional `[corpus]` root directory override.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub corpus: Option<CorpusSection>,
    /// Optional `[citations]` configuration.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub citations: Option<CitationConfig>,
    /// Optional default judging policy applied when a case has no explicit override.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub default_policy: Option<ManifestJudgePolicy>,
    /// Named `[[projection]]` definitions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub projection: Vec<ManifestProjection>,
    /// Named `[[check]]` definitions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub check: Vec<ManifestCheck>,
    /// Named `[[property]]` definitions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub property: Vec<ManifestProperty>,
    /// Convention-based `[[discover]]` rules replacing per-case sidecar TOML files.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub discover: Vec<DiscoveryRule>,
    /// Per-case judging policy overrides keyed by case identifier.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub policies: BTreeMap<String, ManifestJudgePolicy>,
}

impl CorpusManifest {
    /// Parses a [`CorpusManifest`] from TOML text.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if TOML decoding fails.
    pub fn from_toml_str(input: &str) -> Result<Self, CheckError> {
        toml::from_str(input)
            .map_err(|err| CheckError::Serialization(format!("corpus manifest TOML decode: {err}")))
    }

    /// Loads a [`CorpusManifest`] from a TOML file on disk.
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] or [`CheckError::Serialization`] if reading or parsing fails.
    pub fn load(path: &Path) -> Result<Self, CheckError> {
        let content = fs::read_to_string(path)?;
        Self::from_toml_str(&content)
    }

    /// Serializes this manifest to canonical pretty-printed TOML.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if TOML encoding fails.
    pub fn to_canonical_toml(&self) -> Result<String, CheckError> {
        toml::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("corpus manifest TOML encode: {err}")))
    }

    /// Resolves all declared `[[projection]]` entries into a deterministic map by projection name.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if any projection entry is invalid.
    pub fn resolve_projections(&self) -> Result<BTreeMap<String, ProjectionKind>, CheckError> {
        let mut map = BTreeMap::new();
        for entry in &self.projection {
            map.insert(entry.name.clone(), entry.to_projection_kind()?);
        }
        Ok(map)
    }

    /// Resolves all declared `[[check]]` entries into typed [`CheckDefinition`] values.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if a projection name or evaluator ID is invalid.
    pub fn check_definitions(&self) -> Result<Vec<CheckDefinition>, CheckError> {
        let projections = self.resolve_projections()?;
        let mut checks = Vec::with_capacity(self.check.len());
        for entry in &self.check {
            let projection = resolve_named_projection(&projections, &entry.projection)?;
            let evaluators = entry
                .evaluators
                .iter()
                .map(|raw| parse_evaluator_id(raw))
                .collect::<Result<Vec<_>, _>>()?;
            checks.push(CheckDefinition {
                name: entry.name.clone(),
                projection,
                evaluators,
            });
        }
        Ok(checks)
    }

    /// Resolves all declared `[[property]]` entries into typed [`PropertyCheck`] values.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if a projection name or evaluator ID is invalid.
    pub fn property_checks(&self) -> Result<Vec<PropertyCheck>, CheckError> {
        let projections = self.resolve_projections()?;
        let mut properties = Vec::with_capacity(self.property.len());
        for entry in &self.property {
            let projection = resolve_named_projection(&projections, &entry.projection)?;
            let evaluators = entry
                .evaluators
                .iter()
                .map(|raw| parse_evaluator_id(raw))
                .collect::<Result<Vec<_>, _>>()?;
            let cases = entry.cases.iter().cloned().map(CaseId).collect();
            properties.push(PropertyCheck {
                name: entry.name.clone(),
                projection,
                relation: entry.relation,
                evaluators,
                cases,
            });
        }
        Ok(properties)
    }

    /// Resolves the effective [`JudgePolicy`] for `case`, using per-case overrides before
    /// `default_policy` and finally [`JudgePolicy::baseline_agreement`].
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if the configured policy entry is malformed.
    pub fn judge_policy_for(&self, case: &CaseId) -> Result<JudgePolicy, CheckError> {
        if let Some(entry) = self.policies.get(&case.0) {
            return entry.to_judge_policy();
        }
        if let Some(default_entry) = &self.default_policy {
            return default_entry.to_judge_policy();
        }
        Ok(JudgePolicy::baseline_agreement())
    }

    /// Discovers all cases configured by `[[discover]]` relative to `manifest_dir`, attaches
    /// per-case [`JudgePolicy`] entries, and returns them sorted deterministically by [`CaseId`].
    ///
    /// # Errors
    /// Returns an error if directory traversal, reading expectations, or resolving policies fails.
    pub fn discover_cases(&self, manifest_dir: &Path) -> Result<Vec<DiscoveredCase>, CheckError> {
        let corpus_root = match &self.corpus {
            Some(section) if section.root.is_absolute() => section.root.clone(),
            Some(section) => manifest_dir.join(&section.root),
            None => manifest_dir.to_path_buf(),
        };

        let mut merged: BTreeMap<CaseId, DiscoveredCase> = BTreeMap::new();
        for rule in &self.discover {
            for mut case in discover_corpus_cases(&corpus_root, rule)? {
                case.judge_policy = Some(self.judge_policy_for(&case.id)?);
                merged.entry(case.id.clone()).or_insert(case);
            }
        }
        Ok(merged.into_values().collect())
    }
}

/// Parses a canonical evaluator identifier string (`baseline:<spec>`, `mutant:<spec>:<mutation>`,
/// or `adapter:<name>`) into a typed [`EvaluatorId`].
///
/// # Errors
/// Returns [`CheckError::Serialization`] if `raw` does not follow a recognized evaluator prefix.
pub fn parse_evaluator_id(raw: &str) -> Result<EvaluatorId, CheckError> {
    if let Some(spec) = raw.strip_prefix("baseline:")
        && !spec.is_empty()
    {
        return Ok(EvaluatorId::Baseline(SpecId(spec.to_owned())));
    }
    if let Some(rest) = raw.strip_prefix("mutant:")
        && let Some((spec, mutation)) = rest.split_once(':')
        && !spec.is_empty()
        && !mutation.is_empty()
    {
        return Ok(EvaluatorId::Mutant {
            spec: SpecId(spec.to_owned()),
            mutation: mutation.to_owned(),
        });
    }
    if let Some(name) = raw.strip_prefix("adapter:")
        && !name.is_empty()
    {
        return Ok(EvaluatorId::Adapter(name.to_owned()));
    }
    Err(CheckError::Serialization(format!(
        "invalid evaluator identifier `{raw}` (expected `baseline:<spec>`, `mutant:<spec>:<mutation>`, or `adapter:<name>`)"
    )))
}

fn resolve_named_projection(
    projections: &BTreeMap<String, ProjectionKind>,
    name: &str,
) -> Result<ProjectionKind, CheckError> {
    if let Some(kind) = projections.get(name) {
        return Ok(kind.clone());
    }
    if name == "canonical_output" {
        return Ok(ProjectionKind::CanonicalOutput);
    }
    Err(CheckError::Serialization(format!(
        "unknown projection `{name}` referenced in corpus manifest"
    )))
}

fn default_definition_file() -> String {
    DEFAULT_DEFINITION_FILE.to_owned()
}

fn default_program_files() -> Vec<String> {
    DEFAULT_PROGRAM_FILES
        .into_iter()
        .map(str::to_owned)
        .collect()
}

fn default_expectation_files() -> Vec<String> {
    DEFAULT_EXPECTATION_FILES
        .into_iter()
        .map(str::to_owned)
        .collect()
}

fn inspect_case_dir(
    dir: &Path,
    base_prefix: &Path,
    rule: &DiscoveryRule,
) -> Result<Option<DiscoveredCase>, CheckError> {
    let definition_path = dir.join(&rule.definition_file);
    if !definition_path.is_file() {
        return Ok(None);
    }
    let Some(program_path) = rule
        .program_files
        .iter()
        .map(|name| dir.join(name))
        .find(|candidate| candidate.is_file())
    else {
        return Ok(None);
    };
    let expectation_path = rule
        .expectation_files
        .iter()
        .map(|name| dir.join(name))
        .find(|candidate| candidate.is_file());
    let expectation = match &expectation_path {
        Some(path) => Some(fs::read_to_string(path)?.trim().to_owned()),
        None => None,
    };
    let id = build_case_id(dir, base_prefix, rule.id_prefix.as_deref(), false);
    Ok(Some(DiscoveredCase {
        id,
        definition_path,
        program_path,
        expectation_path,
        expectation,
        judge_policy: None,
    }))
}

fn inspect_standalone_program(
    program_path: &Path,
    base_prefix: &Path,
    definition_path: &Path,
    rule: &DiscoveryRule,
) -> Result<Option<DiscoveredCase>, CheckError> {
    if !definition_path.is_file() || !program_path.is_file() {
        return Ok(None);
    }
    let expect_candidate = program_path.with_extension("expect");
    let expectation_path = expect_candidate.is_file().then_some(expect_candidate);
    let expectation = match &expectation_path {
        Some(path) => Some(fs::read_to_string(path)?.trim().to_owned()),
        None => None,
    };
    let id = build_case_id(program_path, base_prefix, rule.id_prefix.as_deref(), true);
    Ok(Some(DiscoveredCase {
        id,
        definition_path: definition_path.to_path_buf(),
        program_path: program_path.to_path_buf(),
        expectation_path,
        expectation,
        judge_policy: None,
    }))
}

fn build_case_id(path: &Path, base_prefix: &Path, id_prefix: Option<&str>, strip_ext: bool) -> CaseId {
    let relative = path.strip_prefix(base_prefix).unwrap_or(path);
    let mut parts: Vec<String> = relative
        .components()
        .filter_map(|comp| comp.as_os_str().to_str().map(str::to_owned))
        .collect();
    if strip_ext
        && let Some(last) = parts.last_mut()
        && let Some(stem) = Path::new(last).file_stem().and_then(std::ffi::OsStr::to_str)
    {
        *last = stem.to_owned();
    }
    let raw_id = if parts.is_empty() {
        path.file_name()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or("case")
            .to_owned()
    } else {
        parts.join("/")
    };
    let full_id = match id_prefix {
        Some(prefix) => format!("{prefix}{raw_id}"),
        None => raw_id,
    };
    CaseId(full_id)
}

fn is_kore_file(path: &Path) -> bool {
    path.is_file() && path.extension().and_then(std::ffi::OsStr::to_str) == Some("kore")
}

fn pattern_has_wildcards(pattern: &str) -> bool {
    pattern.contains('*') || pattern.contains('?')
}

fn static_prefix_dir(root: &Path, pattern: &str) -> PathBuf {
    let mut prefix = root.to_path_buf();
    for segment in pattern.split('/') {
        if segment.is_empty() || segment == "." {
            continue;
        }
        if segment == "**" || pattern_has_wildcards(segment) {
            break;
        }
        prefix.push(segment);
    }
    prefix
}

fn match_rule_paths(root: &Path, pattern: &str) -> Result<Vec<PathBuf>, CheckError> {
    let segments: Vec<&str> = pattern
        .split('/')
        .filter(|seg| !seg.is_empty() && *seg != ".")
        .collect();
    let mut results = BTreeSet::new();
    match_segments(root, &segments, &mut results)?;
    Ok(results.into_iter().collect())
}

fn match_segments(
    current: &Path,
    segments: &[&str],
    results: &mut BTreeSet<PathBuf>,
) -> Result<(), CheckError> {
    let Some((&head, tail)) = segments.split_first() else {
        if current.exists() {
            results.insert(current.to_path_buf());
        }
        return Ok(());
    };

    if head == "**" {
        match_segments(current, tail, results)?;
        if current.is_dir() {
            for child in sorted_dir_entries(current)? {
                if child.is_dir() {
                    match_segments(&child, segments, results)?;
                }
            }
        }
        return Ok(());
    }

    if !pattern_has_wildcards(head) {
        let next = current.join(head);
        if next.exists() {
            match_segments(&next, tail, results)?;
        }
        return Ok(());
    }

    if !current.is_dir() {
        return Ok(());
    }
    for child in sorted_dir_entries(current)? {
        if let Some(name) = child.file_name().and_then(std::ffi::OsStr::to_str)
            && wildcard_match(head, name)
        {
            match_segments(&child, tail, results)?;
        }
    }
    Ok(())
}

fn sorted_dir_entries(dir: &Path) -> Result<Vec<PathBuf>, CheckError> {
    let mut entries = Vec::new();
    for entry in fs::read_dir(dir)? {
        entries.push(entry?.path());
    }
    entries.sort();
    Ok(entries)
}

fn wildcard_match(pattern: &str, text: &str) -> bool {
    let pat_chars: Vec<char> = pattern.chars().collect();
    let input_chars: Vec<char> = text.chars().collect();
    let (mut pi, mut ti) = (0_usize, 0_usize);
    let mut star_idx: Option<usize> = None;
    let mut match_idx = 0_usize;

    while ti < input_chars.len() {
        if pi < pat_chars.len() && (pat_chars[pi] == '?' || pat_chars[pi] == input_chars[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < pat_chars.len() && pat_chars[pi] == '*' {
            star_idx = Some(pi);
            match_idx = ti;
            pi += 1;
        } else if let Some(star) = star_idx {
            pi = star + 1;
            match_idx += 1;
            ti = match_idx;
        } else {
            return false;
        }
    }

    while pi < pat_chars.len() && pat_chars[pi] == '*' {
        pi += 1;
    }
    pi == pat_chars.len()
}

#[cfg(test)]
mod tests {
    use std::fs;

    use kayo_kore::{KastTerm, kast_bridge};
    use tempfile::tempdir;

    use super::{
        CorpusManifest, DiscoveryRule, KastLoadOutcome, discover_corpus_cases,
        parse_definition_fast, parse_program_pattern_fast,
    };
    use crate::model::{
        CaseId, EvaluatorId, JudgeMode, MetamorphicRelation, ProjectionKind, SpecId,
    };

    const MINIMAL_DEF: &str = r"[]
module CASE
  sort SortInt{} []
endmodule []
";

    #[test]
    fn discovers_directory_cases_without_sidecar_tomls_in_deterministic_order() {
        let dir = tempdir().expect("create tempdir");
        let controls = dir.path().join("controls");

        for (name, program, expect) in [
            ("case-10-zeta", r#"\dv{SortInt{}}("10")"#, Some("done(10)")),
            ("case-02-beta", r#"\dv{SortInt{}}("2")"#, None),
            ("case-01-alpha", r#"\dv{SortInt{}}("1")"#, Some("done(1)")),
        ] {
            let case_dir = controls.join(name);
            fs::create_dir_all(&case_dir).expect("create case dir");
            fs::write(case_dir.join("definition.kore"), MINIMAL_DEF).expect("write def");
            fs::write(case_dir.join("start.kore"), program).expect("write start");
            if let Some(exp) = expect {
                fs::write(case_dir.join("expect.txt"), format!("{exp}\n")).expect("write expect");
            }
        }

        // Non-case directory without a definition must be ignored cleanly.
        fs::create_dir_all(controls.join("notes")).expect("create non-case dir");
        fs::write(controls.join("notes").join("README.md"), "ignored").expect("write readme");

        let rule = DiscoveryRule::new("controls/*");
        let cases = discover_corpus_cases(dir.path(), &rule).expect("discover cases");

        let ids: Vec<&str> = cases.iter().map(|c| c.id.0.as_str()).collect();
        assert_eq!(ids, vec!["case-01-alpha", "case-02-beta", "case-10-zeta"]);
        assert_eq!(cases[0].expectation.as_deref(), Some("done(1)"));
        assert_eq!(cases[1].expectation, None);
        assert_eq!(cases[2].expectation.as_deref(), Some("done(10)"));

        let kast = cases[0]
            .load_program_kast()
            .expect("load program through KAST bridge");
        assert!(matches!(
            kast,
            KastLoadOutcome::FastPath(KastTerm::Apply { ref label, .. })
                if label == kast_bridge::LABEL_DV
        ));
    }

    #[test]
    fn manifest_parses_projections_checks_properties_citations_policies_and_discovers_cases() {
        let dir = tempdir().expect("create tempdir");
        let case_dir = dir.path().join("suite").join("case-a");
        fs::create_dir_all(&case_dir).expect("create case dir");
        fs::write(case_dir.join("definition.kore"), MINIMAL_DEF).expect("write def");
        fs::write(case_dir.join("program.kore"), r#"\dv{SortInt{}}("42")"#).expect("write pgm");

        let manifest_toml = r#"
[spec]
entry = "kore.k"
main_module = "DEMO-SPEC"
syntax_module = "DEMO-SPEC-SYNTAX"

[citations]
form = "kk"
required = true

[[projection]]
name = "answer"
kind = "cell"
target = "answer"

[[check]]
name = "baseline-vs-llvm"
projection = "answer"
evaluators = ["baseline:kore", "adapter:llvm-direct"]

[[property]]
name = "reorder-invariance"
projection = "answer"
relation = "equivalent_outputs"
evaluators = ["baseline:kore"]
cases = ["case-a", "case-b"]

[[discover]]
pattern = "suite/*"

[policies.case-a]
mode = "non_incomplete"
waiver = "tracked waiver"
"#;

        let manifest = CorpusManifest::from_toml_str(manifest_toml).expect("parse manifest");
        let roundtrip_toml = manifest.to_canonical_toml().expect("encode manifest");
        let reparsed = CorpusManifest::from_toml_str(&roundtrip_toml).expect("reparse manifest");
        assert_eq!(manifest, reparsed);

        let checks = manifest.check_definitions().expect("resolve checks");
        assert_eq!(checks.len(), 1);
        assert_eq!(checks[0].name, "baseline-vs-llvm");
        assert_eq!(
            checks[0].projection,
            ProjectionKind::Cell {
                name: "answer".to_owned(),
            }
        );
        assert_eq!(
            checks[0].evaluators,
            vec![
                EvaluatorId::Baseline(SpecId("kore".to_owned())),
                EvaluatorId::Adapter("llvm-direct".to_owned()),
            ]
        );

        let properties = manifest.property_checks().expect("resolve properties");
        assert_eq!(properties.len(), 1);
        assert_eq!(properties[0].relation, MetamorphicRelation::EquivalentOutputs);

        let discovered = manifest
            .discover_cases(dir.path())
            .expect("discover manifest cases");
        assert_eq!(discovered.len(), 1);
        assert_eq!(discovered[0].id, CaseId("case-a".to_owned()));
        let policy = discovered[0]
            .judge_policy
            .as_ref()
            .expect("policy attached");
        assert_eq!(policy.mode, JudgeMode::NonIncomplete);
        assert_eq!(policy.waiver.as_deref(), Some("tracked waiver"));
    }

    #[test]
    fn fast_path_bridges_valid_kore_and_flags_malformed_inputs_for_fallback_parser() {
        let valid_pat = parse_program_pattern_fast(r#"\dv{SortInt{}}("7")"#)
            .expect("valid pattern bridges");
        assert!(!valid_pat.requires_fallback_parser());
        assert!(valid_pat.as_fast_path().is_some());

        let malformed_pat = parse_program_pattern_fast(r"\dv{SortInt{}(unterminated")
            .expect("malformed pattern returns fallback outcome");
        assert!(malformed_pat.requires_fallback_parser());

        let raw_non_ascii = format!(r#"\dv{{SortString{{}}}}("caf{}")"#, '\u{00e9}');
        let fallback_non_ascii = parse_program_pattern_fast(&raw_non_ascii)
            .expect("non-ascii raw string returns fallback outcome");
        assert!(fallback_non_ascii.requires_fallback_parser());

        let valid_def = parse_definition_fast(MINIMAL_DEF).expect("valid definition bridges");
        assert!(!valid_def.requires_fallback_parser());

        let malformed_def = parse_definition_fast("[] module BROKEN syntax-error endmodule []")
            .expect("malformed definition returns fallback outcome");
        assert!(malformed_def.requires_fallback_parser());
    }
}
