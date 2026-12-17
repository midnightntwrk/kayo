//! Structural, pattern-shape, and counted-symbol openness coherence checker for expected-end documents.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::fs;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};

use kayo_check::CheckError;
use kayo_kore::{
    Attributes, Definition, Identifier, Module, Pattern, Sentence, Sort, Variable, VariableKind,
    digest_pattern_alpha_invariant, free_variables, kast_first_difference, parse_pattern,
    pattern_to_kast, visit_pattern,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

use crate::boundary::{StatedFact, stated_fact_axioms};
use crate::end_shape::{end_shape_violation_finals, end_shape_violation_kore};

const END_VARIANT_KEYS: [&str; 7] = [
    "finals",
    "open",
    "nomodel",
    "refused",
    "unsupported",
    "unwritable",
    "undetermined",
];

const EVIDENCE_SCOPE_VALUES: [&str; 3] = ["strict", "default", "reading"];
const EVIDENCE_KIND_VALUES: [&str; 4] = ["argued", "certified", "proved", "unknown"];
const EVIDENCE_ALLOWED_KEYS: [&str; 6] = [
    "nomodel",
    "under",
    "evidence",
    "certificate",
    "point",
    "reading",
];

const EXCLUDED_COUNTED_ATTRS: [&str; 8] = [
    "function",
    "sortInjection",
    "anywhere",
    "macro",
    "macro-rec",
    "alias",
    "alias'Kywd'",
    "alias-rec",
];

const COLLECTION_HOOK_PREFIXES: [&str; 4] = ["SET.", "MAP.", "LIST.", "RANGEMAP."];
const COMPARING_HOOK_PREFIXES: [&str; 4] = ["SET.", "MAP.", "RANGEMAP.", "KEQUAL."];
const COMPARING_HOOK_EXACT: [&str; 1] = ["LIST.in"];
const DEFAULT_MAX_NO_MODEL_EVIDENCE_IDS: usize = 8;
const UNNAMED_READINGS: [&str; 4] = ["rest", "unnamed", "unnamed-or-none", "uncovered-rest"];
const NAMING_VALUES: [&str; 3] = ["some", "none", "some-or-none"];
const DEFAULT_CITATION_PREFIX: &str = "kk:";
const DEFAULT_COHERENCE_POLICY_FILE: &str = "coherence-policy.toml";

fn default_citation_prefix() -> String {
    DEFAULT_CITATION_PREFIX.to_owned()
}

/// Configurable corpus-specific policy governing expected-end coherence checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct CoherencePolicy {
    /// Ruling ID required on every `refused` end when `module_absent = true`.
    pub module_absent_id: Option<String>,
    /// Exact entry string required in `undetermined = { entry = "..." }` (if `None`, any valid entry/part ID is accepted).
    pub undetermined_id: Option<String>,
    /// Ticket name required in `unsupported = "..."` if and only if a block's readings are inadmissible.
    pub inadmissible_ticket: Option<String>,
    /// Ruling ID for unfixed constructor value counts.
    pub ctor_functional_id: Option<String>,
    /// Ruling ID for the `functional` attribute on counted symbols.
    pub functional_attr_id: Option<String>,
    /// Ruling ID for the `injective` attribute on counted symbols.
    pub injective_attr_id: Option<String>,
    /// Ruling ID for an applied rewrite rule blocking on an undefined right-hand side.
    pub applied_rule_blocks_id: Option<String>,
    /// Control IDs exempt from counted-symbol openness failures, mapped to exemption reasons.
    pub exempt_controls: BTreeMap<String, String>,
    /// Decided naming-only parameters mapped to their unnamed reading name, for which an agreeing
    /// `[default_end]` beside exact strict `finals` is permitted.
    pub unnamed_naming_parameters: BTreeMap<String, String>,
    /// Entry IDs excluded from automatic naming-only parameter derivation.
    #[serde(default)]
    pub naming_only_excluded_entries: BTreeSet<String>,
    /// Optional explicit path to `open-points.toml` (absolute or relative to the corpus root).
    #[serde(default)]
    pub open_points_path: Option<PathBuf>,
    /// Citation prefix mapping `texts/<dir>/entry.toml` directories to parameter entry IDs.
    #[serde(default = "default_citation_prefix")]
    pub citation_prefix: String,
    /// Whether naming-only held-start controls require open IDs instead of exact-strict plus `[default_end]`.
    pub naming_parts: bool,
    /// Whether a written one-value stated-fact axiom fixes a symbol's value count.
    pub written_fixes: bool,
    /// Maximum number of IDs permitted in a no-model evidence record paired with a `nomodel` end.
    pub max_no_model_evidence_ids: usize,
}

impl Default for CoherencePolicy {
    fn default() -> Self {
        Self {
            module_absent_id: None,
            undetermined_id: None,
            inadmissible_ticket: None,
            ctor_functional_id: None,
            functional_attr_id: None,
            injective_attr_id: None,
            applied_rule_blocks_id: None,
            exempt_controls: BTreeMap::new(),
            unnamed_naming_parameters: BTreeMap::new(),
            naming_only_excluded_entries: BTreeSet::new(),
            open_points_path: None,
            citation_prefix: default_citation_prefix(),
            naming_parts: false,
            written_fixes: true,
            max_no_model_evidence_ids: DEFAULT_MAX_NO_MODEL_EVIDENCE_IDS,
        }
    }
}

impl CoherencePolicy {
    /// Loads `<corpus_root>/coherence-policy.toml` when present, or returns [`Self::default()`] if absent.
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] on filesystem read failures or [`CheckError::Serialization`]
    /// if the policy TOML file cannot be parsed.
    pub fn load_for_corpus(corpus_root: &Path) -> Result<Self, CheckError> {
        let path = corpus_root.join(DEFAULT_COHERENCE_POLICY_FILE);
        if !path.is_file() {
            return Ok(Self::default());
        }
        let text = fs::read_to_string(&path)?;
        toml::from_str::<Self>(&text).map_err(|err| {
            CheckError::Serialization(format!(
                "failed to parse coherence policy TOML `{}`: {err}",
                path.display()
            ))
        })
    }
}

/// Pure domain classification of an expected-end coherence rule violation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CoherenceRule {
    /// TOML document failed to parse or is not a table.
    InvalidTomlDocument,
    /// Top-level keys of an `end.toml` do not match the allowed schema or have invalid types.
    InvalidTopLevelKeys,
    /// Control `argument` field is missing or blank.
    BlankArgument,
    /// End table is malformed, has other than one variant key, or has an invalid variant payload.
    MalformedEndVariant,
    /// Reading-qualified ID in `nomodel` is not among the readings taken by that block.
    UntakenNoModelReading,
    /// `[[end]]` is missing, empty, or not an array of tables.
    InvalidEndBlocks,
    /// Control does not have a strict block (a block with absent or empty `readings`).
    MissingStrictBlock,
    /// Control has more than one strict block (blocks with absent or empty `readings`).
    MultipleStrictBlocks,
    /// Two `[[end]]` blocks declare the same set of readings, or one block lists a reading twice.
    DuplicateReadingBlock,
    /// `defaults` or `spurious` appeared on a non-strict block, or has invalid structure or duplicate mutants.
    InvalidStrictBlockMetadata,
    /// `module_absent` has a non-`true` value, is paired with `default_end`, or has non-refused or wrong-ID ends.
    InvalidModuleAbsent,
    /// Declared module does not exist in the parsed KORE definition.
    MissingModule,
    /// Declared module exists in the parsed KORE definition despite `module_absent = true`.
    UnexpectedModulePresence,
    /// Block reading admissibility disagrees with `unsupported == policy.inadmissible_ticket`.
    InadmissibleReadings,
    /// `[default_end]` is malformed, conflicts with strict `defaults`, or pairs with a disallowed strict end variant.
    InvalidDefaultEndPartner,
    /// `[default_end]` finals agree by meaning with strict `finals` without all defaults being unnamed naming-only decisions.
    DuplicateDefaultEndFinals,
    /// No-model evidence record is malformed, duplicates a scope, exceeds the ID limit, or disagrees with strict/default `nomodel` sets.
    NoModelEvidenceMismatch,
    /// KORE definition or start pattern failed to parse where parsing was required.
    KoreParseError,
    /// A final pattern fails to parse as KORE or violates conditioned-final shape or sort.
    FinalsShapeViolation,
    /// A final pattern introduces a free variable absent from the start pattern.
    FinalsUnboundVariable,
    /// A finals list contains duplicate or alpha-equivalent finals.
    FinalsNonCanonicalOrDuplicate,
    /// Strict `open` end omits one or more required counted-symbol ruling IDs.
    MissingCountedOpenId,
    /// Strict `open` end names one or more counted-symbol ruling IDs that were released.
    SurplusReleasedOpenId,
    /// `[[count_release]]` record is malformed, unmatched, ambiguous, duplicate, redundant, firing, or idle.
    InvalidCountRelease,
    /// Held-start control with repeated counted subterm beneath a comparing function states bare `finals` without `[default_end]`.
    HeldStartMissingDefaultEnd,
}

impl CoherenceRule {
    /// Returns a stable kebab-case identifier for this coherence rule.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InvalidTomlDocument => "invalid-toml-document",
            Self::InvalidTopLevelKeys => "invalid-top-level-keys",
            Self::BlankArgument => "blank-argument",
            Self::MalformedEndVariant => "malformed-end-variant",
            Self::UntakenNoModelReading => "untaken-nomodel-reading",
            Self::InvalidEndBlocks => "invalid-end-blocks",
            Self::MissingStrictBlock => "missing-strict-block",
            Self::MultipleStrictBlocks => "multiple-strict-blocks",
            Self::DuplicateReadingBlock => "duplicate-reading-block",
            Self::InvalidStrictBlockMetadata => "invalid-strict-block-metadata",
            Self::InvalidModuleAbsent => "invalid-module-absent",
            Self::MissingModule => "missing-module",
            Self::UnexpectedModulePresence => "unexpected-module-presence",
            Self::InadmissibleReadings => "inadmissible-readings",
            Self::InvalidDefaultEndPartner => "invalid-default-end-partner",
            Self::DuplicateDefaultEndFinals => "duplicate-default-end-finals",
            Self::NoModelEvidenceMismatch => "nomodel-evidence-mismatch",
            Self::KoreParseError => "kore-parse-error",
            Self::FinalsShapeViolation => "finals-shape-violation",
            Self::FinalsUnboundVariable => "finals-unbound-variable",
            Self::FinalsNonCanonicalOrDuplicate => "finals-non-canonical-or-duplicate",
            Self::MissingCountedOpenId => "missing-counted-open-id",
            Self::SurplusReleasedOpenId => "surplus-released-open-id",
            Self::InvalidCountRelease => "invalid-count-release",
            Self::HeldStartMissingDefaultEnd => "held-start-missing-default-end",
        }
    }
}

impl fmt::Display for CoherenceRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Single coherence violation reported by the checker.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoherenceViolation {
    /// Violated coherence rule.
    pub rule: CoherenceRule,
    /// Location path within the document (for example `"end[0].nomodel"` or `"default_end"`).
    pub location: String,
    /// Human-readable explanation of the violation.
    pub message: String,
}

impl CoherenceViolation {
    /// Constructs a new coherence violation.
    #[must_use]
    pub fn new(
        rule: CoherenceRule,
        location: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            rule,
            location: location.into(),
            message: message.into(),
        }
    }
}

impl fmt::Display for CoherenceViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}: {}", self.rule, self.location, self.message)
    }
}

/// Aggregated result of running expected-end coherence checks on a document.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoherenceReport {
    /// Ordered list of all detected violations.
    pub violations: Vec<CoherenceViolation>,
}

impl CoherenceReport {
    /// Returns `true` when no violations were detected.
    #[must_use]
    pub fn is_ok(&self) -> bool {
        self.violations.is_empty()
    }

    /// Appends one violation to the report.
    pub fn push(&mut self, violation: CoherenceViolation) {
        self.violations.push(violation);
    }

    /// Appends all violations from another report into this one.
    pub fn extend(&mut self, other: Self) {
        self.violations.extend(other.violations);
    }
}

/// Validated expected-end variant parsed from a TOML end table.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum EndSpec {
    /// Exact list of final KORE pattern strings.
    Finals(Vec<String>),
    /// Sorted unique list of open ruling IDs.
    Open(Vec<String>),
    /// Sorted unique list of ruling or taken-reading IDs asserting no model exists.
    NoModel(Vec<String>),
    /// Single ruling ID asserting the input is refused.
    Refused(String),
    /// Single ticket name.
    Unsupported(String),
    /// Value not writable in the text's signature at the given sort and entry.
    Unwritable {
        /// Sort name string.
        sort: String,
        /// Entry (or entry + part) identifier.
        entry: String,
    },
    /// Model-undetermined finals list citing the governing entry.
    Undetermined {
        /// Entry (or entry + part) identifier.
        entry: String,
    },
}

impl EndSpec {
    /// Returns the TOML key name corresponding to this variant.
    #[must_use]
    pub const fn kind_name(&self) -> &'static str {
        match self {
            Self::Finals(_) => "finals",
            Self::Open(_) => "open",
            Self::NoModel(_) => "nomodel",
            Self::Refused(_) => "refused",
            Self::Unsupported(_) => "unsupported",
            Self::Unwritable { .. } => "unwritable",
            Self::Undetermined { .. } => "undetermined",
        }
    }
}

/// Single hypothesis row from a readings table (`READINGS.toml`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HypothesisRow {
    /// Full hypothesis identifier.
    pub id: String,
    /// Open point identifier (two hypotheses sharing a point are inadmissible together).
    pub point: String,
    /// Entry identifier.
    pub entry: String,
    /// Reading name within the entry.
    pub reading: String,
}

/// Parsed table of admissible reading hypotheses keyed by hypothesis ID.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadingsTable {
    /// Hypothesis rows indexed by their full ID.
    pub hypotheses: BTreeMap<String, HypothesisRow>,
}

impl ReadingsTable {
    /// Parses a `READINGS.toml` document into a [`ReadingsTable`].
    ///
    /// # Errors
    /// Returns a descriptive error string if the TOML is invalid, has unexpected keys,
    /// contains empty fields, or declares duplicate hypothesis IDs.
    pub fn parse_toml(source: &str) -> Result<Self, String> {
        let value: toml::Value =
            toml::from_str(source).map_err(|err| format!("failed to parse readings TOML: {err}"))?;
        let Some(root) = value.as_table() else {
            return Err("readings document must be a TOML table".to_owned());
        };
        if root.len() != 1 || !root.contains_key("hypothesis") {
            let keys: Vec<&str> = root.keys().map(String::as_str).collect();
            return Err(format!(
                "readings document must contain only key `hypothesis`, found {keys:?}"
            ));
        }
        let Some(rows) = root.get("hypothesis").and_then(toml::Value::as_array) else {
            return Err("`hypothesis` must be a non-empty array of tables".to_owned());
        };
        if rows.is_empty() {
            return Err("`hypothesis` must be non-empty".to_owned());
        }
        let mut hypotheses = BTreeMap::new();
        for (idx, row_val) in rows.iter().enumerate() {
            let Some(row) = row_val.as_table() else {
                return Err(format!("hypothesis[{idx}] must be a table"));
            };
            let keys: Vec<&str> = row.keys().map(String::as_str).collect();
            if keys != ["entry", "id", "point", "reading"] {
                return Err(format!(
                    "hypothesis[{idx}] must have exact keys entry, id, point, reading; found {keys:?}"
                ));
            }
            let get_non_empty = |k: &str| -> Result<String, String> {
                match row.get(k).and_then(toml::Value::as_str) {
                    Some(s) if !s.is_empty() => Ok(s.to_owned()),
                    _ => Err(format!("hypothesis[{idx}].{k} must be a non-empty string")),
                }
            };
            let id = get_non_empty("id")?;
            let entry = get_non_empty("entry")?;
            let reading = get_non_empty("reading")?;
            let point = get_non_empty("point")?;
            if hypotheses.contains_key(&id) {
                return Err(format!("hypothesis[{idx}]: duplicate hypothesis id `{id}`"));
            }
            hypotheses.insert(
                id.clone(),
                HypothesisRow {
                    id,
                    point,
                    entry,
                    reading,
                },
            );
        }
        Ok(Self { hypotheses })
    }

    /// Checks whether a list of reading IDs is admissible under this table.
    ///
    /// Returns `Ok(())` when every ID is known and no two IDs share the same `point`, or `Err(reason)`.
    ///
    /// # Errors
    /// Returns a human-readable explanation if any reading ID is unknown or two IDs share a point.
    pub fn check_admissible(&self, readings: &[String]) -> Result<(), String> {
        let mut points: BTreeMap<&str, &str> = BTreeMap::new();
        for id in readings {
            let Some(row) = self.hypotheses.get(id) else {
                return Err(format!("unknown hypothesis `{id}`"));
            };
            if let Some(other) = points.insert(row.point.as_str(), id.as_str()) {
                return Err(format!(
                    "`{other}` and `{id}` belong to the same open point `{}`",
                    row.point
                ));
            }
        }
        Ok(())
    }
}

/// Classification of a control under counted-symbol / stated-fact openness analysis.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum OpennessKind {
    /// No counted-symbol obligation applies.
    None,
    /// At least one rewrite step can write a counted symbol into a final.
    Count,
    /// No rewrite axioms exist, and a repeated counted subterm sits below a comparing function.
    Held,
}

/// Structured result of counted-symbol / stated-fact openness analysis on a control.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OpennessVerdict {
    /// Control identifier.
    pub control_id: String,
    /// Openness category (`None`, `Count`, or `Held`).
    pub kind: OpennessKind,
    /// Strict block end variant name (`"open"`, `"finals"`, etc.).
    pub strict_form: String,
    /// Counted-symbol ruling IDs required on the strict end.
    pub required: Vec<String>,
    /// Open ruling IDs actually named on the strict end.
    pub named: Vec<String>,
    /// Required IDs missing from `named`.
    pub missing: Vec<String>,
    /// Counted symbol names triggering the obligation.
    pub terms: Vec<String>,
    /// Counted symbols found only via reachable-rewrite analysis.
    pub reached_only: Vec<String>,
    /// Counted-symbol IDs named on `strict` despite being released.
    pub surplus: Vec<String>,
    /// Comparing function symbols holding a repeated counted subterm (for `Held`).
    pub readers: Vec<String>,
    /// Whether an exact strict `finals` end stands beside a `[default_end]`.
    pub exact_beside: bool,
    /// Ruling IDs released via `[[count_release]]`.
    pub released: Vec<String>,
    /// Fault preventing `[[count_release]]` records from standing, if any.
    pub release_fault: Option<String>,
    /// Policy exemption reason, if the control is exempt.
    pub exempt: Option<String>,
    /// Reason the check was skipped (e.g., invalid start beside a `refused` strict end).
    pub skipped: Option<String>,
}

// =============================================================================
// Identifier syntax predicates (pure byte checks, zero regex dependency)
// =============================================================================

fn is_lower_slug_segment(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
}

fn is_lower_slug(s: &str) -> bool {
    !s.is_empty() && s.split('-').all(is_lower_slug_segment)
}

/// Checks entry-ID syntax: `<namespace>:<head>(-<segment>)+` (all lowercase ASCII alphanumeric).
#[must_use]
pub fn is_entry_id(s: &str) -> bool {
    let Some((namespace, rest)) = s.split_once(':') else {
        return false;
    };
    if namespace.is_empty()
        || !namespace.as_bytes()[0].is_ascii_lowercase()
        || !is_lower_slug_segment(namespace)
    {
        return false;
    }
    if rest.contains([':', '/', '#', ' ']) {
        return false;
    }
    let mut parts = rest.split('-');
    let Some(first) = parts.next() else {
        return false;
    };
    if first.is_empty()
        || !first.as_bytes()[0].is_ascii_lowercase()
        || !is_lower_slug_segment(first)
    {
        return false;
    }
    let mut tail_count = 0_usize;
    for part in parts {
        if !is_lower_slug_segment(part) {
            return false;
        }
        tail_count += 1;
    }
    tail_count >= 1
}

/// Checks entry-ID syntax with an optional part suffix ` (N)`.
#[must_use]
pub fn is_entry_or_part_id(s: &str) -> bool {
    if let Some((base, suffix)) = s.split_once(" (") {
        let Some(num) = suffix.strip_suffix(')') else {
            return false;
        };
        !num.is_empty() && num.bytes().all(|b| b.is_ascii_digit()) && is_entry_id(base)
    } else {
        is_entry_id(s)
    }
}

/// Checks point-ID syntax: `<entry_id>` optionally followed by `/<slug>`.
#[must_use]
pub fn is_point_id(s: &str) -> bool {
    if let Some((entry, point)) = s.split_once('/') {
        is_entry_id(entry) && is_lower_slug(point)
    } else {
        is_entry_id(s)
    }
}

/// Checks reading-ID syntax: `<point_id>#<reading_slug>`.
#[must_use]
pub fn is_reading_id(s: &str) -> bool {
    let Some((point, reading)) = s.split_once('#') else {
        return false;
    };
    is_point_id(point) && is_lower_slug(reading)
}

/// Checks ticket-name syntax: `unsupported:<segment>(-<segment>)*` (segments lowercase ASCII alphanumeric).
#[must_use]
pub fn is_ticket_name(s: &str) -> bool {
    s.strip_prefix("unsupported:").is_some_and(is_lower_slug)
}

// =============================================================================
// 1. End table structure validation
// =============================================================================

/// Validates a single TOML end table against the 7 allowed expected-end variants.
///
/// # Errors
/// Returns a [`CoherenceViolation`] if the table does not contain exactly one recognized variant
/// key, or if its payload violates the variant's structural or identifier rules.
pub fn validate_end_table(
    table: &toml::map::Map<String, toml::Value>,
    taken_readings: &[String],
    policy: &CoherencePolicy,
    location: &str,
) -> Result<EndSpec, CoherenceViolation> {
    if table.len() != 1 {
        let keys: Vec<&str> = table.keys().map(String::as_str).collect();
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            format!(
                "expected exactly one key from {END_VARIANT_KEYS:?}, found {keys:?}"
            ),
        ));
    }
    let Some((key, value)) = table.iter().next() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "end table is empty",
        ));
    };
    let field_loc = format!("{location}.{key}");
    match key.as_str() {
        "finals" => parse_finals_variant(value, &field_loc),
        "open" => parse_open_variant(value, &field_loc),
        "nomodel" => parse_nomodel_variant(value, taken_readings, &field_loc),
        "refused" => parse_refused_variant(value, &field_loc),
        "unsupported" => parse_unsupported_variant(value, &field_loc),
        "unwritable" => parse_unwritable_variant(value, &field_loc),
        "undetermined" => parse_undetermined_variant(value, policy, &field_loc),
        other => Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            format!("unknown end variant key `{other}`"),
        )),
    }
}

fn parse_finals_variant(
    value: &toml::Value,
    location: &str,
) -> Result<EndSpec, CoherenceViolation> {
    let Some(arr) = value.as_array() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "`finals` must be an array of pattern strings",
        ));
    };
    let mut out = Vec::with_capacity(arr.len());
    for (idx, item) in arr.iter().enumerate() {
        let Some(pat) = item.as_str() else {
            return Err(CoherenceViolation::new(
                CoherenceRule::MalformedEndVariant,
                format!("{location}[{idx}]"),
                "`finals` elements must be strings",
            ));
        };
        out.push(pat.to_owned());
    }
    Ok(EndSpec::Finals(out))
}

fn parse_open_variant(
    value: &toml::Value,
    location: &str,
) -> Result<EndSpec, CoherenceViolation> {
    let raw_ids: Vec<&str> = match value {
        toml::Value::String(s) => vec![s.as_str()],
        toml::Value::Array(arr) => {
            if arr.is_empty() {
                return Err(CoherenceViolation::new(
                    CoherenceRule::MalformedEndVariant,
                    location,
                    "`open` array must be non-empty",
                ));
            }
            let mut ids = Vec::with_capacity(arr.len());
            for (idx, item) in arr.iter().enumerate() {
                let Some(s) = item.as_str() else {
                    return Err(CoherenceViolation::new(
                        CoherenceRule::MalformedEndVariant,
                        format!("{location}[{idx}]"),
                        "`open` array elements must be strings",
                    ));
                };
                ids.push(s);
            }
            ids
        }
        _ => {
            return Err(CoherenceViolation::new(
                CoherenceRule::MalformedEndVariant,
                location,
                "`open` must be an entry ID string or non-empty array of entry IDs",
            ));
        }
    };
    let mut seen = BTreeSet::new();
    for id in raw_ids {
        if !is_entry_id(id) {
            return Err(CoherenceViolation::new(
                CoherenceRule::MalformedEndVariant,
                location,
                format!("`{id}` is not a valid entry ID"),
            ));
        }
        if !seen.insert(id.to_owned()) {
            return Err(CoherenceViolation::new(
                CoherenceRule::MalformedEndVariant,
                location,
                format!("duplicate entry ID `{id}` in `open`"),
            ));
        }
    }
    Ok(EndSpec::Open(seen.into_iter().collect()))
}

fn parse_nomodel_variant(
    value: &toml::Value,
    taken_readings: &[String],
    location: &str,
) -> Result<EndSpec, CoherenceViolation> {
    if value.is_str() {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "`nomodel` must be a non-empty array of distinct IDs, not a plain string",
        ));
    }
    let Some(arr) = value.as_array() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "`nomodel` must be a non-empty array of IDs",
        ));
    };
    if arr.is_empty() {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "`nomodel` array must be non-empty",
        ));
    }
    let mut seen = BTreeSet::new();
    for (idx, item) in arr.iter().enumerate() {
        let Some(id) = item.as_str() else {
            return Err(CoherenceViolation::new(
                CoherenceRule::MalformedEndVariant,
                format!("{location}[{idx}]"),
                "`nomodel` elements must be strings",
            ));
        };
        if !seen.insert(id.to_owned()) {
            return Err(CoherenceViolation::new(
                CoherenceRule::MalformedEndVariant,
                location,
                format!("duplicate ID `{id}` in `nomodel`"),
            ));
        }
        if is_reading_id(id) {
            if !taken_readings.iter().any(|taken| taken == id) {
                return Err(CoherenceViolation::new(
                    CoherenceRule::UntakenNoModelReading,
                    location,
                    format!(
                        "reading-qualified ID `{id}` in `nomodel` is not among taken readings {taken_readings:?}"
                    ),
                ));
            }
        } else if !is_entry_id(id) {
            return Err(CoherenceViolation::new(
                CoherenceRule::MalformedEndVariant,
                location,
                format!("`{id}` is not a valid entry ID or taken reading ID"),
            ));
        }
    }
    Ok(EndSpec::NoModel(seen.into_iter().collect()))
}

fn parse_refused_variant(
    value: &toml::Value,
    location: &str,
) -> Result<EndSpec, CoherenceViolation> {
    let Some(id) = value.as_str() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "`refused` must be an entry ID string",
        ));
    };
    if !is_entry_id(id) {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            format!("`{id}` is not a valid entry ID"),
        ));
    }
    Ok(EndSpec::Refused(id.to_owned()))
}

fn parse_unsupported_variant(
    value: &toml::Value,
    location: &str,
) -> Result<EndSpec, CoherenceViolation> {
    let Some(ticket) = value.as_str() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "`unsupported` must be a ticket string",
        ));
    };
    if !is_ticket_name(ticket) {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            format!("`{ticket}` is not a valid ticket name"),
        ));
    }
    Ok(EndSpec::Unsupported(ticket.to_owned()))
}

fn parse_unwritable_variant(
    value: &toml::Value,
    location: &str,
) -> Result<EndSpec, CoherenceViolation> {
    let Some(tbl) = value.as_table() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "`unwritable` must be a table with keys `sort` and `entry`",
        ));
    };
    let keys: Vec<&str> = tbl.keys().map(String::as_str).collect();
    if keys != ["entry", "sort"] {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            format!("`unwritable` must have exact keys `sort` and `entry`, found {keys:?}"),
        ));
    }
    let Some(sort) = tbl.get("sort").and_then(toml::Value::as_str) else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            format!("{location}.sort"),
            "`unwritable.sort` must be a non-empty string",
        ));
    };
    if sort.is_empty() {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            format!("{location}.sort"),
            "`unwritable.sort` must be non-empty",
        ));
    }
    let Some(entry) = tbl.get("entry").and_then(toml::Value::as_str) else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            format!("{location}.entry"),
            "`unwritable.entry` must be a valid entry ID string",
        ));
    };
    if !is_entry_or_part_id(entry) {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            format!("{location}.entry"),
            format!("`{entry}` is not a valid entry ID (with optional part `(N)`)"),
        ));
    }
    Ok(EndSpec::Unwritable {
        sort: sort.to_owned(),
        entry: entry.to_owned(),
    })
}

fn parse_undetermined_variant(
    value: &toml::Value,
    policy: &CoherencePolicy,
    location: &str,
) -> Result<EndSpec, CoherenceViolation> {
    let Some(tbl) = value.as_table() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            "`undetermined` must be a table with exact key `entry`",
        ));
    };
    let keys: Vec<&str> = tbl.keys().map(String::as_str).collect();
    if keys != ["entry"] {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            location,
            format!("`undetermined` must have exact key `entry`, found {keys:?}"),
        ));
    }
    let Some(entry) = tbl.get("entry").and_then(toml::Value::as_str) else {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            format!("{location}.entry"),
            "`undetermined.entry` must be a string",
        ));
    };
    if let Some(expected) = policy.undetermined_id.as_deref() {
        if entry != expected {
            return Err(CoherenceViolation::new(
                CoherenceRule::MalformedEndVariant,
                format!("{location}.entry"),
                format!("`undetermined.entry` is `{entry}`, expected `{expected}`"),
            ));
        }
    } else if !is_entry_or_part_id(entry) {
        return Err(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            format!("{location}.entry"),
            format!("`{entry}` is not a valid entry ID"),
        ));
    }
    Ok(EndSpec::Undetermined {
        entry: entry.to_owned(),
    })
}

// =============================================================================
// 2 & 3. Control and Malformed `end.toml` checkers
// =============================================================================

struct ParsedBlock {
    end: EndSpec,
    readings: Vec<String>,
    defaults: Option<BTreeMap<String, String>>,
}

struct ParsedDefaultEnd {
    end: EndSpec,
    defaults: BTreeMap<String, String>,
}

fn parse_defaults_table(
    value: &toml::Value,
    rule: CoherenceRule,
    location: &str,
) -> Result<BTreeMap<String, String>, CoherenceViolation> {
    let Some(tbl) = value.as_table() else {
        return Err(CoherenceViolation::new(
            rule,
            location,
            "defaults must be a non-empty table of parameter = reading",
        ));
    };
    if tbl.is_empty() {
        return Err(CoherenceViolation::new(
            rule,
            location,
            "defaults table must be non-empty",
        ));
    }
    let mut out = BTreeMap::new();
    for (param, val) in tbl {
        let Some(reading) = val.as_str() else {
            return Err(CoherenceViolation::new(
                rule,
                format!("{location}.{param}"),
                "default reading value must be a non-empty string",
            ));
        };
        if reading.is_empty() {
            return Err(CoherenceViolation::new(
                rule,
                format!("{location}.{param}"),
                "default reading value must be non-empty",
            ));
        }
        out.insert(param.clone(), reading.to_owned());
    }
    Ok(out)
}

fn validate_spurious_markers(
    value: &toml::Value,
    location: &str,
) -> Result<(), CoherenceViolation> {
    let Some(arr) = value.as_array() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::InvalidStrictBlockMetadata,
            location,
            "`spurious` must be a non-empty array of tables",
        ));
    };
    if arr.is_empty() {
        return Err(CoherenceViolation::new(
            CoherenceRule::InvalidStrictBlockMetadata,
            location,
            "`spurious` array must be non-empty",
        ));
    }
    let mut seen_mutants = BTreeSet::new();
    for (idx, item) in arr.iter().enumerate() {
        let item_loc = format!("{location}[{idx}]");
        let Some(tbl) = item.as_table() else {
            return Err(CoherenceViolation::new(
                CoherenceRule::InvalidStrictBlockMetadata,
                item_loc,
                "spurious marker must be a table",
            ));
        };
        let keys: Vec<&str> = tbl.keys().map(String::as_str).collect();
        if keys != ["mutant", "reason"] {
            return Err(CoherenceViolation::new(
                CoherenceRule::InvalidStrictBlockMetadata,
                item_loc,
                format!("spurious marker must have exact keys `mutant` and `reason`, found {keys:?}"),
            ));
        }
        let Some(mutant) = tbl.get("mutant").and_then(toml::Value::as_str) else {
            return Err(CoherenceViolation::new(
                CoherenceRule::InvalidStrictBlockMetadata,
                format!("{item_loc}.mutant"),
                "spurious marker `mutant` must be a non-empty string",
            ));
        };
        if mutant.is_empty() {
            return Err(CoherenceViolation::new(
                CoherenceRule::InvalidStrictBlockMetadata,
                format!("{item_loc}.mutant"),
                "spurious marker `mutant` must be non-empty",
            ));
        }
        let Some(reason) = tbl.get("reason").and_then(toml::Value::as_str) else {
            return Err(CoherenceViolation::new(
                CoherenceRule::InvalidStrictBlockMetadata,
                format!("{item_loc}.reason"),
                "spurious marker `reason` must be a non-blank string",
            ));
        };
        if reason.trim().is_empty() {
            return Err(CoherenceViolation::new(
                CoherenceRule::InvalidStrictBlockMetadata,
                format!("{item_loc}.reason"),
                "spurious marker `reason` must be non-blank",
            ));
        }
        if !seen_mutants.insert(mutant.to_owned()) {
            return Err(CoherenceViolation::new(
                CoherenceRule::InvalidStrictBlockMetadata,
                location,
                format!("duplicate spurious mutant `{mutant}`"),
            ));
        }
    }
    Ok(())
}

fn parse_reading_list(
    value: &toml::Value,
    location: &str,
) -> Result<Vec<String>, CoherenceViolation> {
    let Some(arr) = value.as_array() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::InvalidEndBlocks,
            location,
            "`readings` must be an array of hypothesis ID strings",
        ));
    };
    let mut out = Vec::with_capacity(arr.len());
    let mut seen = BTreeSet::new();
    for (idx, item) in arr.iter().enumerate() {
        let Some(id) = item.as_str() else {
            return Err(CoherenceViolation::new(
                CoherenceRule::InvalidEndBlocks,
                format!("{location}[{idx}]"),
                "`readings` elements must be strings",
            ));
        };
        if !seen.insert(id.to_owned()) {
            return Err(CoherenceViolation::new(
                CoherenceRule::DuplicateReadingBlock,
                location,
                format!("reading `{id}` listed twice in one block"),
            ));
        }
        out.push(id.to_owned());
    }
    Ok(out)
}

fn parse_single_control_block(
    tbl: &toml::map::Map<String, toml::Value>,
    loc: &str,
    policy: &CoherencePolicy,
    report: &mut CoherenceReport,
) -> Option<ParsedBlock> {
    let readings = match tbl.get("readings") {
        Some(v) => match parse_reading_list(v, &format!("{loc}.readings")) {
            Ok(rs) => rs,
            Err(err) => {
                report.push(err);
                return None;
            }
        },
        None => Vec::new(),
    };
    let defaults = match tbl.get("defaults") {
        Some(v) => match parse_defaults_table(
            v,
            CoherenceRule::InvalidStrictBlockMetadata,
            &format!("{loc}.defaults"),
        ) {
            Ok(d) => Some(d),
            Err(err) => {
                report.push(err);
                None
            }
        },
        None => None,
    };
    if let Some(spurious_val) = tbl.get("spurious")
        && let Err(err) = validate_spurious_markers(spurious_val, &format!("{loc}.spurious"))
    {
        report.push(err);
    }
    if (tbl.contains_key("defaults") || tbl.contains_key("spurious")) && !readings.is_empty() {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidStrictBlockMetadata,
            loc,
            "`defaults` and `spurious` are permitted only on the strict block",
        ));
    }

    let mut end_only = tbl.clone();
    end_only.remove("readings");
    end_only.remove("defaults");
    end_only.remove("spurious");

    let end = match validate_end_table(&end_only, &readings, policy, loc) {
        Ok(end) => end,
        Err(err) => {
            report.push(err);
            return None;
        }
    };
    Some(ParsedBlock {
        end,
        readings,
        defaults,
    })
}

fn parse_control_blocks(
    value: &toml::Value,
    policy: &CoherencePolicy,
    report: &mut CoherenceReport,
) -> Vec<ParsedBlock> {
    let Some(arr) = value.as_array() else {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidEndBlocks,
            "end",
            "control `end` must be `[[end]]` array of tables, not a plain `[end]` table",
        ));
        return Vec::new();
    };
    if arr.is_empty() {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidEndBlocks,
            "end",
            "control `[[end]]` must contain at least one block",
        ));
        return Vec::new();
    }

    let mut blocks = Vec::with_capacity(arr.len());
    let mut reading_sets: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut strict_count = 0_usize;

    for (idx, block_val) in arr.iter().enumerate() {
        let loc = format!("end[{idx}]");
        let Some(tbl) = block_val.as_table() else {
            report.push(CoherenceViolation::new(
                CoherenceRule::InvalidEndBlocks,
                loc,
                "each `[[end]]` entry must be a table",
            ));
            continue;
        };
        let Some(block) = parse_single_control_block(tbl, &loc, policy, report) else {
            continue;
        };
        if block.readings.is_empty() {
            strict_count += 1;
        } else {
            let mut sorted_readings = block.readings.clone();
            sorted_readings.sort();
            if !reading_sets.insert(sorted_readings) {
                report.push(CoherenceViolation::new(
                    CoherenceRule::DuplicateReadingBlock,
                    &loc,
                    "duplicate set of readings across `[[end]]` blocks",
                ));
            }
        }
        blocks.push(block);
    }

    if strict_count == 0 {
        report.push(CoherenceViolation::new(
            CoherenceRule::MissingStrictBlock,
            "end",
            "control must declare exactly one strict `[[end]]` block (without readings), found 0",
        ));
    } else if strict_count > 1 {
        report.push(CoherenceViolation::new(
            CoherenceRule::MultipleStrictBlocks,
            "end",
            format!("control must declare exactly one strict `[[end]]` block, found {strict_count}"),
        ));
    }

    blocks
}

fn parse_control_default_end(
    value: &toml::Value,
    strict: &ParsedBlock,
    policy: &CoherencePolicy,
    report: &mut CoherenceReport,
) -> Option<ParsedDefaultEnd> {
    let Some(tbl) = value.as_table() else {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidDefaultEndPartner,
            "default_end",
            "`default_end` must be a table",
        ));
        return None;
    };
    let Some(defaults_val) = tbl.get("defaults") else {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidDefaultEndPartner,
            "default_end",
            "`default_end` must contain a non-empty `defaults` table",
        ));
        return None;
    };
    let defaults = match parse_defaults_table(
        defaults_val,
        CoherenceRule::InvalidDefaultEndPartner,
        "default_end.defaults",
    ) {
        Ok(d) => d,
        Err(err) => {
            report.push(err);
            return None;
        }
    };
    if strict.defaults.is_some() {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidDefaultEndPartner,
            "default_end",
            "`default_end` cannot appear when the strict `[[end]]` block also states `defaults`",
        ));
    }

    let mut end_only = tbl.clone();
    end_only.remove("defaults");
    let end = match validate_end_table(&end_only, &[], policy, "default_end") {
        Ok(e) => e,
        Err(err) => {
            report.push(err);
            return None;
        }
    };

    match &strict.end {
        EndSpec::Open(_) | EndSpec::Unsupported(_) => Some(ParsedDefaultEnd { end, defaults }),
        EndSpec::Finals(_) => {
            if !matches!(end, EndSpec::Finals(_)) {
                report.push(CoherenceViolation::new(
                    CoherenceRule::InvalidDefaultEndPartner,
                    "default_end",
                    format!(
                        "`default_end` beside strict `finals` must also be `finals`, found `{}`",
                        end.kind_name()
                    ),
                ));
                return None;
            }
            Some(ParsedDefaultEnd { end, defaults })
        }
        other => {
            report.push(CoherenceViolation::new(
                CoherenceRule::InvalidDefaultEndPartner,
                "default_end",
                format!(
                    "`default_end` is not permitted beside strict `{}` end",
                    other.kind_name()
                ),
            ));
            None
        }
    }
}

fn parse_evidence_ids(
    tbl: &toml::map::Map<String, toml::Value>,
    loc: &str,
    report: &mut CoherenceReport,
) -> Option<Vec<String>> {
    let Some(arr) = tbl.get("nomodel").and_then(toml::Value::as_array) else {
        report.push(CoherenceViolation::new(
            CoherenceRule::NoModelEvidenceMismatch,
            format!("{loc}.nomodel"),
            "evidence `nomodel` must be a non-empty array of distinct IDs",
        ));
        return None;
    };
    if arr.is_empty() {
        report.push(CoherenceViolation::new(
            CoherenceRule::NoModelEvidenceMismatch,
            format!("{loc}.nomodel"),
            "evidence `nomodel` must be a non-empty array of distinct IDs",
        ));
        return None;
    }
    let mut seen = BTreeSet::new();
    for id_val in arr {
        let Some(id) = id_val.as_str() else {
            report.push(CoherenceViolation::new(
                CoherenceRule::NoModelEvidenceMismatch,
                format!("{loc}.nomodel"),
                "evidence `nomodel` must be a non-empty array of distinct entry or reading IDs",
            ));
            return None;
        };
        if !(is_entry_id(id) || is_reading_id(id)) || !seen.insert(id.to_owned()) {
            report.push(CoherenceViolation::new(
                CoherenceRule::NoModelEvidenceMismatch,
                format!("{loc}.nomodel"),
                "evidence `nomodel` must be a non-empty array of distinct entry or reading IDs",
            ));
            return None;
        }
    }
    Some(seen.into_iter().collect())
}

fn parse_evidence_scope(
    tbl: &toml::map::Map<String, toml::Value>,
    loc: &str,
    report: &mut CoherenceReport,
) -> Option<String> {
    let Some(under) = tbl
        .get("under")
        .and_then(toml::Value::as_str)
        .filter(|u| EVIDENCE_SCOPE_VALUES.contains(u))
    else {
        report.push(CoherenceViolation::new(
            CoherenceRule::NoModelEvidenceMismatch,
            format!("{loc}.under"),
            format!("`under` must be one of {EVIDENCE_SCOPE_VALUES:?}"),
        ));
        return None;
    };
    if under != "reading" {
        if tbl.contains_key("point") || tbl.contains_key("reading") {
            report.push(CoherenceViolation::new(
                CoherenceRule::NoModelEvidenceMismatch,
                loc,
                "`point` and `reading` are allowed only when `under = \"reading\"`",
            ));
            return None;
        }
        return Some(under.to_owned());
    }
    let point = tbl.get("point").and_then(toml::Value::as_str);
    let reading = tbl.get("reading").and_then(toml::Value::as_str);
    let point_ok = point.is_some_and(is_point_id);
    if !point_ok {
        report.push(CoherenceViolation::new(
            CoherenceRule::NoModelEvidenceMismatch,
            format!("{loc}.point"),
            "`under = \"reading\"` requires a valid `point` ID",
        ));
    }
    let reading_ok = match (point, reading) {
        (Some(p), Some(r)) if point_ok => is_reading_id(&format!("{p}#{r}")),
        _ => false,
    };
    if !reading_ok {
        report.push(CoherenceViolation::new(
            CoherenceRule::NoModelEvidenceMismatch,
            format!("{loc}.reading"),
            "`under = \"reading\"` requires a valid `reading` name",
        ));
    }
    match (point, reading) {
        (Some(p), Some(r)) if point_ok && reading_ok => Some(format!("reading:{p}#{r}")),
        _ => None,
    }
}

fn parse_no_model_evidence_record(
    item: &toml::Value,
    loc: &str,
    records_by_scope: &mut BTreeMap<String, Vec<String>>,
    report: &mut CoherenceReport,
) {
    let Some(tbl) = item.as_table() else {
        report.push(CoherenceViolation::new(
            CoherenceRule::NoModelEvidenceMismatch,
            loc,
            "no-model evidence entry must be a table",
        ));
        return;
    };
    let mut record_valid = true;
    for key in tbl.keys() {
        if !EVIDENCE_ALLOWED_KEYS.contains(&key.as_str()) {
            report.push(CoherenceViolation::new(
                CoherenceRule::NoModelEvidenceMismatch,
                loc,
                format!("unexpected key `{key}` in no-model evidence record"),
            ));
            record_valid = false;
        }
    }
    let ids = if let Some(ids) = parse_evidence_ids(tbl, loc, report) {
        ids
    } else {
        record_valid = false;
        Vec::new()
    };
    let scope_key = parse_evidence_scope(tbl, loc, report);
    if scope_key.is_none() {
        record_valid = false;
    }

    let evidence = match tbl.get("evidence").and_then(toml::Value::as_str) {
        Some(e) if EVIDENCE_KIND_VALUES.contains(&e) => Some(e),
        _ => {
            report.push(CoherenceViolation::new(
                CoherenceRule::NoModelEvidenceMismatch,
                format!("{loc}.evidence"),
                format!("`evidence` must be one of {EVIDENCE_KIND_VALUES:?}"),
            ));
            record_valid = false;
            None
        }
    };

    let cert_present = tbl.contains_key("certificate");
    let cert_valid = tbl
        .get("certificate")
        .and_then(toml::Value::as_str)
        .is_some_and(|s| !s.is_empty());
    if let Some(ev) = evidence
        && ((ev == "certified" && !cert_valid) || (ev != "certified" && cert_present))
    {
        report.push(CoherenceViolation::new(
            CoherenceRule::NoModelEvidenceMismatch,
            loc,
            "`certificate` must be a non-empty string if and only if `evidence = \"certified\"`",
        ));
        record_valid = false;
    }

    if let Some(key) = scope_key {
        match records_by_scope.entry(key) {
            std::collections::btree_map::Entry::Occupied(occ) => {
                report.push(CoherenceViolation::new(
                    CoherenceRule::NoModelEvidenceMismatch,
                    loc,
                    format!("duplicate no-model evidence record for scope `{}`", occ.key()),
                ));
            }
            std::collections::btree_map::Entry::Vacant(vac) => {
                if record_valid {
                    vac.insert(ids);
                }
            }
        }
    }
}

fn check_no_model_evidence(
    raw: Option<&toml::Value>,
    strict_end: Option<&EndSpec>,
    default_end: Option<&EndSpec>,
    policy: &CoherencePolicy,
    report: &mut CoherenceReport,
) {
    let mut records_by_scope: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(value) = raw {
        let Some(arr) = value.as_array() else {
            report.push(CoherenceViolation::new(
                CoherenceRule::NoModelEvidenceMismatch,
                "p3",
                "no-model evidence records must be an array of tables",
            ));
            return;
        };
        for (idx, item) in arr.iter().enumerate() {
            parse_no_model_evidence_record(
                item,
                &format!("p3[{idx}]"),
                &mut records_by_scope,
                report,
            );
        }
    }

    for (scope, end) in [("strict", strict_end), ("default", default_end)] {
        let Some(EndSpec::NoModel(expected_ids)) = end else {
            continue;
        };
        if expected_ids.len() > policy.max_no_model_evidence_ids {
            report.push(CoherenceViolation::new(
                CoherenceRule::NoModelEvidenceMismatch,
                scope,
                format!(
                    "`{scope}` nomodel set has {} IDs, exceeding limit {}",
                    expected_ids.len(),
                    policy.max_no_model_evidence_ids
                ),
            ));
        }
        match records_by_scope.get(scope) {
            Some(recorded) if recorded == expected_ids => {}
            Some(recorded) => {
                report.push(CoherenceViolation::new(
                    CoherenceRule::NoModelEvidenceMismatch,
                    scope,
                    format!(
                        "`{scope}` nomodel IDs {expected_ids:?} do not match evidence record {recorded:?}"
                    ),
                ));
            }
            None => {
                report.push(CoherenceViolation::new(
                    CoherenceRule::NoModelEvidenceMismatch,
                    scope,
                    format!(
                        "`{scope}` end is nomodel {expected_ids:?}, but no matching evidence record stands under `{scope}`"
                    ),
                ));
            }
        }
    }
}

/// Checks full structural, module, readings, default-end, evidence, finals-shape, and openness
/// coherence of a control `end.toml` document against an already-parsed KORE [`Definition`].
#[must_use]
pub fn check_control_end(
    control_id: &str,
    end_toml: &str,
    definition: &Definition,
    start_kore: Option<&str>,
    readings_table: Option<&ReadingsTable>,
    policy: &CoherencePolicy,
) -> CoherenceReport {
    check_control_end_impl(
        control_id,
        end_toml,
        Ok(definition),
        start_kore,
        readings_table,
        policy,
    )
}

/// Parses `definition_kore` via [`kayo_kore::parse_definition`] and checks full coherence of a
/// control `end.toml`.
///
/// If `definition_kore` fails strict KORE parsing (for example, a lexical-refusal test with raw
/// control or non-ASCII bytes in a string literal), the parse error is accepted only when the
/// control's strict end is `refused` (and `module_absent` is not `true`); otherwise
/// [`CoherenceRule::KoreParseError`] is reported.
#[must_use]
pub fn check_control_end_source(
    control_id: &str,
    end_toml: &str,
    definition_kore: &str,
    start_kore: Option<&str>,
    readings_table: Option<&ReadingsTable>,
    policy: &CoherencePolicy,
) -> CoherenceReport {
    match kayo_kore::parse_definition(definition_kore) {
        Ok(def) => check_control_end_impl(
            control_id,
            end_toml,
            Ok(&def),
            start_kore,
            readings_table,
            policy,
        ),
        Err(err) => {
            let err_msg = err.to_string();
            check_control_end_impl(
                control_id,
                end_toml,
                Err(&err_msg),
                start_kore,
                readings_table,
                policy,
            )
        }
    }
}

fn check_control_top_level<'a>(
    doc: &'a toml::map::Map<String, toml::Value>,
    definition: Result<&Definition, &str>,
    report: &mut CoherenceReport,
) -> (Option<&'a str>, bool) {
    let required_keys: Vec<&str> = doc
        .keys()
        .map(String::as_str)
        .filter(|k| !matches!(*k, "module_absent" | "default_end" | "p3" | "count_release"))
        .collect();
    if required_keys != ["argument", "end", "module"] {
        let all_keys: Vec<&str> = doc.keys().map(String::as_str).collect();
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidTopLevelKeys,
            "end.toml",
            format!(
                "control top-level keys must be required {{module, argument, end}} and optional {{module_absent, default_end, p3, count_release}}; found {all_keys:?}"
            ),
        ));
    }

    let module_absent = match doc.get("module_absent") {
        None => false,
        Some(toml::Value::Boolean(true)) => true,
        Some(_) => {
            report.push(CoherenceViolation::new(
                CoherenceRule::InvalidModuleAbsent,
                "module_absent",
                "`module_absent` may only be written as `true`",
            ));
            false
        }
    };
    if module_absent && doc.contains_key("default_end") {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidModuleAbsent,
            "default_end",
            "`default_end` is forbidden when `module_absent = true`",
        ));
    }

    let module = match doc.get("module").and_then(toml::Value::as_str) {
        Some(m) if !m.is_empty() => Some(m),
        _ => {
            report.push(CoherenceViolation::new(
                CoherenceRule::InvalidTopLevelKeys,
                "module",
                "`module` must be a non-empty string",
            ));
            None
        }
    };

    match doc.get("argument").and_then(toml::Value::as_str) {
        Some(arg) if !arg.trim().is_empty() => {}
        _ => {
            report.push(CoherenceViolation::new(
                CoherenceRule::BlankArgument,
                "argument",
                "`argument` must be a non-blank string",
            ));
        }
    }

    if let (Some(mod_name), Ok(def)) = (module, definition) {
        let present = def.modules.iter().any(|m| m.name.as_str() == mod_name);
        if module_absent && present {
            report.push(CoherenceViolation::new(
                CoherenceRule::UnexpectedModulePresence,
                "module",
                format!("module `{mod_name}` exists in definition despite `module_absent = true`"),
            ));
        } else if !module_absent && !present {
            report.push(CoherenceViolation::new(
                CoherenceRule::MissingModule,
                "module",
                format!("module `{mod_name}` not found in KORE definition"),
            ));
        }
    }

    (module, module_absent)
}

fn check_readings_admissibility(
    blocks: &[ParsedBlock],
    readings_table: Option<&ReadingsTable>,
    policy: &CoherencePolicy,
    report: &mut CoherenceReport,
) -> Vec<bool> {
    let mut inadmissible_flags = vec![false; blocks.len()];
    let Some(rt) = readings_table else {
        return inadmissible_flags;
    };
    for (idx, block) in blocks.iter().enumerate() {
        let admissibility = rt.check_admissible(&block.readings);
        let is_inadmissible = admissibility.is_err();
        inadmissible_flags[idx] = is_inadmissible;
        let states_inadmissible = match (&block.end, policy.inadmissible_ticket.as_deref()) {
            (EndSpec::Unsupported(t), Some(expected)) => t == expected,
            (EndSpec::Unsupported(_), None) => is_inadmissible,
            _ => false,
        };
        if is_inadmissible && !states_inadmissible {
            let reason = admissibility.err().unwrap_or_default();
            report.push(CoherenceViolation::new(
                CoherenceRule::InadmissibleReadings,
                format!("end[{idx}]"),
                format!(
                    "readings are inadmissible ({reason}), so end must be `unsupported` with the inadmissible-readings ticket"
                ),
            ));
        } else if !is_inadmissible && states_inadmissible {
            report.push(CoherenceViolation::new(
                CoherenceRule::InadmissibleReadings,
                format!("end[{idx}]"),
                "end states the inadmissible-readings ticket, but block readings are admissible",
            ));
        }
    }
    inadmissible_flags
}

fn check_control_module_absent_ends(
    blocks: &[ParsedBlock],
    policy: &CoherencePolicy,
    report: &mut CoherenceReport,
) {
    for (idx, block) in blocks.iter().enumerate() {
        let matches_policy = match (&block.end, policy.module_absent_id.as_deref()) {
            (EndSpec::Refused(id), Some(expected)) => id == expected,
            (EndSpec::Refused(_), None) => true,
            _ => false,
        };
        if !matches_policy {
            report.push(CoherenceViolation::new(
                CoherenceRule::InvalidModuleAbsent,
                format!("end[{idx}]"),
                "every `[[end]]` block under `module_absent = true` must be `refused` with the configured module-absent ruling ID",
            ));
        }
    }
}

fn check_duplicate_default_end_finals(
    strict: Option<&ParsedBlock>,
    default_end: Option<&ParsedDefaultEnd>,
    policy: &CoherencePolicy,
    report: &mut CoherenceReport,
) {
    if let (
        Some(strict_blk),
        Some(ParsedDefaultEnd {
            end: EndSpec::Finals(default_finals),
            defaults,
        }),
    ) = (strict, default_end)
        && let EndSpec::Finals(strict_finals) = &strict_blk.end
        && finals_agree_by_meaning(strict_finals, default_finals)
    {
        let non_unnamed: Vec<&str> = defaults
            .iter()
            .filter(|(k, v)| policy.unnamed_naming_parameters.get(*k) != Some(*v))
            .map(|(k, _)| k.as_str())
            .collect();
        if !non_unnamed.is_empty() {
            report.push(CoherenceViolation::new(
                CoherenceRule::DuplicateDefaultEndFinals,
                "default_end",
                format!(
                    "`default_end` finals agree by meaning with strict `finals`, and defaults {non_unnamed:?} are not all unnamed naming-only decisions"
                ),
            ));
        }
    }
}

fn check_control_all_finals(
    def: &Definition,
    mod_name: &str,
    start: &str,
    blocks: &[ParsedBlock],
    block_inadmissible: &[bool],
    default_end: Option<&ParsedDefaultEnd>,
    report: &mut CoherenceReport,
) {
    for (idx, block) in blocks.iter().enumerate() {
        if !block_inadmissible[idx]
            && let EndSpec::Finals(finals) = &block.end
        {
            report.extend(check_finals_coherence(
                def,
                mod_name,
                start,
                finals,
                &format!("end[{idx}]"),
            ));
        }
    }
    if let Some(ParsedDefaultEnd {
        end: EndSpec::Finals(finals),
        ..
    }) = default_end
    {
        report.extend(check_finals_coherence(
            def,
            mod_name,
            start,
            finals,
            "default_end",
        ));
    }
}

fn check_control_end_impl(
    control_id: &str,
    end_toml: &str,
    definition: Result<&Definition, &str>,
    start_kore: Option<&str>,
    readings_table: Option<&ReadingsTable>,
    policy: &CoherencePolicy,
) -> CoherenceReport {
    let mut report = CoherenceReport::default();
    let doc_value: toml::Value = match toml::from_str(end_toml) {
        Ok(v) => v,
        Err(err) => {
            report.push(CoherenceViolation::new(
                CoherenceRule::InvalidTomlDocument,
                "end.toml",
                format!("failed to parse TOML: {err}"),
            ));
            return report;
        }
    };
    let Some(doc) = doc_value.as_table() else {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidTomlDocument,
            "end.toml",
            "document root must be a TOML table",
        ));
        return report;
    };

    let (module, module_absent) = check_control_top_level(doc, definition, &mut report);
    let blocks = match doc.get("end") {
        Some(v) => parse_control_blocks(v, policy, &mut report),
        None => Vec::new(),
    };
    let strict_block = blocks.iter().find(|b| b.readings.is_empty());

    if let Err(parse_err) = definition {
        let strict_is_refused =
            strict_block.is_some_and(|b| matches!(b.end, EndSpec::Refused(_)));
        if !strict_is_refused || module_absent {
            report.push(CoherenceViolation::new(
                CoherenceRule::KoreParseError,
                "definition.kore",
                format!("failed to parse KORE definition: {parse_err}"),
            ));
        }
    }
    if module_absent {
        check_control_module_absent_ends(&blocks, policy, &mut report);
    }

    let block_inadmissible =
        check_readings_admissibility(&blocks, readings_table, policy, &mut report);
    let default_end = match (doc.get("default_end"), strict_block) {
        (Some(v), Some(strict)) if !module_absent => {
            parse_control_default_end(v, strict, policy, &mut report)
        }
        _ => None,
    };
    check_duplicate_default_end_finals(strict_block, default_end.as_ref(), policy, &mut report);
    check_no_model_evidence(
        doc.get("p3"),
        strict_block.map(|b| &b.end),
        default_end.as_ref().map(|d| &d.end),
        policy,
        &mut report,
    );

    if let (Ok(def), Some(start), Some(mod_name)) = (definition, start_kore, module)
        && !module_absent
    {
        check_control_all_finals(
            def,
            mod_name,
            start,
            &blocks,
            &block_inadmissible,
            default_end.as_ref(),
            &mut report,
        );
    }
    if let (Ok(def), Some(start)) = (definition, start_kore)
        && strict_block.is_some()
        && !module_absent
    {
        report.extend(check_control_openness_table(
            control_id,
            def,
            start,
            doc,
            policy,
        ));
    }

    report
}

/// Checks structural, module, end-table, and optional finals coherence of a malformed-program `end.toml`
/// against an already-parsed KORE [`Definition`].
#[must_use]
pub fn check_malformed_end(
    end_toml: &str,
    definition: &Definition,
    start_kore: Option<&str>,
    policy: &CoherencePolicy,
) -> CoherenceReport {
    check_malformed_end_impl(end_toml, Ok(definition), start_kore, policy)
}

/// Parses `definition_kore` via [`kayo_kore::parse_definition`] and checks coherence of a
/// malformed-program `end.toml`.
///
/// An unparseable KORE definition is accepted only when `[end]` is `refused`; otherwise
/// [`CoherenceRule::KoreParseError`] is reported.
#[must_use]
pub fn check_malformed_end_source(
    end_toml: &str,
    definition_kore: &str,
    start_kore: Option<&str>,
    policy: &CoherencePolicy,
) -> CoherenceReport {
    match kayo_kore::parse_definition(definition_kore) {
        Ok(def) => check_malformed_end_impl(end_toml, Ok(&def), start_kore, policy),
        Err(err) => {
            let err_msg = err.to_string();
            check_malformed_end_impl(end_toml, Err(&err_msg), start_kore, policy)
        }
    }
}

fn check_malformed_end_impl(
    end_toml: &str,
    definition: Result<&Definition, &str>,
    start_kore: Option<&str>,
    policy: &CoherencePolicy,
) -> CoherenceReport {
    let mut report = CoherenceReport::default();
    let doc_value: toml::Value = match toml::from_str(end_toml) {
        Ok(v) => v,
        Err(err) => {
            report.push(CoherenceViolation::new(
                CoherenceRule::InvalidTomlDocument,
                "end.toml",
                format!("failed to parse TOML: {err}"),
            ));
            return report;
        }
    };
    let Some(doc) = doc_value.as_table() else {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidTomlDocument,
            "end.toml",
            "document root must be a TOML table",
        ));
        return report;
    };

    let keys: Vec<&str> = doc.keys().map(String::as_str).collect();
    if keys != ["end", "module"] {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidTopLevelKeys,
            "end.toml",
            format!("malformed `end.toml` must have exact keys `module` and `end`, found {keys:?}"),
        ));
    }

    let module = match doc.get("module").and_then(toml::Value::as_str) {
        Some(m) if !m.is_empty() => {
            if let Ok(def) = &definition
                && !def.modules.iter().any(|dm| dm.name.as_str() == m)
            {
                report.push(CoherenceViolation::new(
                    CoherenceRule::MissingModule,
                    "module",
                    format!("module `{m}` not found in KORE definition"),
                ));
            }
            Some(m)
        }
        _ => {
            report.push(CoherenceViolation::new(
                CoherenceRule::InvalidTopLevelKeys,
                "module",
                "`module` must be a non-empty string",
            ));
            None
        }
    };

    let Some(end_val) = doc.get("end") else {
        return report;
    };
    let Some(end_table) = end_val.as_table() else {
        report.push(CoherenceViolation::new(
            CoherenceRule::MalformedEndVariant,
            "end",
            "malformed `end` must be a plain `[end]` table, not an array",
        ));
        return report;
    };

    match validate_end_table(end_table, &[], policy, "end") {
        Ok(EndSpec::Finals(finals)) => {
            match (&definition, start_kore, module) {
                (Ok(def), Some(start), Some(mod_name)) => {
                    report.extend(check_finals_coherence(
                        def, mod_name, start, &finals, "end",
                    ));
                }
                (Err(parse_err), _, _) => {
                    report.push(CoherenceViolation::new(
                        CoherenceRule::KoreParseError,
                        "definition.kore",
                        format!("failed to parse KORE definition: {parse_err}"),
                    ));
                }
                _ => {}
            }
        }
        Ok(EndSpec::Refused(_)) => {}
        Ok(_) => {
            if let Err(parse_err) = &definition {
                report.push(CoherenceViolation::new(
                    CoherenceRule::KoreParseError,
                    "definition.kore",
                    format!("failed to parse KORE definition: {parse_err}"),
                ));
            }
        }
        Err(err) => report.push(err),
    }

    report
}

// =============================================================================
// 4. Finals pattern & shape coherence
// =============================================================================

struct SymbolSortSignature<'a> {
    sort_vars: &'a [Identifier],
    result_sort: &'a Sort,
}

fn collect_module_symbol_sorts<'a>(
    definition: &'a Definition,
    module_name: &str,
) -> HashMap<&'a str, SymbolSortSignature<'a>> {
    let by_name: HashMap<&str, &kayo_kore::Module> = definition
        .modules
        .iter()
        .map(|m| (m.name.as_str(), m))
        .collect();
    let mut visited = BTreeSet::new();
    let mut stack = vec![module_name];
    let mut sigs = HashMap::new();

    while let Some(name) = stack.pop() {
        if !visited.insert(name) {
            continue;
        }
        let Some(module) = by_name.get(name) else {
            continue;
        };
        for sentence in &module.sentences {
            match sentence {
                Sentence::Import { module: dep, .. } => {
                    stack.push(dep.as_str());
                }
                Sentence::SymbolDecl {
                    symbol,
                    sort_vars,
                    result_sort,
                    ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol,
                    sort_vars,
                    result_sort,
                    ..
                } => {
                    sigs.entry(symbol.as_str()).or_insert(SymbolSortSignature {
                        sort_vars,
                        result_sort,
                    });
                }
                Sentence::AliasDecl {
                    alias,
                    sort_vars,
                    result_sort,
                    ..
                } => {
                    sigs.entry(alias.as_str()).or_insert(SymbolSortSignature {
                        sort_vars,
                        result_sort,
                    });
                }
                Sentence::SortDecl { .. }
                | Sentence::HookedSortDecl { .. }
                | Sentence::Axiom { .. }
                | Sentence::Claim { .. } => {}
            }
        }
    }
    sigs
}

fn substitute_sort(sort: &Sort, env: &BTreeMap<&str, &Sort>) -> Sort {
    match sort {
        Sort::Variable(id) => env
            .get(id.as_str())
            .map_or_else(|| sort.clone(), |replacement| (*replacement).clone()),
        Sort::Actual { name, args } => {
            if args.is_empty() {
                sort.clone()
            } else {
                let mapped: Vec<Sort> = args.iter().map(|a| substitute_sort(a, env)).collect();
                Sort::actual(name.clone(), mapped)
            }
        }
    }
}

/// Infers the KORE result sort of `pattern` in `module_name` of `definition`, if determinable.
#[must_use]
pub fn infer_pattern_sort(
    definition: &Definition,
    module_name: &str,
    pattern: &Pattern,
) -> Option<Sort> {
    let sigs = collect_module_symbol_sorts(definition, module_name);
    infer_pattern_sort_with_sigs(&sigs, pattern)
}

fn infer_pattern_sort_with_sigs(
    sigs: &HashMap<&str, SymbolSortSignature<'_>>,
    pattern: &Pattern,
) -> Option<Sort> {
    match pattern {
        Pattern::ElementVariable { sort, .. }
        | Pattern::SetVariable { sort, .. }
        | Pattern::DomainValue { sort, .. }
        | Pattern::Top { sort }
        | Pattern::Bottom { sort }
        | Pattern::Not { sort, .. }
        | Pattern::And { sort, .. }
        | Pattern::Or { sort, .. }
        | Pattern::Implies { sort, .. }
        | Pattern::Iff { sort, .. }
        | Pattern::Exists { sort, .. }
        | Pattern::Forall { sort, .. }
        | Pattern::Next { sort, .. }
        | Pattern::Rewrites { sort, .. } => Some(sort.clone()),
        Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => Some(variable.sort.clone()),
        Pattern::Ceil { result_sort, .. }
        | Pattern::Floor { result_sort, .. }
        | Pattern::Equals { result_sort, .. }
        | Pattern::In { result_sort, .. } => Some(result_sort.clone()),
        Pattern::Application {
            symbol, sort_args, ..
        }
        | Pattern::LeftAssoc {
            symbol, sort_args, ..
        }
        | Pattern::RightAssoc {
            symbol, sort_args, ..
        } => {
            let sig = sigs.get(symbol.as_str())?;
            if sig.sort_vars.len() != sort_args.len() {
                return None;
            }
            if sig.sort_vars.is_empty() {
                return Some(sig.result_sort.clone());
            }
            let env: BTreeMap<&str, &Sort> = sig
                .sort_vars
                .iter()
                .zip(sort_args.iter())
                .map(|(v, a)| (v.as_str(), a))
                .collect();
            Some(substitute_sort(sig.result_sort, &env))
        }
        Pattern::StringLiteral(_) => None,
    }
}

fn finals_agree_by_meaning(left: &[String], right: &[String]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let Ok(left_pats) = left
        .iter()
        .map(|s| parse_pattern(s))
        .collect::<Result<Vec<_>, _>>()
    else {
        return false;
    };
    let Ok(right_pats) = right
        .iter()
        .map(|s| parse_pattern(s))
        .collect::<Result<Vec<_>, _>>()
    else {
        return false;
    };
    let mut used = vec![false; right_pats.len()];
    for lp in &left_pats {
        let ld = digest_pattern_alpha_invariant(lp);
        let lk = pattern_to_kast(lp).ok();
        let matched = right_pats.iter().enumerate().find(|(j, rp)| {
            if used[*j] {
                return false;
            }
            if digest_pattern_alpha_invariant(rp) == ld {
                return true;
            }
            if let (Some(a), Ok(b)) = (&lk, pattern_to_kast(rp)) {
                return kast_first_difference(a, &b).is_none();
            }
            false
        });
        let Some((j, _)) = matched else {
            return false;
        };
        used[j] = true;
    }
    true
}

fn check_single_final_shape_and_vars(
    pat: &Pattern,
    fin_loc: &str,
    start_sort: Option<&Sort>,
    sigs: &HashMap<&str, SymbolSortSignature<'_>>,
    start_elem_free: &BTreeSet<&Variable>,
    start_set_free: &BTreeSet<&Variable>,
    report: &mut CoherenceReport,
) {
    if let Some(expected_sort) = start_sort {
        if let Some(violation) =
            end_shape_violation_finals(expected_sort, std::slice::from_ref(pat))
        {
            report.push(CoherenceViolation::new(
                CoherenceRule::FinalsShapeViolation,
                fin_loc,
                format!("{} ({})", violation.message, violation.kind.name()),
            ));
        } else if let Some(actual_sort) = infer_pattern_sort_with_sigs(sigs, pat)
            && &actual_sort != expected_sort
        {
            report.push(CoherenceViolation::new(
                CoherenceRule::FinalsShapeViolation,
                fin_loc,
                format!(
                    "final has sort {}, expected start sort {}",
                    actual_sort.to_kore_string(),
                    expected_sort.to_kore_string()
                ),
            ));
        }
    } else {
        let wrapped = Pattern::Application {
            symbol: Identifier::new("Lbldone"),
            sort_args: Box::new([]),
            args: Box::new([Pattern::Application {
                symbol: Identifier::new("LblSetItem"),
                sort_args: Box::new([]),
                args: Box::new([pat.clone()]),
            }]),
        };
        if let Some(msg) = end_shape_violation_kore(&wrapped) {
            report.push(CoherenceViolation::new(
                CoherenceRule::FinalsShapeViolation,
                fin_loc,
                msg,
            ));
        }
    }

    let fin_free = free_variables(pat);
    for var in &fin_free.element_vars {
        if !start_elem_free.contains(var) {
            report.push(CoherenceViolation::new(
                CoherenceRule::FinalsUnboundVariable,
                fin_loc,
                format!(
                    "final introduces free element variable `{}:{}` absent from start",
                    var.name,
                    var.sort.to_kore_string()
                ),
            ));
        }
    }
    for var in &fin_free.set_vars {
        if !start_set_free.contains(var) {
            report.push(CoherenceViolation::new(
                CoherenceRule::FinalsUnboundVariable,
                fin_loc,
                format!(
                    "final introduces free set variable `{}:{}` absent from start",
                    var.name,
                    var.sort.to_kore_string()
                ),
            ));
        }
    }
}

fn check_duplicate_finals(
    parsed_finals: &[(usize, Pattern)],
    location: &str,
    report: &mut CoherenceReport,
) {
    let mut seen_digests = BTreeMap::new();
    let mut seen_kasts: Vec<(usize, kayo_kore::KastTerm)> = Vec::new();
    for (idx, pat) in parsed_finals {
        let fin_loc = format!("{location}.finals[{idx}]");
        let digest = digest_pattern_alpha_invariant(pat);
        if let Some(&first_idx) = seen_digests.get(&digest) {
            report.push(CoherenceViolation::new(
                CoherenceRule::FinalsNonCanonicalOrDuplicate,
                &fin_loc,
                format!("final {idx} duplicates final {first_idx} (alpha-equivalent AST)"),
            ));
            continue;
        }
        seen_digests.insert(digest, *idx);
        if let Ok(kast) = pattern_to_kast(pat) {
            if let Some((first_idx, _)) = seen_kasts
                .iter()
                .find(|(_, prev)| kast_first_difference(prev, &kast).is_none())
            {
                report.push(CoherenceViolation::new(
                    CoherenceRule::FinalsNonCanonicalOrDuplicate,
                    &fin_loc,
                    format!("final {idx} duplicates final {first_idx} (identical KAST)"),
                ));
            } else {
                seen_kasts.push((*idx, kast));
            }
        }
    }
}

/// Validates a list of `finals` patterns against `start_kore` and `definition`/`module_name`.
///
/// Checks:
/// 1. `start_kore` and every final parse cleanly as KORE patterns.
/// 2. Every final satisfies conditioned-final shape at the inferred start sort (or via
///    `end_shape_violation_kore` fallback when the start sort cannot be inferred).
/// 3. No final introduces a free variable absent from `start_kore`.
/// 4. No two finals are duplicates modulo canonical KAST / alpha-invariant AST equality.
#[must_use]
pub fn check_finals_coherence(
    definition: &Definition,
    module_name: &str,
    start_kore: &str,
    finals: &[String],
    location: &str,
) -> CoherenceReport {
    let mut report = CoherenceReport::default();
    let start_pat = match parse_pattern(start_kore) {
        Ok(p) => p,
        Err(err) => {
            report.push(CoherenceViolation::new(
                CoherenceRule::KoreParseError,
                format!("{location}.start"),
                format!("failed to parse start pattern: {err}"),
            ));
            return report;
        }
    };
    let start_free = free_variables(&start_pat);
    let start_elem_free: BTreeSet<&Variable> = start_free.element_vars.iter().collect();
    let start_set_free: BTreeSet<&Variable> = start_free.set_vars.iter().collect();

    let sigs = collect_module_symbol_sorts(definition, module_name);
    let start_sort = infer_pattern_sort_with_sigs(&sigs, &start_pat);

    let mut parsed_finals: Vec<(usize, Pattern)> = Vec::with_capacity(finals.len());
    for (idx, text) in finals.iter().enumerate() {
        match parse_pattern(text) {
            Ok(pat) => parsed_finals.push((idx, pat)),
            Err(err) => {
                report.push(CoherenceViolation::new(
                    CoherenceRule::FinalsShapeViolation,
                    format!("{location}.finals[{idx}]"),
                    format!("failed to parse final pattern: {err}"),
                ));
            }
        }
    }

    for (idx, pat) in &parsed_finals {
        check_single_final_shape_and_vars(
            pat,
            &format!("{location}.finals[{idx}]"),
            start_sort.as_ref(),
            &sigs,
            &start_elem_free,
            &start_set_free,
            &mut report,
        );
    }
    check_duplicate_finals(&parsed_finals, location, &mut report);

    report
}

// =============================================================================
// 5. Counted-symbol / stated-fact openness coherence
// =============================================================================

fn has_attr(attrs: &Attributes, name: &str) -> bool {
    attrs.find_by_symbol(name).is_some()
}

fn strip_forall(mut pattern: &Pattern) -> &Pattern {
    while let Pattern::Forall { body, .. } = pattern {
        pattern = body;
    }
    pattern
}

fn pattern_head(root: &Pattern) -> Option<&str> {
    let mut stack = vec![root];
    while let Some(pattern) = stack.pop() {
        match pattern {
            Pattern::Application { symbol, .. }
            | Pattern::LeftAssoc { symbol, .. }
            | Pattern::RightAssoc { symbol, .. } => return Some(symbol.as_str()),
            Pattern::And { args, .. } => {
                if let Some(app) = args.iter().find(|q| {
                    matches!(
                        q,
                        Pattern::Application { .. }
                            | Pattern::LeftAssoc { .. }
                            | Pattern::RightAssoc { .. }
                    )
                }) {
                    stack.push(app);
                } else {
                    for child in args.iter().rev() {
                        stack.push(child);
                    }
                }
            }
            Pattern::Exists { body, .. }
            | Pattern::Forall { body, .. }
            | Pattern::Mu { body, .. }
            | Pattern::Nu { body, .. } => {
                stack.push(body);
            }
            _ => {}
        }
    }
    None
}

fn rewrite_left_head(axiom: &Pattern) -> Option<&str> {
    match strip_forall(axiom) {
        Pattern::Rewrites { left, .. } => pattern_head(left),
        _ => None,
    }
}

fn rewrite_right(axiom: &Pattern) -> Option<&Pattern> {
    match strip_forall(axiom) {
        Pattern::Rewrites { right, .. } => Some(right),
        _ => None,
    }
}

fn applied_symbols(pattern: &Pattern) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let _ = visit_pattern(pattern, &mut |node| {
        match node {
            Pattern::Application { symbol, .. }
            | Pattern::LeftAssoc { symbol, .. }
            | Pattern::RightAssoc { symbol, .. } => {
                out.insert(symbol.as_str().to_owned());
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
    out
}

fn is_var_free_in_pattern(target: &Variable, pattern: &Pattern) -> bool {
    let mut work = vec![pattern];
    let mut children = Vec::new();
    while let Some(node) = work.pop() {
        match node {
            Pattern::ElementVariable { name, sort } => {
                if target.kind == VariableKind::Element
                    && name == &target.name
                    && sort == &target.sort
                {
                    return true;
                }
            }
            Pattern::SetVariable { name, sort } => {
                if target.kind == VariableKind::Set
                    && name == &target.name
                    && sort == &target.sort
                {
                    return true;
                }
            }
            Pattern::Exists { variable, body, .. }
            | Pattern::Forall { variable, body, .. }
            | Pattern::Mu { variable, body }
            | Pattern::Nu { variable, body } => {
                if variable.kind == target.kind
                    && variable.name == target.name
                    && variable.sort == target.sort
                {
                    continue;
                }
                work.push(body);
            }
            _ => {
                children.clear();
                push_pattern_children(node, &mut children);
                work.extend(children.iter().copied());
            }
        }
    }
    false
}

fn is_binder_pattern(pattern: &Pattern) -> bool {
    matches!(
        pattern,
        Pattern::Exists { .. }
            | Pattern::Forall { .. }
            | Pattern::Mu { .. }
            | Pattern::Nu { .. }
    )
}

fn dedup_normread_operands(items: Vec<Pattern>) -> Vec<Pattern> {
    let mut deduped: Vec<Pattern> = Vec::with_capacity(items.len());
    let mut binder_digests: Vec<Option<kayo_kore::ContentDigest>> = Vec::with_capacity(items.len());
    for item in items {
        let is_binder = is_binder_pattern(&item);
        let digest = is_binder.then(|| digest_pattern_alpha_invariant(&item));
        let duplicate = deduped.iter().zip(&binder_digests).any(|(prev, prev_dig)| {
            prev == &item || (is_binder && digest.is_some() && *prev_dig == digest)
        });
        if !duplicate {
            deduped.push(item);
            binder_digests.push(digest);
        }
    }
    deduped
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive AST variant reconstruction for bottom-up pattern normalization"
)]
fn rebuild_pattern_with_children(node: &Pattern, children: Vec<Pattern>) -> Pattern {
    let mut iter = children.into_iter();
    let mut next_child = || {
        iter.next()
            .unwrap_or_else(|| Pattern::StringLiteral(String::new()))
    };
    match node {
        Pattern::ElementVariable { .. }
        | Pattern::SetVariable { .. }
        | Pattern::StringLiteral(_)
        | Pattern::DomainValue { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. } => node.clone(),
        Pattern::Application {
            symbol, sort_args, ..
        } => Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: iter.collect::<Vec<_>>().into_boxed_slice(),
        },
        Pattern::LeftAssoc {
            symbol, sort_args, ..
        } => Pattern::LeftAssoc {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: iter.collect::<Vec<_>>().into_boxed_slice(),
        },
        Pattern::RightAssoc {
            symbol, sort_args, ..
        } => Pattern::RightAssoc {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: iter.collect::<Vec<_>>().into_boxed_slice(),
        },
        Pattern::And { sort, .. } => Pattern::And {
            sort: sort.clone(),
            args: iter.collect::<Vec<_>>().into_boxed_slice(),
        },
        Pattern::Or { sort, .. } => Pattern::Or {
            sort: sort.clone(),
            args: iter.collect::<Vec<_>>().into_boxed_slice(),
        },
        Pattern::Not { sort, .. } => Pattern::Not {
            sort: sort.clone(),
            arg: Box::new(next_child()),
        },
        Pattern::Implies { sort, .. } => Pattern::Implies {
            sort: sort.clone(),
            left: Box::new(next_child()),
            right: Box::new(next_child()),
        },
        Pattern::Iff { sort, .. } => Pattern::Iff {
            sort: sort.clone(),
            left: Box::new(next_child()),
            right: Box::new(next_child()),
        },
        Pattern::Exists { sort, variable, .. } => Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(next_child()),
        },
        Pattern::Forall { sort, variable, .. } => Pattern::Forall {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(next_child()),
        },
        Pattern::Mu { variable, .. } => Pattern::Mu {
            variable: variable.clone(),
            body: Box::new(next_child()),
        },
        Pattern::Nu { variable, .. } => Pattern::Nu {
            variable: variable.clone(),
            body: Box::new(next_child()),
        },
        Pattern::Ceil {
            operand_sort,
            result_sort,
            ..
        } => Pattern::Ceil {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(next_child()),
        },
        Pattern::Floor {
            operand_sort,
            result_sort,
            ..
        } => Pattern::Floor {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(next_child()),
        },
        Pattern::Equals {
            operand_sort,
            result_sort,
            ..
        } => Pattern::Equals {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(next_child()),
            right: Box::new(next_child()),
        },
        Pattern::In {
            operand_sort,
            result_sort,
            ..
        } => Pattern::In {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(next_child()),
            right: Box::new(next_child()),
        },
        Pattern::Next { sort, .. } => Pattern::Next {
            sort: sort.clone(),
            arg: Box::new(next_child()),
        },
        Pattern::Rewrites { sort, .. } => Pattern::Rewrites {
            sort: sort.clone(),
            left: Box::new(next_child()),
            right: Box::new(next_child()),
        },
    }
}

/// Normalizes idempotent `\and`/`\or` (including alpha-equivalent binder copies), unit/zero laws
/// (`\or(S, \bottom)` -> `S`, `\and(S, \top)` -> `S`, `\not(\top)` -> `\bottom`, `\not(\bottom)`
/// -> `\top`, unkeyed `\implies(\top, Q)` -> `Q`), and vacuous element-variable `\exists` binders,
/// matching `kore.k`'s `NORMREAD-IDEM` and `UNITS` rules before stated-fact recognition.
#[expect(
    clippy::too_many_lines,
    reason = "cohesive iterative NORMREAD-IDEM and UNITS normalization across connectives and binders"
)]
fn normalize_pattern_normread_idem(pattern: &Pattern) -> Pattern {
    let mut stack: Vec<(&Pattern, Vec<Pattern>, usize)> = Vec::new();
    let mut children_buf = Vec::new();
    push_pattern_children(pattern, &mut children_buf);
    stack.push((pattern, Vec::with_capacity(children_buf.len()), 0));

    while let Some((node, _, next_idx)) = stack.last() {
        children_buf.clear();
        push_pattern_children(node, &mut children_buf);
        if *next_idx < children_buf.len() {
            let child = children_buf[*next_idx];
            if let Some(top) = stack.last_mut() {
                top.2 += 1;
            }
            let mut grand = Vec::new();
            push_pattern_children(child, &mut grand);
            stack.push((child, Vec::with_capacity(grand.len()), 0));
            continue;
        }
        let Some((node, children, _)) = stack.pop() else {
            break;
        };
        let result = match node {
            Pattern::Exists { sort, variable, .. } => {
                let body = children.into_iter().next().unwrap_or_else(|| Pattern::Top {
                    sort: sort.clone(),
                });
                if variable.kind == VariableKind::Element && !is_var_free_in_pattern(variable, &body)
                {
                    body
                } else {
                    Pattern::Exists {
                        sort: sort.clone(),
                        variable: variable.clone(),
                        body: Box::new(body),
                    }
                }
            }
            Pattern::And { sort, .. } => {
                let mut flat = Vec::with_capacity(children.len());
                for mut child in children {
                    if let Pattern::And {
                        sort: inner_sort,
                        args: inner_args,
                    } = &mut child
                        && inner_sort == sort
                        && !inner_args.is_empty()
                    {
                        let taken = std::mem::replace(inner_args, Box::new([]));
                        flat.extend(Vec::from(taken));
                    } else {
                        flat.push(child);
                    }
                }
                if flat
                    .iter()
                    .any(|op| matches!(op, Pattern::Bottom { sort: s } if s == sort))
                {
                    Pattern::Bottom { sort: sort.clone() }
                } else {
                    let without_tops: Vec<Pattern> = flat
                        .into_iter()
                        .filter(|op| !matches!(op, Pattern::Top { sort: s } if s == sort))
                        .collect();
                    let mut deduped = dedup_normread_operands(without_tops);
                    match deduped.len() {
                        0 => Pattern::Top { sort: sort.clone() },
                        1 => deduped.remove(0),
                        _ => Pattern::And {
                            sort: sort.clone(),
                            args: deduped.into_boxed_slice(),
                        },
                    }
                }
            }
            Pattern::Or { sort, .. } => {
                let mut flat = Vec::with_capacity(children.len());
                for mut child in children {
                    if let Pattern::Or {
                        sort: inner_sort,
                        args: inner_args,
                    } = &mut child
                        && inner_sort == sort
                        && !inner_args.is_empty()
                    {
                        let taken = std::mem::replace(inner_args, Box::new([]));
                        flat.extend(Vec::from(taken));
                    } else {
                        flat.push(child);
                    }
                }
                if flat
                    .iter()
                    .any(|op| matches!(op, Pattern::Top { sort: s } if s == sort))
                {
                    Pattern::Top { sort: sort.clone() }
                } else {
                    let without_bottoms: Vec<Pattern> = flat
                        .into_iter()
                        .filter(|op| !matches!(op, Pattern::Bottom { sort: s } if s == sort))
                        .collect();
                    let mut deduped = dedup_normread_operands(without_bottoms);
                    match deduped.len() {
                        0 => Pattern::Bottom { sort: sort.clone() },
                        1 => deduped.remove(0),
                        _ => Pattern::Or {
                            sort: sort.clone(),
                            args: deduped.into_boxed_slice(),
                        },
                    }
                }
            }
            Pattern::Not { sort, .. } => {
                let arg = children.into_iter().next().unwrap_or_else(|| Pattern::Top {
                    sort: sort.clone(),
                });
                match &arg {
                    Pattern::Top { sort: s } if s == sort => Pattern::Bottom { sort: sort.clone() },
                    Pattern::Bottom { sort: s } if s == sort => Pattern::Top { sort: sort.clone() },
                    _ => Pattern::Not {
                        sort: sort.clone(),
                        arg: Box::new(arg),
                    },
                }
            }
            Pattern::Implies { sort, .. } => {
                let mut iter = children.into_iter();
                let left = iter.next().unwrap_or_else(|| Pattern::Top {
                    sort: sort.clone(),
                });
                let right = iter.next().unwrap_or_else(|| Pattern::Top {
                    sort: sort.clone(),
                });
                let keyed = matches!(
                    right,
                    Pattern::Equals { .. } | Pattern::Rewrites { .. } | Pattern::Implies { .. }
                );
                if !keyed && matches!(&left, Pattern::Top { sort: s } if s == sort) {
                    right
                } else if !keyed && matches!(&left, Pattern::Bottom { sort: s } if s == sort) {
                    Pattern::Top { sort: sort.clone() }
                } else {
                    Pattern::Implies {
                        sort: sort.clone(),
                        left: Box::new(left),
                        right: Box::new(right),
                    }
                }
            }
            _ => rebuild_pattern_with_children(node, children),
        };
        if let Some(parent) = stack.last_mut() {
            parent.1.push(result);
        } else {
            return result;
        }
    }
    pattern.clone()
}

fn normalize_definition_for_stated_facts(definition: &Definition) -> Cow<'_, Definition> {
    let mut normalized_modules: Option<Vec<Module>> = None;
    for (mod_idx, module) in definition.modules.iter().enumerate() {
        for (sent_idx, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let norm = normalize_pattern_normread_idem(pattern);
            if &norm == pattern.as_ref() {
                continue;
            }
            let modules = normalized_modules.get_or_insert_with(|| definition.modules.clone());
            if let Sentence::Axiom {
                pattern: slot, ..
            } = &mut modules[mod_idx].sentences[sent_idx]
            {
                **slot = norm;
            }
        }
    }
    match normalized_modules {
        Some(modules) => Cow::Owned(Definition {
            attributes: definition.attributes.clone(),
            modules,
        }),
        None => Cow::Borrowed(definition),
    }
}

fn one_value_written(definition: &Definition) -> BTreeSet<String> {
    let normalized = normalize_definition_for_stated_facts(definition);
    let mut out = BTreeSet::new();
    for axiom in stated_fact_axioms(normalized.as_ref(), None) {
        if let Some(StatedFact::OneValue { symbol }) = axiom.fact {
            out.insert(symbol);
        }
    }
    out
}

fn iter_symbol_decls(
    definition: &Definition,
) -> impl Iterator<Item = (&str, &Sort, &Attributes, bool)> {
    definition
        .modules
        .iter()
        .flat_map(|m| m.sentences.iter())
        .filter_map(|s| match s {
            Sentence::SymbolDecl {
                symbol,
                result_sort,
                attributes,
                ..
            } => Some((symbol.as_str(), result_sort, attributes, false)),
            Sentence::HookedSymbolDecl {
                symbol,
                result_sort,
                attributes,
                ..
            } => Some((symbol.as_str(), result_sort, attributes, true)),
            _ => None,
        })
}

fn counted_symbols(
    definition: &Definition,
    fixed: &BTreeSet<String>,
    policy: &CoherencePolicy,
) -> BTreeMap<String, Vec<String>> {
    let mut units = BTreeSet::new();
    for (_, _, attrs, _) in iter_symbol_decls(definition) {
        for attr in attrs {
            if let Pattern::Application { symbol, args, .. } = attr
                && symbol.as_str() == "unit"
            {
                for arg in args {
                    if let Pattern::Application { symbol: unit_sym, .. } = arg {
                        units.insert(unit_sym.as_str().to_owned());
                    }
                }
            }
        }
    }

    let mut out = BTreeMap::new();
    for (name, result_sort, attrs, hooked) in iter_symbol_decls(definition) {
        let at_k = matches!(result_sort, Sort::Actual { name, .. } if name.as_str() == "SortK");
        let selected = !hooked
            && !at_k
            && !EXCLUDED_COUNTED_ATTRS.iter().any(|a| has_attr(attrs, a));
        let bridged = at_k && has_attr(attrs, "constructor") && !has_attr(attrs, "function");
        if (!selected && !bridged) || units.contains(name) || fixed.contains(name) {
            continue;
        }
        let mut ids = Vec::new();
        if let Some(id) = &policy.ctor_functional_id {
            ids.push(id.clone());
        }
        if has_attr(attrs, "functional")
            && let Some(id) = &policy.functional_attr_id
        {
            ids.push(id.clone());
        }
        if has_attr(attrs, "injective")
            && let Some(id) = &policy.injective_attr_id
        {
            ids.push(id.clone());
        }
        ids.sort();
        ids.dedup();
        if !ids.is_empty() {
            out.insert(name.to_owned(), ids);
        }
    }
    out
}

fn comparing_functions(definition: &Definition) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (name, _, attrs, hooked) in iter_symbol_decls(definition) {
        if let Some(hook) = attrs.string_arg("hook") {
            if COMPARING_HOOK_PREFIXES.iter().any(|p| hook.starts_with(p))
                || COMPARING_HOOK_EXACT.contains(&hook)
            {
                out.insert(name.to_owned());
            }
        } else if !hooked && has_attr(attrs, "function") {
            out.insert(name.to_owned());
        }
    }
    out
}

fn direct_counted(
    root: &Pattern,
    counted: &BTreeMap<String, Vec<String>>,
    passes: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut stack = vec![root];
    while let Some(p) = stack.pop() {
        match p {
            Pattern::Application { symbol, args, .. }
            | Pattern::LeftAssoc { symbol, args, .. }
            | Pattern::RightAssoc { symbol, args, .. } => {
                if counted.contains_key(symbol.as_str()) {
                    out.insert(symbol.as_str().to_owned());
                } else if !passes.contains(symbol.as_str()) {
                    continue;
                }
                for child in args.iter().rev() {
                    stack.push(child);
                }
            }
            Pattern::And { args, .. } | Pattern::Or { args, .. } => {
                for child in args.iter().rev() {
                    stack.push(child);
                }
            }
            Pattern::Exists { body, .. }
            | Pattern::Forall { body, .. }
            | Pattern::Mu { body, .. }
            | Pattern::Nu { body, .. } => {
                stack.push(body);
            }
            _ => {}
        }
    }
}

struct CountedOccurrence<'a> {
    name: &'a str,
    count: usize,
    readers: BTreeSet<&'a str>,
}

fn collect_counted_occurrences<'a>(
    root: &'a Pattern,
    counted: &BTreeMap<String, Vec<String>>,
    functions: &BTreeSet<String>,
) -> HashMap<&'a Pattern, CountedOccurrence<'a>> {
    enum Step<'a> {
        Enter(&'a Pattern),
        PopReader,
    }
    let mut out: HashMap<&'a Pattern, CountedOccurrence<'a>> = HashMap::new();
    let mut above: Vec<&'a str> = Vec::new();
    let mut stack = vec![Step::Enter(root)];
    let mut children = Vec::new();

    while let Some(step) = stack.pop() {
        match step {
            Step::PopReader => {
                let _ = above.pop();
            }
            Step::Enter(node) => {
                let head = match node {
                    Pattern::Application { symbol, .. }
                    | Pattern::LeftAssoc { symbol, .. }
                    | Pattern::RightAssoc { symbol, .. } => Some(symbol.as_str()),
                    _ => None,
                };
                if let Some(h) = head
                    && counted.contains_key(h)
                {
                    let entry = out.entry(node).or_insert_with(|| CountedOccurrence {
                        name: h,
                        count: 0,
                        readers: BTreeSet::new(),
                    });
                    entry.count += 1;
                    for &f in &above {
                        entry.readers.insert(f);
                    }
                }
                let pushed_reader = if let Some(h) = head
                    && functions.contains(h)
                {
                    above.push(h);
                    stack.push(Step::PopReader);
                    true
                } else {
                    false
                };
                let _ = pushed_reader;
                children.clear();
                push_pattern_children(node, &mut children);
                for &child in children.iter().rev() {
                    stack.push(Step::Enter(child));
                }
            }
        }
    }
    out
}

fn push_pattern_children<'a>(node: &'a Pattern, out: &mut Vec<&'a Pattern>) {
    match node {
        Pattern::ElementVariable { .. }
        | Pattern::SetVariable { .. }
        | Pattern::StringLiteral(_)
        | Pattern::DomainValue { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. } => {}
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => out.extend(args.iter()),
        Pattern::Not { arg, .. }
        | Pattern::Ceil { arg, .. }
        | Pattern::Floor { arg, .. }
        | Pattern::Next { arg, .. } => out.push(arg),
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => out.push(body),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            out.push(left);
            out.push(right);
        }
    }
}

fn counted_repeated_under_function(
    start: &Pattern,
    counted: &BTreeMap<String, Vec<String>>,
    functions: &BTreeSet<String>,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut terms = BTreeSet::new();
    let mut readers = BTreeSet::new();
    let parts: &[Pattern] = match start {
        Pattern::Application { symbol, args, .. } if !functions.contains(symbol.as_str()) => args,
        _ => std::slice::from_ref(start),
    };
    for part in parts {
        let occs = collect_counted_occurrences(part, counted, functions);
        for occ in occs.values() {
            if occ.count < 2 || occ.readers.is_empty() {
                continue;
            }
            terms.insert(occ.name.to_owned());
            for &r in &occ.readers {
                readers.insert(r.to_owned());
            }
        }
    }
    (terms, readers)
}

struct AxiomRef<'a> {
    sort_vars: &'a [Identifier],
    pattern: &'a Pattern,
}

fn parse_count_releases(
    axioms: &[AxiomRef<'_>],
    records: Option<&toml::Value>,
) -> (BTreeSet<usize>, Option<String>) {
    let mut idx_set = BTreeSet::new();
    let Some(records_val) = records else {
        return (idx_set, None);
    };
    let Some(arr) = records_val.as_array() else {
        return (
            idx_set,
            Some("`count_release` must be written as `[[count_release]]` records".to_owned()),
        );
    };
    if arr.is_empty() {
        return (
            idx_set,
            Some("`count_release` must be a non-empty array of records".to_owned()),
        );
    }
    for (i, r_val) in arr.iter().enumerate() {
        let Some(tbl) = r_val.as_table() else {
            return (idx_set, Some(format!("count_release[{i}] is not a table")));
        };
        let keys: Vec<&str> = tbl.keys().map(String::as_str).collect();
        if keys != ["reason", "rule"] {
            return (
                idx_set,
                Some(format!(
                    "count_release[{i}] has keys {keys:?}; expected exact keys `rule` and `reason`"
                )),
            );
        }
        let Some(reason) = tbl.get("reason").and_then(toml::Value::as_str) else {
            return (
                idx_set,
                Some(format!("count_release[{i}].reason must be a non-blank string")),
            );
        };
        if reason.trim().is_empty() {
            return (
                idx_set,
                Some(format!("count_release[{i}].reason is empty")),
            );
        }
        let Some(rule_str) = tbl.get("rule").and_then(toml::Value::as_str) else {
            return (
                idx_set,
                Some(format!("count_release[{i}].rule is not a string")),
            );
        };
        let parsed_rule = match parse_pattern(rule_str) {
            Ok(p) => p,
            Err(err) => {
                return (
                    idx_set,
                    Some(format!("count_release[{i}].rule does not parse: {err}")),
                );
            }
        };
        let want = strip_forall(&parsed_rule);
        let hits: Vec<usize> = axioms
            .iter()
            .enumerate()
            .filter(|(_, ax)| {
                rewrite_right(ax.pattern).is_some() && strip_forall(ax.pattern) == want
            })
            .map(|(j, _)| j)
            .collect();
        if hits.len() != 1 {
            return (
                idx_set,
                Some(format!(
                    "count_release[{i}].rule matches {} rewrite axioms of the text, expected 1",
                    hits.len()
                )),
            );
        }
        if !idx_set.insert(hits[0]) {
            return (
                idx_set,
                Some(format!(
                    "count_release[{i}] names a rule already named by another record"
                )),
            );
        }
    }
    (idx_set, None)
}

fn rule1b_reachable(
    start_pat: &Pattern,
    axioms: &[AxiomRef<'_>],
    counted: &BTreeMap<String, Vec<String>>,
    passes: &BTreeSet<String>,
    skip: &BTreeSet<usize>,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut reach: BTreeSet<&str> = BTreeSet::new();
    if let Some(sh) = pattern_head(start_pat) {
        reach.insert(sh);
    }
    let mut grew = true;
    while grew {
        grew = false;
        for (j, ax) in axioms.iter().enumerate() {
            if skip.contains(&j) {
                continue;
            }
            let (Some(lh), Some(rhs)) = (rewrite_left_head(ax.pattern), rewrite_right(ax.pattern))
            else {
                continue;
            };
            if !reach.contains(lh) {
                continue;
            }
            if let Some(rh) = pattern_head(rhs)
                && reach.insert(rh)
            {
                grew = true;
            }
        }
    }

    let mut terms = BTreeSet::new();
    for (j, ax) in axioms.iter().enumerate() {
        if skip.contains(&j) {
            continue;
        }
        let (Some(lh), Some(rhs)) = (rewrite_left_head(ax.pattern), rewrite_right(ax.pattern))
        else {
            continue;
        };
        if !reach.contains(lh) {
            continue;
        }
        direct_counted(rhs, counted, passes, &mut terms);
    }
    let mut ids = BTreeSet::new();
    for name in &terms {
        if let Some(sym_ids) = counted.get(name) {
            ids.extend(sym_ids.iter().cloned());
        }
    }
    (terms, ids)
}

/// Evaluates counted-symbol / stated-fact openness rules for a single control.
///
/// # Errors
/// Returns a [`CoherenceViolation`] if the TOML or a required KORE pattern fails to parse.
pub fn evaluate_control_openness(
    control_id: &str,
    definition: &Definition,
    start_kore: &str,
    end_toml: &str,
    policy: &CoherencePolicy,
) -> Result<OpennessVerdict, CoherenceViolation> {
    let doc_value: toml::Value = toml::from_str(end_toml).map_err(|err| {
        CoherenceViolation::new(
            CoherenceRule::InvalidTomlDocument,
            "end.toml",
            format!("failed to parse TOML: {err}"),
        )
    })?;
    let Some(doc) = doc_value.as_table() else {
        return Err(CoherenceViolation::new(
            CoherenceRule::InvalidTomlDocument,
            "end.toml",
            "document root must be a TOML table",
        ));
    };
    evaluate_control_openness_table(control_id, definition, start_kore, doc, policy)
}

struct OpennessDefInfo<'a> {
    counted: BTreeMap<String, Vec<String>>,
    passes: BTreeSet<String>,
    functional_injections: BTreeSet<String>,
    functions: BTreeSet<String>,
    axioms: Vec<AxiomRef<'a>>,
    written: BTreeSet<String>,
}

fn build_openness_def_info<'a>(
    definition: &'a Definition,
    policy: &CoherencePolicy,
) -> OpennessDefInfo<'a> {
    let fixed = if policy.written_fixes {
        one_value_written(definition)
    } else {
        BTreeSet::new()
    };
    let counted = counted_symbols(definition, &fixed, policy);
    let all_unfixed_counted = counted_symbols(definition, &BTreeSet::new(), policy);

    let mut passes = BTreeSet::new();
    let mut functional_injections = BTreeSet::new();
    for (name, _, attrs, _) in iter_symbol_decls(definition) {
        let hook = attrs.string_arg("hook");
        if has_attr(attrs, "sortInjection")
            && has_attr(attrs, "functional")
            && !fixed.contains(name)
        {
            functional_injections.insert(name.to_owned());
        }
        if has_attr(attrs, "sortInjection")
            || hook.is_some_and(|h| COLLECTION_HOOK_PREFIXES.iter().any(|p| h.starts_with(p)))
        {
            passes.insert(name.to_owned());
        }
    }
    for name in all_unfixed_counted.keys() {
        if !counted.contains_key(name) {
            passes.insert(name.clone());
        }
    }

    let functions = comparing_functions(definition);
    let axioms: Vec<AxiomRef<'a>> = definition
        .modules
        .iter()
        .flat_map(|m| m.sentences.iter())
        .filter_map(|s| match s {
            Sentence::Axiom {
                sort_vars, pattern, ..
            } => Some(AxiomRef {
                sort_vars,
                pattern,
            }),
            _ => None,
        })
        .collect();

    let mut written = BTreeSet::new();
    for ax in &axioms {
        if let Some(rhs) = rewrite_right(ax.pattern) {
            direct_counted(rhs, &counted, &passes, &mut written);
        }
    }

    OpennessDefInfo {
        counted,
        passes,
        functional_injections,
        functions,
        axioms,
        written,
    }
}

struct ExtractedControlEnds {
    strict_form: String,
    named: Vec<String>,
    finals: Vec<Pattern>,
    default_finals_empty: bool,
    exact_beside: bool,
}

fn extract_control_ends_for_openness(
    doc: &toml::map::Map<String, toml::Value>,
) -> Result<ExtractedControlEnds, CoherenceViolation> {
    let strict_table = doc
        .get("end")
        .and_then(toml::Value::as_array)
        .and_then(|arr| {
            arr.iter().filter_map(toml::Value::as_table).find(|t| {
                t.get("readings")
                    .and_then(toml::Value::as_array)
                    .is_none_or(Vec::is_empty)
            })
        });
    let strict_form = strict_table
        .and_then(|t| {
            END_VARIANT_KEYS
                .iter()
                .find(|k| t.contains_key(**k))
                .copied()
        })
        .unwrap_or("none")
        .to_owned();
    let named: Vec<String> = if strict_form == "open" {
        match strict_table.and_then(|t| t.get("open")) {
            Some(toml::Value::String(s)) => vec![s.clone()],
            Some(toml::Value::Array(arr)) => arr
                .iter()
                .filter_map(toml::Value::as_str)
                .map(str::to_owned)
                .collect(),
            _ => Vec::new(),
        }
    } else {
        Vec::new()
    };

    let default_end_table = doc.get("default_end").and_then(toml::Value::as_table);
    let default_finals_raw = default_end_table
        .and_then(|t| t.get("finals"))
        .and_then(toml::Value::as_array);
    let strict_finals_raw = strict_table
        .and_then(|t| t.get("finals"))
        .and_then(toml::Value::as_array);

    let mut finals = Vec::new();
    if let Some(arr) = default_finals_raw.or(strict_finals_raw) {
        for (idx, item) in arr.iter().enumerate() {
            if let Some(s) = item.as_str() {
                let pat = parse_pattern(s).map_err(|err| {
                    CoherenceViolation::new(
                        CoherenceRule::FinalsShapeViolation,
                        format!("finals[{idx}]"),
                        format!("failed to parse final pattern during openness check: {err}"),
                    )
                })?;
                finals.push(pat);
            }
        }
    }

    Ok(ExtractedControlEnds {
        exact_beside: strict_form == "finals" && default_end_table.is_some(),
        strict_form,
        named,
        finals,
        default_finals_empty: default_finals_raw.is_some_and(Vec::is_empty),
    })
}

fn check_release_postconditions(
    info: &OpennessDefInfo<'_>,
    start_pat: &Pattern,
    ends: &ExtractedControlEnds,
    release_idx: &BTreeSet<usize>,
    released_ids: &BTreeSet<String>,
    auto_released: bool,
) -> Option<String> {
    if release_idx.is_empty() {
        return None;
    }
    let mut released_writes = BTreeSet::new();
    for &j in release_idx {
        if let Some(rhs) = rewrite_right(info.axioms[j].pattern) {
            direct_counted(rhs, &info.counted, &info.passes, &mut released_writes);
        }
    }
    let mut applied_in_default = BTreeSet::new();
    for f in &ends.finals {
        if f == start_pat {
            continue;
        }
        for sym in applied_symbols(f) {
            if released_writes.contains(&sym) {
                applied_in_default.insert(sym);
            }
        }
    }
    if ends.strict_form != "open" {
        Some(format!(
            "count_release at strict `{}` end, which reachable-rule analysis does not read",
            ends.strict_form
        ))
    } else if auto_released {
        Some("count_release beside automatic single-rule empty-finals release".to_owned())
    } else if !applied_in_default.is_empty() {
        let syms: Vec<&str> = applied_in_default.iter().map(String::as_str).collect();
        Some(format!(
            "a default final holds {}, which the released rule writes",
            syms.join(", ")
        ))
    } else if released_ids.is_empty() {
        Some("the release frees no required open ID".to_owned())
    } else {
        None
    }
}

fn count_ids_for_policy(info: &OpennessDefInfo<'_>, policy: &CoherencePolicy) -> Vec<String> {
    let injection_may_need_value = !info.functional_injections.is_empty()
        && info.axioms.iter().any(|ax| {
            rewrite_right(ax.pattern).is_some_and(|rhs| {
                applied_symbols(rhs)
                    .iter()
                    .any(|sym| info.functional_injections.contains(sym))
            })
        });
    let mut count_ids = Vec::new();
    if let Some(id) = &policy.ctor_functional_id {
        count_ids.push(id.clone());
    }
    if let Some(id) = &policy.injective_attr_id {
        count_ids.push(id.clone());
    }
    if !injection_may_need_value
        && let Some(id) = &policy.functional_attr_id
    {
        count_ids.push(id.clone());
    }
    count_ids
}

#[derive(Default)]
struct OpennessAccum {
    required: BTreeSet<String>,
    terms: BTreeSet<String>,
    reached_only: BTreeSet<String>,
    released_ids: BTreeSet<String>,
    readers: Vec<String>,
}

fn evaluate_stepped_openness(
    info: &OpennessDefInfo<'_>,
    start_pat: &Pattern,
    ends: &ExtractedControlEnds,
    release_idx: &BTreeSet<usize>,
    auto_released: bool,
    acc: &mut OpennessAccum,
) {
    for f in &ends.finals {
        if f == start_pat {
            continue;
        }
        for name in applied_symbols(f) {
            if !info.written.contains(&name) {
                continue;
            }
            acc.terms.insert(name.clone());
            if let Some(ids) = info.counted.get(&name) {
                acc.required.extend(ids.iter().cloned());
            }
        }
    }
    if ends.strict_form == "open" && !auto_released {
        let unreleased_ids = if release_idx.is_empty() {
            BTreeSet::new()
        } else {
            rule1b_reachable(
                start_pat,
                &info.axioms,
                &info.counted,
                &info.passes,
                &BTreeSet::new(),
            )
            .1
        };
        let (got_terms, got_ids) =
            rule1b_reachable(start_pat, &info.axioms, &info.counted, &info.passes, release_idx);
        for name in got_terms {
            if !acc.terms.contains(&name) {
                acc.reached_only.insert(name.clone());
            }
            acc.terms.insert(name);
        }
        acc.required.extend(got_ids);
        for id in unreleased_ids {
            if !acc.required.contains(&id) {
                acc.released_ids.insert(id);
            }
        }
    }
}

fn skipped_refused_verdict(
    control_id: &str,
    strict_form: String,
    policy: &CoherencePolicy,
    err: &str,
) -> OpennessVerdict {
    OpennessVerdict {
        control_id: control_id.to_owned(),
        kind: OpennessKind::None,
        strict_form,
        required: Vec::new(),
        named: Vec::new(),
        missing: Vec::new(),
        terms: Vec::new(),
        reached_only: Vec::new(),
        surplus: Vec::new(),
        readers: Vec::new(),
        exact_beside: false,
        released: Vec::new(),
        release_fault: None,
        exempt: policy.exempt_controls.get(control_id).cloned(),
        skipped: Some(err.to_owned()),
    }
}

struct OpennessFlags<'a> {
    stepped: bool,
    auto_released: bool,
    count_ids: &'a [String],
    release_fault: Option<String>,
}

fn assemble_openness_verdict(
    control_id: &str,
    ends: ExtractedControlEnds,
    acc: OpennessAccum,
    flags: OpennessFlags<'_>,
    policy: &CoherencePolicy,
) -> OpennessVerdict {
    let req: Vec<String> = acc.required.into_iter().collect();
    let kind = if req.is_empty() {
        OpennessKind::None
    } else if flags.stepped {
        OpennessKind::Count
    } else {
        OpennessKind::Held
    };
    let missing: Vec<String> = if kind == OpennessKind::Count
        || (kind == OpennessKind::Held && policy.naming_parts)
    {
        req.iter()
            .filter(|id| !ends.named.contains(*id))
            .cloned()
            .collect()
    } else {
        Vec::new()
    };
    let mut surplus: Vec<String> = if flags.auto_released {
        ends.named
            .iter()
            .filter(|id| flags.count_ids.contains(*id))
            .cloned()
            .collect()
    } else {
        Vec::new()
    };
    if flags.release_fault.is_none() {
        for id in &ends.named {
            if acc.released_ids.contains(id) && !surplus.contains(id) {
                surplus.push(id.clone());
            }
        }
    }

    OpennessVerdict {
        control_id: control_id.to_owned(),
        kind,
        strict_form: ends.strict_form,
        required: req,
        named: ends.named,
        missing,
        terms: acc.terms.into_iter().collect(),
        reached_only: acc.reached_only.into_iter().collect(),
        surplus,
        readers: acc.readers,
        exact_beside: ends.exact_beside,
        released: acc.released_ids.into_iter().collect(),
        release_fault: flags.release_fault,
        exempt: policy.exempt_controls.get(control_id).cloned(),
        skipped: None,
    }
}

fn evaluate_control_openness_table(
    control_id: &str,
    definition: &Definition,
    start_kore: &str,
    doc: &toml::map::Map<String, toml::Value>,
    policy: &CoherencePolicy,
) -> Result<OpennessVerdict, CoherenceViolation> {
    let info = build_openness_def_info(definition, policy);
    let ends = extract_control_ends_for_openness(doc)?;

    let start_pat = match parse_pattern(start_kore) {
        Ok(p) => p,
        Err(err) => {
            if ends.strict_form == "refused" {
                return Ok(skipped_refused_verdict(
                    control_id,
                    ends.strict_form,
                    policy,
                    &err.to_string(),
                ));
            }
            return Err(CoherenceViolation::new(
                CoherenceRule::KoreParseError,
                "start.kore",
                format!("start pattern failed to parse beside non-refused end: {err}"),
            ));
        }
    };

    let rewrites: Vec<&AxiomRef<'_>> = info
        .axioms
        .iter()
        .filter(|ax| rewrite_right(ax.pattern).is_some())
        .collect();
    let stepped = !rewrites.is_empty();
    let held_as_written = ends.finals.len() == 1 && ends.finals[0] == start_pat;
    let count_ids = count_ids_for_policy(&info, policy);
    let (release_idx, mut release_fault) =
        parse_count_releases(&info.axioms, doc.get("count_release"));

    let auto_released = ends.strict_form == "open"
        && rewrites.len() == 1
        && ends.default_finals_empty
        && policy.applied_rule_blocks_id.as_deref().is_some_and(|blk| {
            ends.named.iter().any(|id| id == blk)
                && ends
                    .named
                    .iter()
                    .all(|id| id == blk || count_ids.iter().any(|c| c == id))
        })
        && rewrites[0].sort_vars.is_empty()
        && rewrite_right(rewrites[0].pattern).is_some_and(|rhs| free_variables(rhs).is_empty());

    let mut acc = OpennessAccum::default();
    if stepped {
        evaluate_stepped_openness(&info, &start_pat, &ends, &release_idx, auto_released, &mut acc);
    } else if !held_as_written {
        let (held_terms, held_readers) =
            counted_repeated_under_function(&start_pat, &info.counted, &info.functions);
        for name in held_terms {
            if let Some(ids) = info.counted.get(&name) {
                acc.required.extend(ids.iter().cloned());
            }
            acc.terms.insert(name);
        }
        acc.readers = held_readers.into_iter().collect();
    }

    if release_fault.is_none() {
        release_fault = check_release_postconditions(
            &info,
            &start_pat,
            &ends,
            &release_idx,
            &acc.released_ids,
            auto_released,
        );
    }

    Ok(assemble_openness_verdict(
        control_id,
        ends,
        acc,
        OpennessFlags {
            stepped,
            auto_released,
            count_ids: &count_ids,
            release_fault,
        },
        policy,
    ))
}

fn verdict_to_report(verdict: &OpennessVerdict, policy: &CoherencePolicy) -> CoherenceReport {
    let mut report = CoherenceReport::default();
    if let Some(fault) = &verdict.release_fault {
        report.push(CoherenceViolation::new(
            CoherenceRule::InvalidCountRelease,
            "count_release",
            fault.clone(),
        ));
    }
    if verdict.exempt.is_some() {
        return report;
    }
    if !verdict.surplus.is_empty() {
        report.push(CoherenceViolation::new(
            CoherenceRule::SurplusReleasedOpenId,
            "end",
            format!(
                "strict open set names released counted-symbol ID(s): {:?}",
                verdict.surplus
            ),
        ));
    }
    match verdict.kind {
        OpennessKind::Count => {
            if !verdict.missing.is_empty() {
                report.push(CoherenceViolation::new(
                    CoherenceRule::MissingCountedOpenId,
                    "end",
                    format!(
                        "strict end is missing counted-symbol open ID(s) {:?} for symbols {:?}",
                        verdict.missing, verdict.terms
                    ),
                ));
            }
        }
        OpennessKind::Held => {
            if policy.naming_parts {
                if !verdict.missing.is_empty() {
                    report.push(CoherenceViolation::new(
                        CoherenceRule::MissingCountedOpenId,
                        "end",
                        format!(
                            "held-start strict end is missing counted-symbol open ID(s) {:?} for symbols {:?}",
                            verdict.missing, verdict.terms
                        ),
                    ));
                }
            } else if verdict.strict_form == "finals" && !verdict.exact_beside {
                report.push(CoherenceViolation::new(
                    CoherenceRule::HeldStartMissingDefaultEnd,
                    "end",
                    format!(
                        "held-start control with repeated counted symbols {:?} beneath {:?} states bare `finals` without `[default_end]`",
                        verdict.terms, verdict.readers
                    ),
                ));
            }
        }
        OpennessKind::None => {}
    }
    report
}

/// Checks counted-symbol / stated-fact openness coherence for a control `end.toml`.
#[must_use]
pub fn check_control_openness(
    control_id: &str,
    definition: &Definition,
    start_kore: &str,
    end_toml: &str,
    policy: &CoherencePolicy,
) -> CoherenceReport {
    match evaluate_control_openness(control_id, definition, start_kore, end_toml, policy) {
        Ok(verdict) => verdict_to_report(&verdict, policy),
        Err(violation) => CoherenceReport {
            violations: vec![violation],
        },
    }
}

fn check_control_openness_table(
    control_id: &str,
    definition: &Definition,
    start_kore: &str,
    doc: &toml::map::Map<String, toml::Value>,
    policy: &CoherencePolicy,
) -> CoherenceReport {
    match evaluate_control_openness_table(control_id, definition, start_kore, doc, policy) {
        Ok(verdict) => verdict_to_report(&verdict, policy),
        Err(violation) => CoherenceReport {
            violations: vec![violation],
        },
    }
}

/// Kind of corpus expected-end document checked by [`check_corpus_coherence`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CorpusCoherenceKind {
    /// Control directory under `controls/` or `native/controls/`.
    Control,
    /// Malformed-program directory under `malformed/`.
    Malformed,
}

impl CorpusCoherenceKind {
    /// Returns the lowercase kind label (`"control"` or `"malformed"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Control => "control",
            Self::Malformed => "malformed",
        }
    }
}

impl fmt::Display for CorpusCoherenceKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Coherence violations reported for a single control or malformed document.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CorpusCoherenceDocumentFailure {
    /// Document kind (`control` or `malformed`).
    pub kind: CorpusCoherenceKind,
    /// Control or malformed directory identifier.
    pub id: String,
    /// Corpus-relative path to `end.toml`.
    pub path: String,
    /// All violations detected on this document.
    pub violations: Vec<CoherenceViolation>,
}

/// Aggregated report returned by [`check_corpus_coherence`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CorpusCoherenceReport {
    /// Root directory of the checked corpus.
    pub corpus_root: String,
    /// Number of control `end.toml` documents checked.
    pub controls_checked: usize,
    /// Number of malformed `end.toml` documents checked.
    pub malformed_checked: usize,
    /// Total documents checked (`controls_checked + malformed_checked`).
    pub total_checked: usize,
    /// Number of documents with zero coherence violations.
    pub passed: usize,
    /// Number of documents with at least one coherence violation.
    pub failed: usize,
    /// Total number of violations across all failing documents.
    pub total_violations: usize,
    /// Violation counts grouped by stable [`CoherenceRule`] identifier.
    pub violations_by_rule: BTreeMap<String, usize>,
    /// Failing documents sorted deterministically by `(kind, id)`.
    pub failures: Vec<CorpusCoherenceDocumentFailure>,
}

impl CorpusCoherenceReport {
    /// Returns `true` when every checked document passed with zero violations.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.failed == 0
    }
}

struct DiscoveredEndDoc {
    kind: CorpusCoherenceKind,
    id: String,
    rel_end_path: String,
    end_path: PathBuf,
    kore_path: PathBuf,
    start_path: PathBuf,
}

fn sorted_child_dirs(dir: &Path) -> Result<Vec<PathBuf>, CheckError> {
    let mut dirs = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if entry.file_type()?.is_dir() {
            dirs.push(entry.path());
        }
    }
    dirs.sort();
    Ok(dirs)
}

fn discover_corpus_end_docs(corpus_root: &Path) -> Result<Vec<DiscoveredEndDoc>, CheckError> {
    let mut docs = Vec::new();
    let mut seen_controls: BTreeSet<String> = BTreeSet::new();

    for rel_parent in ["controls", "native/controls"] {
        let dir = corpus_root.join(rel_parent);
        if !dir.is_dir() {
            continue;
        }
        for child in sorted_child_dirs(&dir)? {
            let end_path = child.join("end.toml");
            if !end_path.is_file() {
                continue;
            }
            let Some(id_os) = child.file_name() else {
                continue;
            };
            let id = id_os.to_string_lossy().into_owned();
            if !seen_controls.insert(id.clone()) {
                continue;
            }
            docs.push(DiscoveredEndDoc {
                kind: CorpusCoherenceKind::Control,
                rel_end_path: format!("{rel_parent}/{id}/end.toml"),
                kore_path: child.join(format!("{id}.kore")),
                start_path: child.join("start.kore"),
                end_path,
                id,
            });
        }
    }

    let malformed_dir = corpus_root.join("malformed");
    if malformed_dir.is_dir() {
        for child in sorted_child_dirs(&malformed_dir)? {
            let end_path = child.join("end.toml");
            if !end_path.is_file() {
                continue;
            }
            let Some(id_os) = child.file_name() else {
                continue;
            };
            let id = id_os.to_string_lossy().into_owned();
            docs.push(DiscoveredEndDoc {
                kind: CorpusCoherenceKind::Malformed,
                rel_end_path: format!("malformed/{id}/end.toml"),
                kore_path: child.join(format!("{id}.kore")),
                start_path: child.join("start.kore"),
                end_path,
                id,
            });
        }
    }

    Ok(docs)
}

fn resolve_open_points_path(
    corpus_root: &Path,
    open_points_override: Option<&Path>,
) -> Option<PathBuf> {
    if let Some(explicit) = open_points_override {
        return Some(if explicit.is_absolute() {
            explicit.to_path_buf()
        } else {
            corpus_root.join(explicit)
        });
    }
    let direct = corpus_root.join("open-points.toml");
    if direct.is_file() {
        return Some(direct);
    }
    None
}

fn reading_matches_point(reading: &toml::map::Map<String, toml::Value>, point: Option<&str>) -> bool {
    let Some(pt) = point else {
        return true;
    };
    let Some(points_val) = reading.get("points") else {
        return true;
    };
    points_val
        .as_array()
        .is_some_and(|arr| arr.iter().any(|item| item.as_str() == Some(pt)))
}

fn reading_value_for_point<'a>(
    reading: &'a toml::map::Map<String, toml::Value>,
    point: Option<&str>,
) -> Option<&'a str> {
    match reading.get("value") {
        Some(toml::Value::String(val)) => Some(val.as_str()),
        Some(toml::Value::Table(tbl)) => {
            point.and_then(|pt| tbl.get(pt)).and_then(toml::Value::as_str)
        }
        _ => None,
    }
}

fn entry_point_is_naming_only(
    readings: &[toml::map::Map<String, toml::Value>],
    point: Option<&str>,
) -> bool {
    let mut matched_any = false;
    let mut has_unnamed = false;
    for reading in readings {
        if !reading_matches_point(reading, point) {
            continue;
        }
        matched_any = true;
        if reading
            .get("name")
            .and_then(toml::Value::as_str)
            .is_some_and(|name| UNNAMED_READINGS.contains(&name))
        {
            has_unnamed = true;
        }
        let is_naming_value = reading_value_for_point(reading, point)
            .is_some_and(|val| NAMING_VALUES.contains(&val));
        if !is_naming_value {
            return false;
        }
    }
    matched_any && has_unnamed
}

fn load_entry_readings<'a>(
    texts_dir: &Path,
    entry_id: &str,
    citation_prefix: &str,
    cache: &'a mut HashMap<String, Vec<toml::map::Map<String, toml::Value>>>,
) -> Result<Option<&'a [toml::map::Map<String, toml::Value>]>, CheckError> {
    if !cache.contains_key(entry_id) {
        let Some(dir_name) = entry_id.strip_prefix(citation_prefix) else {
            return Ok(None);
        };
        if dir_name.is_empty()
            || dir_name.contains('/')
            || dir_name.contains('\\')
            || dir_name == "."
            || dir_name == ".."
        {
            return Ok(None);
        }
        let entry_path = texts_dir.join(dir_name).join("entry.toml");
        if entry_path.is_file() {
            let src = fs::read_to_string(&entry_path)?;
            let doc: toml::Value = toml::from_str(&src).map_err(|err| {
                CheckError::Serialization(format!("{}: {err}", entry_path.display()))
            })?;
            let readings = doc
                .get("reading")
                .and_then(toml::Value::as_array)
                .map(|arr| {
                    arr.iter()
                        .filter_map(toml::Value::as_table)
                        .cloned()
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default();
            cache.insert(entry_id.to_owned(), readings);
        } else {
            cache.insert(entry_id.to_owned(), Vec::new());
        }
    }
    Ok(cache.get(entry_id).map(Vec::as_slice))
}

fn derive_unnamed_naming_parameters_impl(
    corpus_root: &Path,
    open_points_override: Option<&Path>,
    citation_prefix: &str,
    excluded_entries: &BTreeSet<String>,
) -> Result<BTreeMap<String, String>, CheckError> {
    let Some(open_points_path) = resolve_open_points_path(corpus_root, open_points_override) else {
        return Ok(BTreeMap::new());
    };
    let texts_dir = corpus_root.join("texts");
    if !texts_dir.is_dir() {
        return Ok(BTreeMap::new());
    }

    let open_points_src = fs::read_to_string(&open_points_path)?;
    let open_points_doc: toml::Value = toml::from_str(&open_points_src).map_err(|err| {
        CheckError::Serialization(format!("{}: {err}", open_points_path.display()))
    })?;
    let Some(params) = open_points_doc
        .get("parameter")
        .and_then(toml::Value::as_array)
    else {
        return Ok(BTreeMap::new());
    };

    let mut derived = BTreeMap::new();
    let mut entry_cache: HashMap<String, Vec<toml::map::Map<String, toml::Value>>> = HashMap::new();

    for row in params {
        let Some(tbl) = row.as_table() else {
            continue;
        };
        if tbl.get("status").and_then(toml::Value::as_str) != Some("decided") {
            continue;
        }
        if tbl.contains_key("policy") {
            continue;
        }
        let Some(default_reading) = tbl.get("default").and_then(toml::Value::as_str) else {
            continue;
        };
        if !UNNAMED_READINGS.contains(&default_reading) {
            continue;
        }
        let Some(param_name) = tbl
            .get("name")
            .and_then(toml::Value::as_str)
            .filter(|name| !name.is_empty())
        else {
            continue;
        };
        let Some(entry_id) = tbl
            .get("entry")
            .and_then(toml::Value::as_str)
            .filter(|entry| !entry.is_empty())
        else {
            continue;
        };
        if excluded_entries.contains(entry_id) {
            continue;
        }
        let point = tbl.get("point").and_then(toml::Value::as_str);

        let Some(readings) =
            load_entry_readings(&texts_dir, entry_id, citation_prefix, &mut entry_cache)?
        else {
            continue;
        };
        if entry_point_is_naming_only(readings, point) {
            derived.insert(param_name.to_owned(), default_reading.to_owned());
        }
    }

    Ok(derived)
}

/// Derives decided naming-only parameters whose decided reading is an unnamed reading directly
/// from `open-points.toml` and `texts/<dir>/entry.toml` under `corpus_root`.
///
/// Looks for `open-points.toml` at `<corpus_root>/open-points.toml`. Returns an empty map if no
/// `open-points.toml` or `texts/` directory is present.
///
/// # Errors
/// Returns [`CheckError::Io`] on filesystem read errors or [`CheckError::Serialization`] if
/// `open-points.toml` or a referenced `entry.toml` contains invalid TOML.
pub fn derive_unnamed_naming_parameters(
    corpus_root: &Path,
    excluded_entries: &BTreeSet<String>,
) -> Result<BTreeMap<String, String>, CheckError> {
    derive_unnamed_naming_parameters_impl(
        corpus_root,
        None,
        DEFAULT_CITATION_PREFIX,
        excluded_entries,
    )
}

fn resolve_effective_corpus_policy(
    corpus_root: &Path,
    policy: &CoherencePolicy,
) -> Result<CoherencePolicy, CheckError> {
    let mut effective_policy = if *policy == CoherencePolicy::default() {
        CoherencePolicy::load_for_corpus(corpus_root)?
    } else {
        policy.clone()
    };
    let derived_unnamed = derive_unnamed_naming_parameters_impl(
        corpus_root,
        effective_policy.open_points_path.as_deref(),
        &effective_policy.citation_prefix,
        &effective_policy.naming_only_excluded_entries,
    )?;
    for (param, reading) in derived_unnamed {
        effective_policy
            .unnamed_naming_parameters
            .entry(param)
            .or_insert(reading);
    }
    Ok(effective_policy)
}

/// Checks every control (`controls/*`, `native/controls/*`) and malformed (`malformed/*`)
/// `end.toml` under `corpus_root` in parallel via `rayon`.
///
/// When `readings_override` is `None`, auto-detects `READINGS.toml` at
/// `<corpus_root>/READINGS.toml` or `<corpus_root>/native/READINGS.toml`.
/// Automatically derives decided unnamed naming-only parameters from `open-points.toml` and
/// `texts/` and merges them into the effective policy without overwriting explicit overrides in
/// `policy.unnamed_naming_parameters`.
///
/// # Errors
/// Returns [`CheckError`] on filesystem I/O failures or invalid TOML in policy, open points,
/// catalogue entries, or `READINGS.toml`.
pub fn check_corpus_coherence(
    corpus_root: &Path,
    readings_override: Option<&Path>,
    policy: &CoherencePolicy,
) -> Result<CorpusCoherenceReport, CheckError> {
    let effective_policy = resolve_effective_corpus_policy(corpus_root, policy)?;

    let readings_path = if let Some(path) = readings_override {
        Some(path.to_path_buf())
    } else {
        let flat = corpus_root.join("READINGS.toml");
        let nested = corpus_root.join("native/READINGS.toml");
        if flat.is_file() {
            Some(flat)
        } else if nested.is_file() {
            Some(nested)
        } else {
            None
        }
    };

    let readings_table = match readings_path {
        Some(path) => {
            let src = fs::read_to_string(&path)?;
            let table = ReadingsTable::parse_toml(&src).map_err(|err| {
                CheckError::Serialization(format!("{}: {err}", path.display()))
            })?;
            Some(table)
        }
        None => None,
    };

    let docs = discover_corpus_end_docs(corpus_root)?;
    let controls_checked = docs
        .iter()
        .filter(|d| d.kind == CorpusCoherenceKind::Control)
        .count();
    let malformed_checked = docs.len() - controls_checked;

    let outcomes: Vec<Result<Option<CorpusCoherenceDocumentFailure>, CheckError>> = docs
        .par_iter()
        .map(|doc| {
            let end_toml = fs::read_to_string(&doc.end_path)?;
            let kore_src = fs::read_to_string(&doc.kore_path)?;
            let start_src = if doc.start_path.is_file() {
                Some(fs::read_to_string(&doc.start_path)?)
            } else {
                None
            };
            let report = match doc.kind {
                CorpusCoherenceKind::Control => check_control_end_source(
                    &doc.id,
                    &end_toml,
                    &kore_src,
                    start_src.as_deref(),
                    readings_table.as_ref(),
                    &effective_policy,
                ),
                CorpusCoherenceKind::Malformed => check_malformed_end_source(
                    &end_toml,
                    &kore_src,
                    start_src.as_deref(),
                    &effective_policy,
                ),
            };
            if report.is_ok() {
                Ok(None)
            } else {
                Ok(Some(CorpusCoherenceDocumentFailure {
                    kind: doc.kind,
                    id: doc.id.clone(),
                    path: doc.rel_end_path.clone(),
                    violations: report.violations,
                }))
            }
        })
        .collect();

    let mut failures = Vec::new();
    let mut violations_by_rule: BTreeMap<String, usize> = BTreeMap::new();
    let mut total_violations = 0_usize;

    for outcome in outcomes {
        if let Some(failure) = outcome? {
            for violation in &failure.violations {
                *violations_by_rule
                    .entry(violation.rule.as_str().to_owned())
                    .or_insert(0) += 1;
                total_violations += 1;
            }
            failures.push(failure);
        }
    }

    failures.sort_by(|a, b| (a.kind, &a.id).cmp(&(b.kind, &b.id)));

    let total_checked = controls_checked + malformed_checked;
    let failed = failures.len();
    let passed = total_checked.saturating_sub(failed);

    Ok(CorpusCoherenceReport {
        corpus_root: corpus_root.display().to_string(),
        controls_checked,
        malformed_checked,
        total_checked,
        passed,
        failed,
        total_violations,
        violations_by_rule,
        failures,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_kore::parse_definition;
    use std::path::Path;
    use std::time::Instant;

    const SIMPLE_DEF: &str = r"[]
module M
  sort SortS{} []
  sort SortT{} []
  symbol a{}() : SortS{} [constructor{}()]
  symbol b{}() : SortS{} [constructor{}()]
  symbol c{}(SortS{}) : SortS{} [constructor{}()]
  symbol t{}() : SortT{} [constructor{}()]
  axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, a{}())) []
  axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, b{}())) []
  axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, c{}(X:SortS{}))) []
endmodule []
";

    fn sample_policy() -> CoherencePolicy {
        let mut unnamed = BTreeMap::new();
        unnamed.insert("naming-param".to_owned(), "rest".to_owned());
        CoherencePolicy {
            module_absent_id: Some("spec:r1-module-absent".to_owned()),
            undetermined_id: Some("spec:r2-undetermined (7)".to_owned()),
            inadmissible_ticket: Some("unsupported:ex-readings-inadmissible".to_owned()),
            ctor_functional_id: Some("spec:r3-ctor-count".to_owned()),
            functional_attr_id: Some("spec:r4-functional-attr".to_owned()),
            injective_attr_id: Some("spec:r5-injective-attr".to_owned()),
            applied_rule_blocks_id: Some("spec:r6-rule-blocks".to_owned()),
            exempt_controls: BTreeMap::new(),
            unnamed_naming_parameters: unnamed,
            naming_parts: false,
            written_fixes: true,
            max_no_model_evidence_ids: 8,
            ..CoherencePolicy::default()
        }
    }

    fn sample_readings_table() -> ReadingsTable {
        ReadingsTable::parse_toml(
            r#"
[[hypothesis]]
id = "spec:r6-rule-blocks#applied-blocks"
entry = "r6-rule-blocks"
reading = "applied-blocks"
point = "r6-rule-blocks"

[[hypothesis]]
id = "spec:r6-rule-blocks#no-block"
entry = "r6-rule-blocks"
reading = "no-block"
point = "r6-rule-blocks"
"#,
        )
        .expect("readings table parses")
    }

    fn parse_def(src: &str) -> Definition {
        parse_definition(src).expect("fixture definition parses")
    }

    fn has_rule(report: &CoherenceReport, rule: CoherenceRule) -> bool {
        report.violations.iter().any(|v| v.rule == rule)
    }

    #[test]
    fn rejects_invalid_toml_and_top_level_keys_and_blank_argument() {
        let def = parse_def(SIMPLE_DEF);
        let policy = sample_policy();

        let bad_toml = check_control_end("c", "not = [toml", &def, None, None, &policy);
        assert!(has_rule(&bad_toml, CoherenceRule::InvalidTomlDocument));

        let bad_keys = check_control_end(
            "c",
            "module = \"M\"\nargument = \"ok\"\nextra = 1\n[[end]]\nfinals = [\"a{}()\"]\n",
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&bad_keys, CoherenceRule::InvalidTopLevelKeys));

        let blank_arg = check_control_end(
            "c",
            "module = \"M\"\nargument = \"   \"\n[[end]]\nfinals = [\"a{}()\"]\n",
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&blank_arg, CoherenceRule::BlankArgument));
    }

    #[test]
    fn rejects_malformed_end_variants_and_untaken_nomodel_reading() {
        let policy = sample_policy();
        let cases = [
            ("", "empty table"),
            ("finals = []\nopen = \"spec:r3-ctor-count\"", "two keys"),
            ("bogus = \"x\"", "unknown key"),
            ("open = []", "empty open"),
            ("open = [\"spec:r3-ctor-count\", \"spec:r3-ctor-count\"]", "dup open"),
            ("open = \"NOT-AN-ID\"", "bad open id"),
            ("nomodel = \"spec:r3-ctor-count\"", "plain string nomodel"),
            ("nomodel = []", "empty nomodel"),
            ("nomodel = [\"spec:r3-ctor-count\", \"spec:r3-ctor-count\"]", "dup nomodel"),
            ("refused = \"spec:r6-rule-blocks#applied-blocks\"", "reading id in refused"),
            ("unsupported = \"not-a-ticket\"", "unprefixed ticket"),
            ("unsupported = \"OLD-STYLE-TICKET\"", "uppercase ticket"),
            ("unsupported = \"unsupported:Mixed-Case\"", "uppercase slug"),
            ("unsupported = \"unsupported:\"", "empty slug"),
            ("unwritable = { sort = \"SortS\" }", "missing entry"),
            ("unwritable = { sort = \"\", entry = \"spec:r3-ctor-count\" }", "empty sort"),
            ("undetermined = { entry = \"spec:r9-wrong (1)\" }", "wrong undetermined entry"),
        ];
        for (src, label) in cases {
            let val: toml::Value = toml::from_str(src).expect("fixture parses");
            let tbl = val.as_table().expect("is table");
            let err = validate_end_table(tbl, &[], &policy, "end")
                .expect_err(&format!("expected failure for {label}"));
            assert_eq!(err.rule, CoherenceRule::MalformedEndVariant, "case: {label}");
        }

        // Reading-qualified nomodel rejected when not in taken readings, accepted when taken.
        let reading_nm: toml::Value =
            toml::from_str("nomodel = [\"spec:r6-rule-blocks#applied-blocks\"]")
                .expect("parses");
        let tbl = reading_nm.as_table().expect("table");
        let err = validate_end_table(tbl, &[], &policy, "end").expect_err("untaken reading fails");
        assert_eq!(err.rule, CoherenceRule::UntakenNoModelReading);
        let ok = validate_end_table(
            tbl,
            &["spec:r6-rule-blocks#applied-blocks".to_owned()],
            &policy,
            "end",
        );
        assert!(ok.is_ok());
    }

    #[test]
    fn rejects_broken_end_blocks_strict_counts_duplicates_and_metadata() {
        let def = parse_def(SIMPLE_DEF);
        let policy = sample_policy();
        let rt = sample_readings_table();

        // Plain [end] table instead of [[end]].
        let plain = check_control_end(
            "c",
            "module = \"M\"\nargument = \"arg\"\n[end]\nfinals = [\"a{}()\"]\n",
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&plain, CoherenceRule::InvalidEndBlocks));

        // Missing strict block.
        let no_strict = check_control_end(
            "c",
            "module = \"M\"\nargument = \"arg\"\n[[end]]\nreadings = [\"spec:r6-rule-blocks#applied-blocks\"]\nfinals = [\"a{}()\"]\n",
            &def,
            None,
            Some(&rt),
            &policy,
        );
        assert!(has_rule(&no_strict, CoherenceRule::MissingStrictBlock));

        // Multiple strict blocks.
        let two_strict = check_control_end(
            "c",
            "module = \"M\"\nargument = \"arg\"\n[[end]]\nfinals = [\"a{}()\"]\n[[end]]\nopen = \"spec:r3-ctor-count\"\n",
            &def,
            None,
            Some(&rt),
            &policy,
        );
        assert!(has_rule(&two_strict, CoherenceRule::MultipleStrictBlocks));

        // Duplicate reading sets in different orders.
        let dup_readings = check_control_end(
            "c",
            r#"
module = "M"
argument = "arg"
[[end]]
open = "spec:r6-rule-blocks"
[[end]]
readings = ["spec:r6-rule-blocks#applied-blocks", "spec:r6-rule-blocks#no-block"]
unsupported = "unsupported:ex-readings-inadmissible"
[[end]]
readings = ["spec:r6-rule-blocks#no-block", "spec:r6-rule-blocks#applied-blocks"]
unsupported = "unsupported:ex-readings-inadmissible"
"#,
            &def,
            None,
            Some(&rt),
            &policy,
        );
        assert!(has_rule(&dup_readings, CoherenceRule::DuplicateReadingBlock));

        // Defaults / spurious on non-strict block, and duplicate spurious mutant.
        let bad_meta = check_control_end(
            "c",
            r#"
module = "M"
argument = "arg"
[[end]]
open = "spec:r6-rule-blocks"
spurious = [{ mutant = "m1", reason = "r1" }, { mutant = "m1", reason = "r2" }]
[[end]]
readings = ["spec:r6-rule-blocks#applied-blocks"]
defaults = { p = "v" }
finals = ["a{}()"]
"#,
            &def,
            None,
            Some(&rt),
            &policy,
        );
        assert!(has_rule(&bad_meta, CoherenceRule::InvalidStrictBlockMetadata));
    }

    #[test]
    fn rejects_module_presence_and_module_absent_mismatches() {
        let def = parse_def(SIMPLE_DEF);
        let policy = sample_policy();

        let missing = check_control_end(
            "c",
            "module = \"NO_SUCH\"\nargument = \"arg\"\n[[end]]\nfinals = [\"a{}()\"]\n",
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&missing, CoherenceRule::MissingModule));

        let unexpected = check_control_end(
            "c",
            "module = \"M\"\nmodule_absent = true\nargument = \"arg\"\n[[end]]\nrefused = \"spec:r1-module-absent\"\n",
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&unexpected, CoherenceRule::UnexpectedModulePresence));

        let bad_absent = check_control_end(
            "c",
            "module = \"ABSENT\"\nmodule_absent = true\nargument = \"arg\"\n[[end]]\nfinals = [\"a{}()\"]\n",
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&bad_absent, CoherenceRule::InvalidModuleAbsent));

        let ok_absent = check_control_end(
            "c",
            "module = \"ABSENT\"\nmodule_absent = true\nargument = \"arg\"\n[[end]]\nrefused = \"spec:r1-module-absent\"\n",
            &def,
            None,
            None,
            &policy,
        );
        assert!(ok_absent.is_ok(), "{ok_absent:?}");
    }

    #[test]
    fn rejects_inadmissible_readings_mismatches() {
        let def = parse_def(SIMPLE_DEF);
        let policy = sample_policy();
        let rt = sample_readings_table();

        // Two readings of same point but end is not inadmissible ticket.
        let missing_ticket = check_control_end(
            "c",
            r#"
module = "M"
argument = "arg"
[[end]]
open = "spec:r6-rule-blocks"
[[end]]
readings = ["spec:r6-rule-blocks#applied-blocks", "spec:r6-rule-blocks#no-block"]
finals = ["a{}()"]
"#,
            &def,
            None,
            Some(&rt),
            &policy,
        );
        assert!(has_rule(&missing_ticket, CoherenceRule::InadmissibleReadings));

        // Admissible reading claiming inadmissible ticket.
        let spurious_ticket = check_control_end(
            "c",
            r#"
module = "M"
argument = "arg"
[[end]]
open = "spec:r6-rule-blocks"
[[end]]
readings = ["spec:r6-rule-blocks#applied-blocks"]
unsupported = "unsupported:ex-readings-inadmissible"
"#,
            &def,
            None,
            Some(&rt),
            &policy,
        );
        assert!(has_rule(&spurious_ticket, CoherenceRule::InadmissibleReadings));
    }

    #[test]
    fn rejects_invalid_default_end_partner_and_duplicate_finals() {
        let def = parse_def(SIMPLE_DEF);
        let policy = sample_policy();

        // default_end beside strict refused.
        let bad_partner = check_control_end(
            "c",
            r#"
module = "M"
argument = "arg"
[[end]]
refused = "spec:r1-module-absent"
[default_end]
finals = ["a{}()"]
defaults = { p = "v" }
"#,
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&bad_partner, CoherenceRule::InvalidDefaultEndPartner));

        // Strict finals + default_end finals that agree with non-unnamed parameter.
        let dup_finals = check_control_end(
            "c",
            r#"
module = "M"
argument = "arg"
[[end]]
finals = ["a{}()"]
[default_end]
finals = ["a{}()"]
defaults = { other-param = "v" }
"#,
            &def,
            Some("a{}()"),
            None,
            &policy,
        );
        assert!(has_rule(&dup_finals, CoherenceRule::DuplicateDefaultEndFinals));

        // Same agreeing finals under configured unnamed naming-only parameter -> allowed!
        let allowed_unnamed = check_control_end(
            "c",
            r#"
module = "M"
argument = "arg"
[[end]]
finals = ["a{}()"]
[default_end]
finals = ["a{}()"]
defaults = { naming-param = "rest" }
"#,
            &def,
            Some("a{}()"),
            None,
            &policy,
        );
        assert!(allowed_unnamed.is_ok(), "{allowed_unnamed:?}");
    }

    #[test]
    fn rejects_no_model_evidence_mismatch_and_over_eight_ids() {
        let def = parse_def(SIMPLE_DEF);
        let policy = sample_policy();

        // Strict nomodel without matching evidence record.
        let missing_rec = check_control_end(
            "c",
            "module = \"M\"\nargument = \"arg\"\n[[end]]\nnomodel = [\"spec:r3-ctor-count\"]\n",
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&missing_rec, CoherenceRule::NoModelEvidenceMismatch));

        // Over 8 IDs in nomodel + evidence record.
        let nine_ids = (1..=9)
            .map(|i| format!("\"spec:r{i}-item\""))
            .collect::<Vec<_>>()
            .join(", ");
        let over_limit = check_control_end(
            "c",
            &format!(
                "module = \"M\"\nargument = \"arg\"\n[[end]]\nnomodel = [{nine_ids}]\n[[p3]]\nnomodel = [{nine_ids}]\nunder = \"strict\"\nevidence = \"argued\"\n"
            ),
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&over_limit, CoherenceRule::NoModelEvidenceMismatch));

        // Evidence with certified missing certificate.
        let bad_cert = check_control_end(
            "c",
            r#"
module = "M"
argument = "arg"
[[end]]
nomodel = ["spec:r3-ctor-count"]
[[p3]]
nomodel = ["spec:r3-ctor-count"]
under = "strict"
evidence = "certified"
"#,
            &def,
            None,
            None,
            &policy,
        );
        assert!(has_rule(&bad_cert, CoherenceRule::NoModelEvidenceMismatch));
    }

    #[test]
    fn rejects_broken_finals_shape_unbound_variable_and_duplicates() {
        let def = parse_def(SIMPLE_DEF);

        let bottom = check_finals_coherence(&def, "M", "a{}()", &["\\bottom{SortS{}}()".to_owned()], "end");
        assert!(has_rule(&bottom, CoherenceRule::FinalsShapeViolation));

        let disj = check_finals_coherence(
            &def,
            "M",
            "a{}()",
            &["\\or{SortS{}}(a{}(), b{}())".to_owned()],
            "end",
        );
        assert!(has_rule(&disj, CoherenceRule::FinalsShapeViolation));

        let wrong_sort = check_finals_coherence(&def, "M", "a{}()", &["t{}()".to_owned()], "end");
        assert!(has_rule(&wrong_sort, CoherenceRule::FinalsShapeViolation));

        let unbound = check_finals_coherence(
            &def,
            "M",
            "a{}()",
            &["c{}(X:SortS{})".to_owned()],
            "end",
        );
        assert!(has_rule(&unbound, CoherenceRule::FinalsUnboundVariable));

        let dup = check_finals_coherence(
            &def,
            "M",
            "a{}()",
            &["b{}()".to_owned(), "b{}()".to_owned()],
            "end",
        );
        assert!(has_rule(&dup, CoherenceRule::FinalsNonCanonicalOrDuplicate));

        let alpha_dup = check_finals_coherence(
            &def,
            "M",
            "a{}()",
            &[
                "\\exists{SortS{}}(X:SortS{}, c{}(X:SortS{}))".to_owned(),
                "\\exists{SortS{}}(Y:SortS{}, c{}(Y:SortS{}))".to_owned(),
            ],
            "end",
        );
        assert!(has_rule(&alpha_dup, CoherenceRule::FinalsNonCanonicalOrDuplicate));
    }

    #[test]
    fn rejects_malformed_program_end_violations() {
        let def = parse_def(SIMPLE_DEF);
        let policy = sample_policy();

        let bad_keys = check_malformed_end(
            "module = \"M\"\nargument = \"no\"\n[end]\nrefused = \"spec:r1-module-absent\"\n",
            &def,
            None,
            &policy,
        );
        assert!(has_rule(&bad_keys, CoherenceRule::InvalidTopLevelKeys));

        let array_end = check_malformed_end(
            "module = \"M\"\n[[end]]\nrefused = \"spec:r1-module-absent\"\n",
            &def,
            None,
            &policy,
        );
        assert!(has_rule(&array_end, CoherenceRule::MalformedEndVariant));

        let ok = check_malformed_end(
            "module = \"M\"\n[end]\nrefused = \"spec:r1-module-absent\"\n",
            &def,
            None,
            &policy,
        );
        assert!(ok.is_ok(), "{ok:?}");
    }

    #[test]
    fn rejects_openness_missing_surplus_invalid_release_and_held_start() {
        let policy = sample_policy();

        // Rule 1: go => c(b) with bare finals strict end -> MissingCountedOpenId.
        let r1_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol c{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(go{}(), c{}(b{}())) []
endmodule []
",
        );
        let missing = check_control_openness(
            "c-r1",
            &r1_def,
            "go{}()",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nfinals = [\"c{}(b{}())\"]\n",
            &policy,
        );
        assert!(has_rule(&missing, CoherenceRule::MissingCountedOpenId));

        // Auto-release: single rule, default finals = [], strict open names rule-blocks + surplus count id.
        let auto_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol c{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol f{}() : SortS{} [function{}()]
  axiom{} \rewrites{SortS{}}(go{}(), c{}(f{}())) []
endmodule []
",
        );
        let surplus = check_control_openness(
            "c-auto",
            &auto_def,
            "go{}()",
            r#"
module = "M"
argument = "a"
[[end]]
open = ["spec:r6-rule-blocks", "spec:r3-ctor-count"]
[default_end]
finals = []
defaults = { p = "v" }
"#,
            &policy,
        );
        assert!(has_rule(&surplus, CoherenceRule::SurplusReleasedOpenId));

        // Invalid count_release (non-matching rule).
        let bad_rel = check_control_openness(
            "c-rel",
            &r1_def,
            "go{}()",
            r#"
module = "M"
argument = "a"
[[end]]
open = ["spec:r3-ctor-count", "spec:r4-functional-attr", "spec:r5-injective-attr"]
[[count_release]]
rule = '\rewrites{SortS{}}(b{}(), go{}())'
reason = "does not exist"
"#,
            &policy,
        );
        assert!(has_rule(&bad_rel, CoherenceRule::InvalidCountRelease));

        // Rule 2: held start with repeated counted term beneath function, bare finals without default_end.
        let held_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol r{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol k{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol f{}(SortS{}, SortS{}) : SortS{} [function{}()]
endmodule []
",
        );
        let held_missing = check_control_openness(
            "c-held",
            &held_def,
            "r{}(f{}(k{}(), k{}()))",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nfinals = [\"r{}(k{}())\"]\n",
            &policy,
        );
        assert!(has_rule(&held_missing, CoherenceRule::HeldStartMissingDefaultEnd));

        // Same held start WITH [default_end] -> passes!
        let held_ok = check_control_openness(
            "c-held",
            &held_def,
            "r{}(f{}(k{}(), k{}()))",
            r#"
module = "M"
argument = "a"
[[end]]
finals = ["r{}(f{}(k{}(), k{}()))"]
[default_end]
finals = ["r{}(k{}())"]
defaults = { p = "v" }
"#,
            &policy,
        );
        assert!(held_ok.is_ok(), "{held_ok:?}");
    }

    #[test]
    fn rejects_kore_parse_error_on_non_refused_control_and_malformed() {
        let policy = sample_policy();
        let bad_def_ctrl = check_control_end_source(
            "c-bad-kore",
            "module = \"M\"\nargument = \"arg\"\n[[end]]\nfinals = [\"a{}()\"]\n",
            "not valid kore at all",
            Some("a{}()"),
            None,
            &policy,
        );
        assert!(has_rule(&bad_def_ctrl, CoherenceRule::KoreParseError));

        let bad_start_ctrl = check_control_end(
            "c-bad-start",
            "module = \"M\"\nargument = \"arg\"\n[[end]]\nfinals = [\"a{}()\"]\n",
            &parse_def(SIMPLE_DEF),
            Some("not valid pattern ("),
            None,
            &policy,
        );
        assert!(has_rule(&bad_start_ctrl, CoherenceRule::KoreParseError));

        let bad_def_malformed = check_malformed_end_source(
            "module = \"M\"\n[end]\nfinals = []\n",
            "not valid kore",
            None,
            &policy,
        );
        assert!(has_rule(&bad_def_malformed, CoherenceRule::KoreParseError));
    }

    #[test]
    fn openness_written_one_value_and_unit_laws_bound_counts() {
        let policy = sample_policy();
        let fixed_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(go{}(), b{}()) []
  axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, b{}())) []
endmodule []
",
        );
        let fixed_ok = check_control_openness(
            "c-fixed",
            &fixed_def,
            "go{}()",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nfinals = [\"b{}()\"]\n",
            &policy,
        );
        assert!(fixed_ok.is_ok(), "{fixed_ok:?}");

        let unit_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} []
  symbol e{}() : SortS{} []
  symbol plus{}(SortS{}, SortS{}) : SortS{} [unit{}(e{}())]
  axiom{} \rewrites{SortS{}}(go{}(), e{}()) []
endmodule []
",
        );
        let unit_ok = check_control_openness(
            "c-unit",
            &unit_def,
            "go{}()",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nfinals = [\"e{}()\"]\n",
            &policy,
        );
        assert!(unit_ok.is_ok(), "{unit_ok:?}");
    }

    #[test]
    fn openness_count_release_valid_surplus_and_firing() {
        let policy = sample_policy();
        let release_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol st{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol bad{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(st{}(a{}()), bad{}()) []
endmodule []
",
        );
        let valid_release = check_control_openness(
            "c-rel-ok",
            &release_def,
            "st{}(a{}())",
            r#"
module = "M"
argument = "a"
[[end]]
open = "spec:r9-other"
[default_end]
finals = ["st{}(a{}())"]
defaults = { p = "v" }
[[count_release]]
rule = '\rewrites{SortS{}}(st{}(a{}()), bad{}())'
reason = "never fires in any model"
"#,
            &policy,
        );
        assert!(valid_release.is_ok(), "{valid_release:?}");

        let surplus_release = check_control_openness(
            "c-rel-surplus",
            &release_def,
            "st{}(a{}())",
            r#"
module = "M"
argument = "a"
[[end]]
open = ["spec:r9-other", "spec:r3-ctor-count"]
[default_end]
finals = ["st{}(a{}())"]
defaults = { p = "v" }
[[count_release]]
rule = '\rewrites{SortS{}}(st{}(a{}()), bad{}())'
reason = "never fires"
"#,
            &policy,
        );
        assert!(has_rule(&surplus_release, CoherenceRule::SurplusReleasedOpenId));

        let firing_release = check_control_openness(
            "c-rel-fires",
            &release_def,
            "st{}(a{}())",
            r#"
module = "M"
argument = "a"
[[end]]
open = ["spec:r9-other", "spec:r3-ctor-count", "spec:r4-functional-attr", "spec:r5-injective-attr"]
[default_end]
finals = ["bad{}()"]
defaults = { p = "v" }
[[count_release]]
rule = '\rewrites{SortS{}}(st{}(a{}()), bad{}())'
reason = "claims never fires"
"#,
            &policy,
        );
        assert!(has_rule(&firing_release, CoherenceRule::InvalidCountRelease));
    }

    #[test]
    fn openness_counts_symbols_under_rhs_binders() {
        let policy = sample_policy();

        let exists_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol d{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol w{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(go{}(), \exists{SortS{}}(Y:SortS{}, \and{SortS{}}(d{}(Y:SortS{}), \equals{SortS{}, SortS{}}(Y:SortS{}, w{}())))) []
endmodule []
",
        );
        let exists_missing = check_control_openness(
            "c-exists-rhs",
            &exists_def,
            "go{}()",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nfinals = [\"d{}(w{}())\"]\n",
            &policy,
        );
        assert!(
            has_rule(&exists_missing, CoherenceRule::MissingCountedOpenId),
            "expected MissingCountedOpenId under \\exists, got: {exists_missing:?}"
        );

        let exists_open_ok = check_control_openness(
            "c-exists-rhs-ok",
            &exists_def,
            "go{}()",
            r#"
module = "M"
argument = "a"
[[end]]
open = ["spec:r3-ctor-count", "spec:r4-functional-attr", "spec:r5-injective-attr"]
[default_end]
finals = ["d{}(w{}())"]
defaults = { p = "v" }
"#,
            &policy,
        );
        assert!(exists_open_ok.is_ok(), "{exists_open_ok:?}");

        let forall_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol d{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol w{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(go{}(), \forall{SortS{}}(Y:SortS{}, d{}(Y:SortS{}))) []
endmodule []
",
        );
        let forall_missing = check_control_openness(
            "c-forall-rhs",
            &forall_def,
            "go{}()",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nfinals = [\"d{}(w{}())\"]\n",
            &policy,
        );
        assert!(
            has_rule(&forall_missing, CoherenceRule::MissingCountedOpenId),
            "expected MissingCountedOpenId under \\forall, got: {forall_missing:?}"
        );

        let mu_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol d{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol w{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(go{}(), \mu{}(@X:SortS{}, d{}(@X:SortS{}))) []
endmodule []
",
        );
        let mu_missing = check_control_openness(
            "c-mu-rhs",
            &mu_def,
            "go{}()",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nfinals = [\"d{}(w{}())\"]\n",
            &policy,
        );
        assert!(
            has_rule(&mu_missing, CoherenceRule::MissingCountedOpenId),
            "expected MissingCountedOpenId under \\mu, got: {mu_missing:?}"
        );
    }

    #[test]
    fn openness_binder_reachability_and_predicate_boundary() {
        let policy = sample_policy();

        let chained_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol mid{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol done{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, mid{}(X:SortS{}))) []
  axiom{} \rewrites{SortS{}}(go{}(), \exists{SortS{}}(Y:SortS{}, \and{SortS{}}(mid{}(Y:SortS{}), \top{SortS{}}()))) []
  axiom{} \rewrites{SortS{}}(mid{}(X:SortS{}), done{}(X:SortS{})) []
endmodule []
",
        );
        let chained_missing = check_control_openness(
            "c-exists-chained",
            &chained_def,
            "go{}()",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nopen = \"spec:r9-other\"\n",
            &policy,
        );
        assert!(
            has_rule(&chained_missing, CoherenceRule::MissingCountedOpenId),
            "expected reachable rule under \\exists to require counted IDs, got: {chained_missing:?}"
        );

        let predicate_only_def = parse_def(
            r"[]
module M
  sort SortS{} []
  symbol go{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol done{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol predonly{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, done{}())) []
  axiom{} \rewrites{SortS{}}(go{}(), \exists{SortS{}}(Y:SortS{}, \and{SortS{}}(done{}(), \equals{SortS{}, SortS{}}(Y:SortS{}, predonly{}())))) []
endmodule []
",
        );
        let predicate_only_ok = check_control_openness(
            "c-exists-pred-only",
            &predicate_only_def,
            "go{}()",
            "module = \"M\"\nargument = \"a\"\n[[end]]\nopen = \"spec:r9-other\"\n",
            &policy,
        );
        assert!(
            predicate_only_ok.is_ok(),
            "counted symbol only inside \\equals predicate should not trigger openness: {predicate_only_ok:?}"
        );
    }

    fn real_corpus_policy() -> CoherencePolicy {
        let mut exempt = BTreeMap::new();
        exempt.insert(
            "c402-setvar-rhs-both-sides".to_owned(),
            "set variable readings fix the end independently of constructor count".to_owned(),
        );
        exempt.insert(
            "c403-setvar-rhs-only".to_owned(),
            "set variable rhs reaches every element regardless of constructor count".to_owned(),
        );
        let mut unnamed = BTreeMap::new();
        unnamed.insert(
            "function-application-without-equation".to_owned(),
            "rest".to_owned(),
        );
        unnamed.insert(
            "floatformat-hex-leading-digit".to_owned(),
            "rest".to_owned(),
        );
        CoherencePolicy {
            module_absent_id: Some("kk:t462-requested-module-absent".to_owned()),
            undetermined_id: Some("kk:t423-unstated-fact-conditional-end (7)".to_owned()),
            inadmissible_ticket: Some("unsupported:readings-inadmissible".to_owned()),
            ctor_functional_id: Some("kk:t400-ctor-functional".to_owned()),
            functional_attr_id: Some("kk:t397-functional-attribute-alone".to_owned()),
            injective_attr_id: Some("kk:t493-injective-attribute-alone".to_owned()),
            applied_rule_blocks_id: Some("kk:t03-applied-rule-blocks".to_owned()),
            exempt_controls: exempt,
            unnamed_naming_parameters: unnamed,
            naming_parts: false,
            written_fixes: true,
            max_no_model_evidence_ids: 8,
            ..CoherencePolicy::default()
        }
    }

    #[test]
    fn real_corpus_controls_and_malformed_have_zero_coherence_violations() {
        let corpus_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore");
        let started = Instant::now();
        let policy = CoherencePolicy::load_for_corpus(&corpus_root).expect("policy loads");
        let report =
            check_corpus_coherence(&corpus_root, None, &policy).expect("corpus coherence runs");
        eprintln!(
            "end_coherence real corpus: {} controls + {} malformed checked in {:.2}s ({} violations)",
            report.controls_checked,
            report.malformed_checked,
            started.elapsed().as_secs_f64(),
            report.total_violations
        );
        assert!(
            report.is_clean(),
            "expected 0 coherence violations on real corpus, got {} (first: {:?})",
            report.total_violations,
            report.failures.first()
        );
        assert!(report.controls_checked >= 2_766);
        assert!(report.malformed_checked >= 28);
    }

    fn write_synthetic_open_points_fixture(root: &Path) {
        std::fs::write(
            root.join("open-points.toml"),
            r#"
[[parameter]]
name = "single-unnamed"
entry = "kk:e-single"
default = "rest"
status = "decided"

[[parameter]]
name = "multi-good"
entry = "kk:e-multi"
point = "pt-good"
default = "unnamed"
status = "decided"

[[parameter]]
name = "multi-non-naming"
entry = "kk:e-multi"
point = "pt-bad"
default = "rest"
status = "decided"

[[parameter]]
name = "excluded-param"
entry = "kk:e-excluded"
default = "rest"
status = "decided"

[[parameter]]
name = "undecided-param"
entry = "kk:e-single"
default = "rest"
status = "undecided"

[[parameter]]
name = "policy-param"
entry = "kk:e-single"
policy = "some-rule"
default = "rest"
status = "decided"

[[parameter]]
name = "named-default-param"
entry = "kk:e-single"
default = "exact-val"
status = "decided"
"#,
        )
        .expect("write open-points.toml");

        std::fs::create_dir_all(root.join("texts/e-single")).expect("mkdir e-single");
        std::fs::write(
            root.join("texts/e-single/entry.toml"),
            "[[reading]]\nname = \"exact-val\"\nvalue = \"some\"\n[[reading]]\nname = \"no-val\"\nvalue = \"none\"\n[[reading]]\nname = \"rest\"\nvalue = \"some-or-none\"\n",
        )
        .expect("write e-single/entry.toml");

        std::fs::create_dir_all(root.join("texts/e-multi")).expect("mkdir e-multi");
        std::fs::write(
            root.join("texts/e-multi/entry.toml"),
            "[[reading]]\nname = \"unnamed\"\npoints = [\"pt-good\"]\nvalue = { pt-good = \"some\" }\n[[reading]]\nname = \"named-a\"\npoints = [\"pt-good\"]\nvalue = { pt-good = \"none\" }\n[[reading]]\nname = \"rest\"\npoints = [\"pt-bad\"]\nvalue = { pt-bad = \"structural\" }\n",
        )
        .expect("write e-multi/entry.toml");

        std::fs::create_dir_all(root.join("texts/e-excluded")).expect("mkdir e-excluded");
        std::fs::write(
            root.join("texts/e-excluded/entry.toml"),
            "[[reading]]\nname = \"rest\"\nvalue = \"some\"\n",
        )
        .expect("write e-excluded/entry.toml");
    }

    #[test]
    fn derives_unnamed_naming_parameters_from_synthetic_corpus_and_loads_policy() {
        let dir = tempfile::tempdir().expect("temp corpus dir");
        let root = dir.path();

        let default_loaded = CoherencePolicy::load_for_corpus(root).expect("load absent policy");
        assert_eq!(default_loaded, CoherencePolicy::default());

        std::fs::write(
            root.join("coherence-policy.toml"),
            "naming_only_excluded_entries = [\"kk:e-excluded\"]\ncitation_prefix = \"kk:\"\nmax_no_model_evidence_ids = 6\n",
        )
        .expect("write coherence-policy.toml");
        let loaded = CoherencePolicy::load_for_corpus(root).expect("load coherence-policy.toml");
        assert!(loaded.naming_only_excluded_entries.contains("kk:e-excluded"));
        assert_eq!(loaded.citation_prefix, "kk:");
        assert_eq!(loaded.max_no_model_evidence_ids, 6);

        write_synthetic_open_points_fixture(root);

        let derived =
            derive_unnamed_naming_parameters(root, &loaded.naming_only_excluded_entries)
                .expect("derive unnamed naming parameters");
        let mut expected = BTreeMap::new();
        expected.insert("single-unnamed".to_owned(), "rest".to_owned());
        expected.insert("multi-good".to_owned(), "unnamed".to_owned());
        assert_eq!(derived, expected);

        std::fs::create_dir_all(root.join("controls/c-derived")).expect("mkdir c-derived");
        std::fs::write(root.join("controls/c-derived/c-derived.kore"), SIMPLE_DEF)
            .expect("write def");
        std::fs::write(root.join("controls/c-derived/start.kore"), "a{}()").expect("write start");
        std::fs::write(
            root.join("controls/c-derived/end.toml"),
            "module = \"M\"\nargument = \"agreeing default_end under derived unnamed naming-only parameter\"\n[[end]]\nfinals = [\"a{}()\"]\n[default_end]\nfinals = [\"a{}()\"]\ndefaults = { single-unnamed = \"rest\" }\n",
        )
        .expect("write end.toml");

        let report_auto = check_corpus_coherence(root, None, &CoherencePolicy::default())
            .expect("corpus coherence with auto-derived params");
        assert!(report_auto.is_clean(), "{report_auto:?}");

        let mut overriding_policy = CoherencePolicy::default();
        overriding_policy
            .unnamed_naming_parameters
            .insert("single-unnamed".to_owned(), "other-reading".to_owned());
        let report_override = check_corpus_coherence(root, None, &overriding_policy)
            .expect("corpus coherence with explicit override");
        assert_eq!(report_override.failed, 1);
        assert!(
            report_override.failures[0]
                .violations
                .iter()
                .any(|v| v.rule == CoherenceRule::DuplicateDefaultEndFinals)
        );
    }

    #[test]
    fn derives_exact_fifteen_unnamed_naming_parameters_and_passes_controls_on_kayo_corpus() {
        let corpus_root =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore");
        if !corpus_root.is_dir() {
            return;
        }

        let derived = derive_unnamed_naming_parameters(&corpus_root, &BTreeSet::new())
            .expect("derive unnamed naming parameters on semantics/kore");
        assert_eq!(
            derived.len(),
            15,
            "expected exactly 15 derived unnamed naming parameters, got {}: {derived:?}",
            derived.len()
        );
        assert_eq!(
            derived.get("floatformat-hex-leading-digit").map(String::as_str),
            Some("rest")
        );
        assert_eq!(
            derived
                .get("function-application-without-equation")
                .map(String::as_str),
            Some("rest")
        );

        let target_controls = [
            "c136-kd4-t13-uninspected",
            "c2001-string-floatformat-hex-t797-rest",
            "c2076-string-floatformat-hex-t797-rest-any",
            "c840-selfcyc-self-application-final",
        ];

        // Copy the 4 controls + open-points.toml + needed texts/ entries into a temp corpus
        // and verify check_corpus_coherence passes all 4 with zero hand-coded unnamed parameters.
        let temp = tempfile::tempdir().expect("temp corpus");
        let tmp_root = temp.path();
        std::fs::copy(
            corpus_root.join("open-points.toml"),
            tmp_root.join("open-points.toml"),
        )
        .expect("copy open-points.toml");
        if corpus_root.join("READINGS.toml").is_file() {
            std::fs::copy(
                corpus_root.join("READINGS.toml"),
                tmp_root.join("READINGS.toml"),
            )
            .expect("copy READINGS.toml");
        }
        for text_dir in ["t13-fn-no-equation", "t797-floatformat-hex-binary"] {
            let dst = tmp_root.join("texts").join(text_dir);
            std::fs::create_dir_all(&dst).expect("mkdir text entry");
            std::fs::copy(
                corpus_root.join("texts").join(text_dir).join("entry.toml"),
                dst.join("entry.toml"),
            )
            .expect("copy entry.toml");
        }
        for control_id in target_controls {
            let src_dir = corpus_root.join("controls").join(control_id);
            assert!(src_dir.is_dir(), "expected control directory {}", src_dir.display());
            let dst_dir = tmp_root.join("controls").join(control_id);
            std::fs::create_dir_all(&dst_dir).expect("mkdir control");
            for file in [
                "end.toml".to_owned(),
                "start.kore".to_owned(),
                format!("{control_id}.kore"),
            ] {
                std::fs::copy(src_dir.join(&file), dst_dir.join(&file)).expect("copy control file");
            }
        }

        // Policy with EMPTY unnamed_naming_parameters relies entirely on dynamic derivation!
        let mut dynamic_policy = real_corpus_policy();
        dynamic_policy.unnamed_naming_parameters.clear();

        let report = check_corpus_coherence(tmp_root, None, &dynamic_policy)
            .expect("check 4 controls with derived unnamed naming parameters");
        assert_eq!(report.controls_checked, 4);
        assert!(
            report.is_clean(),
            "expected all 4 controls to pass with dynamically derived parameters, got: {report:?}"
        );

        // Sanity check: mutating default_end in a temp copy causes DuplicateDefaultEndFinals to fire.
        let mutated_end_path = tmp_root
            .join("controls")
            .join("c2001-string-floatformat-hex-t797-rest")
            .join("end.toml");
        let original_end = std::fs::read_to_string(&mutated_end_path).expect("read c2001 end.toml");
        let mutated_end = original_end.replace(
            r#"floatformat-hex-leading-digit = "rest""#,
            r#"floatformat-hex-leading-digit = "digit-1""#,
        );
        assert_ne!(original_end, mutated_end, "mutation must change end.toml");
        std::fs::write(&mutated_end_path, mutated_end).expect("write mutated end.toml");

        let mutated_report = check_corpus_coherence(tmp_root, None, &dynamic_policy)
            .expect("check mutated control");
        assert_eq!(mutated_report.failed, 1);
        assert_eq!(
            mutated_report.failures[0].id,
            "c2001-string-floatformat-hex-t797-rest"
        );
        assert!(
            mutated_report.failures[0]
                .violations
                .iter()
                .any(|v| v.rule == CoherenceRule::DuplicateDefaultEndFinals),
            "expected DuplicateDefaultEndFinals on mutated control, got: {:?}",
            mutated_report.failures[0].violations
        );
    }

    #[test]
    fn one_value_written_normalizes_normread_idem_and_bottom_unit_for_theory3_a1() {
        let a1_def_kore = r#"[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hook{}("INT.Int")]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  hooked-symbol Lblplus{}(SortN{}, SortN{}) : SortN{} [function{}(), functional{}(), hook{}("INT.add"), total{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \or{R}(\exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{}))), \bottom{R}()) [functional{}()]
  axiom{} \implies{SortS{}}(\and{SortS{}}(Lblc{}(X0:SortN{}), Lblc{}(Y0:SortN{})), Lblc{}(\and{SortN{}}(X0:SortN{}, Y0:SortN{}))) [constructor{}()]
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblgo{}(), Lblc{}(X0:SortN{}))) [constructor{}()]
  axiom{} \or{SortS{}}(Lblgo{}(), \exists{SortS{}}(X0:SortN{}, Lblc{}(X0:SortN{})), \bottom{SortS{}}()) [constructor{}()]
  axiom{R} \exists{R}(Val:SortN{}, \equals{SortN{}, R}(Val:SortN{}, Lblplus{}(K0:SortN{}, K1:SortN{}))) [functional{}()]
  axiom{} \rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblplus{}(\dv{SortN{}}("1"), \dv{SortN{}}("2")))) []
endmodule []
"#;
        let a1_end_toml = r#"
module = "M"
argument = "One-value sentence written \\or(S, \\bottom) fixes Lblc after connective unit normalization."

[[end]]
finals = ['Lblc{}(\dv{SortN{}}("3"))']
"#;
        let policy = real_corpus_policy();

        let report = check_control_end_source(
            "a1-onevalue-or-bottom",
            a1_end_toml,
            a1_def_kore,
            Some("Lblgo{}()"),
            None,
            &policy,
        );
        assert!(
            report.is_ok(),
            "one-value \\or(S, \\bottom) axiom must pass coherence cleanly, got: {:?}",
            report.violations
        );
    }

    #[test]
    fn one_value_written_normalizes_normread_idem_variants_and_rejects_unfixed() {
        let a1_def_kore = r#"[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hook{}("INT.Int")]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  hooked-symbol Lblplus{}(SortN{}, SortN{}) : SortN{} [function{}(), functional{}(), hook{}("INT.add"), total{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \or{R}(\exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{}))), \bottom{R}()) [functional{}()]
  axiom{} \implies{SortS{}}(\and{SortS{}}(Lblc{}(X0:SortN{}), Lblc{}(Y0:SortN{})), Lblc{}(\and{SortN{}}(X0:SortN{}, Y0:SortN{}))) [constructor{}()]
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblgo{}(), Lblc{}(X0:SortN{}))) [constructor{}()]
  axiom{} \or{SortS{}}(Lblgo{}(), \exists{SortS{}}(X0:SortN{}, Lblc{}(X0:SortN{})), \bottom{SortS{}}()) [constructor{}()]
  axiom{R} \exists{R}(Val:SortN{}, \equals{SortN{}, R}(Val:SortN{}, Lblplus{}(K0:SortN{}, K1:SortN{}))) [functional{}()]
  axiom{} \rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblplus{}(\dv{SortN{}}("1"), \dv{SortN{}}("2")))) []
endmodule []
"#;
        let a1_end_toml = r#"
module = "M"
argument = "Idempotent and unit connective variants of one-value axioms."

[[end]]
finals = ['Lblc{}(\dv{SortN{}}("3"))']
"#;
        let policy = real_corpus_policy();

        // Verify idempotent & unit variants of one-value axioms fix Lblc:
        // \or(\bottom, S), \or(S, S), \and(S, \top), \and(S, S_alpha), \or(S, S_alpha), vacuous \exists.
        let variants = [
            r"axiom{R} \or{R}(\bottom{R}(), \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{})))) [functional{}()]",
            r"axiom{R} \or{R}(\exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{}))), \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{})))) [functional{}()]",
            r"axiom{R} \and{R}(\exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{}))), \top{R}()) [functional{}()]",
            r"axiom{R} \and{R}(\exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{}))), \exists{R}(Val2:SortS{}, \equals{SortS{}, R}(Val2:SortS{}, Lblc{}(K0:SortN{})))) [functional{}()]",
            r"axiom{R} \or{R}(\exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{}))), \exists{R}(Val2:SortS{}, \equals{SortS{}, R}(Val2:SortS{}, Lblc{}(K0:SortN{})))) [functional{}()]",
            r"axiom{R} \exists{R}(Unused:SortN{}, \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{})))) [functional{}()]",
        ];
        for (idx, variant) in variants.iter().enumerate() {
            let def_text = a1_def_kore.replace(
                r"axiom{R} \or{R}(\exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{}))), \bottom{R}()) [functional{}()]",
                variant,
            );
            let var_report = check_control_end_source(
                &format!("a1-variant-{idx}"),
                a1_end_toml,
                &def_text,
                Some("Lblgo{}()"),
                None,
                &policy,
            );
            assert!(
                var_report.is_ok(),
                "NORMREAD-IDEM variant {idx} must pass coherence cleanly, got: {:?}",
                var_report.violations
            );
        }

        // Sanity check: dropping Lblc's one-value axiom still fires MissingCountedOpenId.
        let unfixed_def = a1_def_kore.replace(
            r"axiom{R} \or{R}(\exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}(K0:SortN{}))), \bottom{R}()) [functional{}()]",
            "",
        );
        let unfixed_report = check_control_end_source(
            "a1-unfixed",
            a1_end_toml,
            &unfixed_def,
            Some("Lblgo{}()"),
            None,
            &policy,
        );
        assert!(
            unfixed_report
                .violations
                .iter()
                .any(|v| v.rule == CoherenceRule::MissingCountedOpenId),
            "expected MissingCountedOpenId when Lblc has no one-value axiom, got: {:?}",
            unfixed_report.violations
        );
    }
}
