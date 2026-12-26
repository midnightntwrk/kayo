//! Canonical serde lockfile (`flow-verdicts.lock`) and mutable search hints (`.kayo/hints.json`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};

use crate::cas::{atomic_write, parse_digest_hex};
use crate::model::{CaseId, CheckError, VerdictKind};

/// Default filename for the flow-check verdict lockfile (distinct from workspace `kayo.lock`).
pub const DEFAULT_LOCKFILE: &str = "flow-verdicts.lock";

/// Current schema version for `flow-verdicts.lock`.
pub const LOCKFILE_SCHEMA_VERSION: u32 = 1;

/// Current schema version for `.kayo/hints.json`.
pub const HINTS_SCHEMA_VERSION: u32 = 1;

/// Reachable assumed-total and underspecified rule counts recorded in `flow-verdicts.lock`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReachableAssumptions {
    /// Count of reachable rules relying on assumed totality.
    #[serde(default)]
    pub assumed_totals: u64,
    /// Count of reachable rules marked underspecified.
    #[serde(default)]
    pub underspecified: u64,
}

impl ReachableAssumptions {
    /// Returns `true` when either assumed-total or underspecified count is non-zero.
    #[must_use]
    pub const fn has_any(self) -> bool {
        self.assumed_totals > 0 || self.underspecified > 0
    }

    /// Returns the combined count of reachable assumed-total and underspecified rules.
    #[must_use]
    pub const fn total(self) -> u64 {
        self.assumed_totals.saturating_add(self.underspecified)
    }
}

/// Canonical CI verdict entry stored inside a `flow-verdicts.lock` section.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LockVerdictEntry {
    /// Recorded verdict classification.
    pub verdict: VerdictKind,
    /// Optional waiver rationale explaining why a mismatch was waived.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub waiver_reason: Option<String>,
    /// Optional hex-encoded 64-character `BLAKE3` digest of the backing CAS artifact.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub artifact_digest: Option<String>,
    /// Reachable assumption counts associated with this entry.
    #[serde(default)]
    pub assumptions: ReachableAssumptions,
}

/// Diff of a single `flow-verdicts.lock` section for `--locked` verification.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LockSectionDiff {
    /// Keys present in the candidate lockfile that were absent from the expected lockfile.
    pub added: Vec<String>,
    /// Keys absent from the candidate lockfile that were present in the expected lockfile.
    pub removed: Vec<String>,
    /// Keys present in both lockfiles whose recorded entries differ.
    pub changed: Vec<String>,
}

impl LockSectionDiff {
    /// Returns `true` when this section has no differences.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.added.is_empty() && self.removed.is_empty() && self.changed.is_empty()
    }
}

/// Structural diff between two [`Lockfile`] snapshots for deterministic `--locked` checks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LockDiff {
    /// Differences in the `run` section.
    pub run: LockSectionDiff,
    /// Differences in the `coverage` section.
    pub coverage: LockSectionDiff,
    /// Differences in the `compare` section.
    pub compare: LockSectionDiff,
    /// Differences in the `query` section.
    pub query: LockSectionDiff,
    /// Whether any section-level assumption counts changed.
    pub assumptions_changed: bool,
}

impl LockDiff {
    /// Returns `true` when the two lockfiles are semantically identical.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.run.is_empty()
            && self.coverage.is_empty()
            && self.compare.is_empty()
            && self.query.is_empty()
            && !self.assumptions_changed
    }
}

/// Deterministic, serde-canonical `flow-verdicts.lock` persisting CI verdicts, waivers,
/// and reachable assumption counts cleanly separated from mutable search hints.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Lockfile {
    /// Lockfile schema version.
    pub schema_version: u32,
    /// Section-level reachable assumption totals for `run`.
    #[serde(default)]
    pub run_assumptions: ReachableAssumptions,
    /// Section-level reachable assumption totals for `coverage`.
    #[serde(default)]
    pub coverage_assumptions: ReachableAssumptions,
    /// Section-level reachable assumption totals for `compare`.
    #[serde(default)]
    pub compare_assumptions: ReachableAssumptions,
    /// Section-level reachable assumption totals for `query`.
    #[serde(default)]
    pub query_assumptions: ReachableAssumptions,
    /// Canonical `run` section verdicts ordered lexicographically.
    #[serde(default)]
    pub run: BTreeMap<String, LockVerdictEntry>,
    /// Canonical `coverage` section verdicts ordered lexicographically.
    #[serde(default)]
    pub coverage: BTreeMap<String, LockVerdictEntry>,
    /// Canonical `compare` section verdicts ordered lexicographically.
    #[serde(default)]
    pub compare: BTreeMap<String, LockVerdictEntry>,
    /// Canonical `query` section verdicts ordered lexicographically.
    #[serde(default)]
    pub query: BTreeMap<String, LockVerdictEntry>,
}

impl Default for Lockfile {
    fn default() -> Self {
        Self {
            schema_version: LOCKFILE_SCHEMA_VERSION,
            run_assumptions: ReachableAssumptions::default(),
            coverage_assumptions: ReachableAssumptions::default(),
            compare_assumptions: ReachableAssumptions::default(),
            query_assumptions: ReachableAssumptions::default(),
            run: BTreeMap::new(),
            coverage: BTreeMap::new(),
            compare: BTreeMap::new(),
            query: BTreeMap::new(),
        }
    }
}

impl Lockfile {
    /// Serializes this lockfile to deterministic pretty-printed TOML.
    ///
    /// # Errors
    /// Returns an error if TOML serialization fails.
    pub fn to_canonical_toml(&self) -> Result<String, CheckError> {
        toml::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("lockfile TOML encode: {err}")))
    }

    /// Parses and validates a lockfile from TOML text.
    ///
    /// # Errors
    /// Returns an error if TOML parsing fails or the schema version is unsupported.
    pub fn from_toml_str(input: &str) -> Result<Self, CheckError> {
        let parsed: Self = toml::from_str(input)
            .map_err(|err| CheckError::Serialization(format!("lockfile TOML decode: {err}")))?;
        if parsed.schema_version != LOCKFILE_SCHEMA_VERSION {
            return Err(CheckError::StoreIntegrity(format!(
                "unsupported lockfile schema version {} (expected {LOCKFILE_SCHEMA_VERSION})",
                parsed.schema_version
            )));
        }
        Ok(parsed)
    }

    /// Atomically writes this lockfile to `path` via temporary file and rename.
    ///
    /// # Errors
    /// Returns an error if serialization or filesystem persistence fails.
    pub fn save_atomic(&self, path: &Path) -> Result<(), CheckError> {
        let encoded = self.to_canonical_toml()?;
        atomic_write(path, encoded.as_bytes())
    }

    /// Loads and validates a lockfile from `path`.
    ///
    /// # Errors
    /// Returns an error if reading, parsing, or schema validation fails.
    pub fn load(path: &Path) -> Result<Self, CheckError> {
        let content = fs::read_to_string(path)?;
        Self::from_toml_str(&content)
    }

    /// Returns `true` when any section or entry records a non-zero reachable assumption count.
    #[must_use]
    pub fn has_reachable_assumptions(&self) -> bool {
        if self.run_assumptions.has_any()
            || self.coverage_assumptions.has_any()
            || self.compare_assumptions.has_any()
            || self.query_assumptions.has_any()
        {
            return true;
        }
        self.all_entries()
            .any(|entry| entry.assumptions.has_any())
    }

    /// Collects all content digests referenced by entries across all four lockfile sections.
    ///
    /// # Errors
    /// Returns an error if any recorded `artifact_digest` is not a valid 64-character hex digest.
    pub fn referenced_digests(&self) -> Result<BTreeSet<ContentDigest>, CheckError> {
        let mut digests = BTreeSet::new();
        for entry in self.all_entries() {
            if let Some(hex) = &entry.artifact_digest {
                digests.insert(parse_digest_hex(hex)?);
            }
        }
        Ok(digests)
    }

    /// Computes a deterministic structural diff against `candidate`.
    #[must_use]
    pub fn diff(&self, candidate: &Self) -> LockDiff {
        let assumptions_changed = self.run_assumptions != candidate.run_assumptions
            || self.coverage_assumptions != candidate.coverage_assumptions
            || self.compare_assumptions != candidate.compare_assumptions
            || self.query_assumptions != candidate.query_assumptions;
        LockDiff {
            run: diff_section(&self.run, &candidate.run),
            coverage: diff_section(&self.coverage, &candidate.coverage),
            compare: diff_section(&self.compare, &candidate.compare),
            query: diff_section(&self.query, &candidate.query),
            assumptions_changed,
        }
    }

    fn all_entries(&self) -> impl Iterator<Item = &LockVerdictEntry> {
        self.run
            .values()
            .chain(self.coverage.values())
            .chain(self.compare.values())
            .chain(self.query.values())
    }
}

fn diff_section(
    expected: &BTreeMap<String, LockVerdictEntry>,
    candidate: &BTreeMap<String, LockVerdictEntry>,
) -> LockSectionDiff {
    let mut diff = LockSectionDiff::default();
    for (key, expected_val) in expected {
        match candidate.get(key) {
            None => diff.removed.push(key.clone()),
            Some(candidate_val) if candidate_val != expected_val => diff.changed.push(key.clone()),
            Some(_) => {}
        }
    }
    for key in candidate.keys() {
        if !expected.contains_key(key) {
            diff.added.push(key.clone());
        }
    }
    diff
}

/// Mutable per-case step and poll hint persisted in `.kayo/hints.json`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseHint {
    /// Observed or suggested poll budget for this case.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub polls: Option<u64>,
    /// Observed or suggested rewrite step count for this case.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub steps: Option<u64>,
}

/// Mutable search budgets and fastest-killer ordering stored in `.kayo/hints.json`
/// so scheduling updates never dirty `flow-verdicts.lock` in version control.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HintsFile {
    /// Hints schema version.
    pub schema_version: u32,
    /// Per-case poll and step hints ordered lexicographically by case ID.
    #[serde(default)]
    pub cases: BTreeMap<CaseId, CaseHint>,
    /// Fastest killer case ordering per mutation or campaign target.
    #[serde(default)]
    pub fastest_killers: BTreeMap<String, Vec<CaseId>>,
}

impl Default for HintsFile {
    fn default() -> Self {
        Self {
            schema_version: HINTS_SCHEMA_VERSION,
            cases: BTreeMap::new(),
            fastest_killers: BTreeMap::new(),
        }
    }
}

impl HintsFile {
    /// Records or updates the poll/step hint for `case`.
    pub fn record_case_hint(&mut self, case: CaseId, hint: CaseHint) {
        self.cases.insert(case, hint);
    }

    /// Promotes `case` to the front of the fastest-killer list for `target` without duplicates.
    pub fn record_fastest_killer(&mut self, target: impl Into<String>, case: CaseId) {
        let list = self.fastest_killers.entry(target.into()).or_default();
        list.retain(|existing| existing != &case);
        list.insert(0, case);
    }

    /// Serializes this hints file to deterministic pretty-printed JSON.
    ///
    /// # Errors
    /// Returns an error if JSON serialization fails.
    pub fn to_canonical_json(&self) -> Result<String, CheckError> {
        serde_json::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("hints JSON encode: {err}")))
    }

    /// Parses and validates a hints file from JSON text.
    ///
    /// # Errors
    /// Returns an error if JSON parsing fails or the schema version is unsupported.
    pub fn from_json_str(input: &str) -> Result<Self, CheckError> {
        let parsed: Self = serde_json::from_str(input)
            .map_err(|err| CheckError::Serialization(format!("hints JSON decode: {err}")))?;
        if parsed.schema_version != HINTS_SCHEMA_VERSION {
            return Err(CheckError::StoreIntegrity(format!(
                "unsupported hints schema version {} (expected {HINTS_SCHEMA_VERSION})",
                parsed.schema_version
            )));
        }
        Ok(parsed)
    }

    /// Atomically writes this hints file to `path` via temporary file and rename.
    ///
    /// # Errors
    /// Returns an error if serialization or filesystem persistence fails.
    pub fn save_atomic(&self, path: &Path) -> Result<(), CheckError> {
        let encoded = self.to_canonical_json()?;
        atomic_write(path, encoded.as_bytes())
    }

    /// Loads and validates a hints file from `path`.
    ///
    /// # Errors
    /// Returns an error if reading, parsing, or schema validation fails.
    pub fn load(path: &Path) -> Result<Self, CheckError> {
        let content = fs::read_to_string(path)?;
        Self::from_json_str(&content)
    }
}

#[cfg(test)]
mod tests {
    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::{CaseHint, HintsFile, LockVerdictEntry, Lockfile, ReachableAssumptions};
    use crate::model::{CaseId, VerdictKind};

    #[test]
    fn lockfile_deterministic_toml_roundtrip_and_diff() {
        let dir = tempdir().expect("create tempdir");
        let path = dir.path().join(super::DEFAULT_LOCKFILE);
        let digest = ContentDigest::from_bytes([0xab_u8; 32]).to_string();

        let mut lock_a = Lockfile {
            coverage_assumptions: ReachableAssumptions {
                assumed_totals: 1,
                underspecified: 2,
            },
            ..Lockfile::default()
        };
        lock_a.run.insert(
            "case-b".to_owned(),
            LockVerdictEntry {
                verdict: VerdictKind::Waived,
                waiver_reason: Some("known edge case".to_owned()),
                artifact_digest: Some(digest.clone()),
                assumptions: ReachableAssumptions::default(),
            },
        );
        lock_a.run.insert(
            "case-a".to_owned(),
            LockVerdictEntry {
                verdict: VerdictKind::Pass,
                waiver_reason: None,
                artifact_digest: Some(digest),
                assumptions: ReachableAssumptions::default(),
            },
        );

        let mut lock_b = Lockfile {
            coverage_assumptions: lock_a.coverage_assumptions,
            ..Lockfile::default()
        };
        lock_b.run.insert(
            "case-a".to_owned(),
            lock_a.run.get("case-a").expect("case-a").clone(),
        );
        lock_b.run.insert(
            "case-b".to_owned(),
            lock_a.run.get("case-b").expect("case-b").clone(),
        );

        let toml_a = lock_a.to_canonical_toml().expect("encode lock_a");
        let toml_b = lock_b.to_canonical_toml().expect("encode lock_b");
        assert_eq!(toml_a, toml_b);

        lock_a.save_atomic(&path).expect("save lockfile");
        let loaded = Lockfile::load(&path).expect("load lockfile");
        assert_eq!(loaded, lock_a);
        assert!(loaded.has_reachable_assumptions());
        assert!(loaded.diff(&lock_a).is_empty());

        let digests = loaded.referenced_digests().expect("parse digests");
        assert_eq!(digests.len(), 1);
        assert!(digests.contains(&ContentDigest::from_bytes([0xab_u8; 32])));
    }

    #[test]
    fn hints_file_json_roundtrip_and_killer_ordering() {
        let dir = tempdir().expect("create tempdir");
        let path = dir.path().join(".kayo").join("hints.json");

        let mut hints = HintsFile::default();
        hints.record_case_hint(
            CaseId("case-beta".to_owned()),
            CaseHint {
                polls: Some(420),
                steps: Some(15),
            },
        );
        hints.record_fastest_killer("m001", CaseId("case-beta".to_owned()));
        hints.record_fastest_killer("m001", CaseId("case-alpha".to_owned()));
        hints.record_fastest_killer("m001", CaseId("case-beta".to_owned()));

        assert_eq!(
            hints.fastest_killers.get("m001"),
            Some(&vec![
                CaseId("case-beta".to_owned()),
                CaseId("case-alpha".to_owned()),
            ])
        );

        hints.save_atomic(&path).expect("save hints");
        let loaded = HintsFile::load(&path).expect("load hints");
        assert_eq!(loaded, hints);
    }
}
