#![forbid(unsafe_code)]
//! Content-addressed exploratory campaign receipts (`kayo fuzz`, `--cliffs`, `--crash-dst`,
//! `kayo refine`) and read-only freshness inspection for `kayo hillclimb`.
//!
//! Receipts are keyed by canonical World-1 semantic digest (`spec_world1_digest`) in
//! [`ArtifactCache`], never by git commit or wall-clock heuristics: formatting/comment edits leave
//! a receipt fresh, while any World-1 semantic edit immediately marks the prior receipt stale.

use std::fmt::Write as _;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::lang::cache::{
    ArtifactCache, CacheArtifactKind, CampaignLatestKey, CampaignReceiptKey, ToolchainId,
};
use crate::lang::compare::CompareLeg;

/// Schema identifier of [`CampaignReceipt`].
pub const CAMPAIGN_RECEIPT_SCHEMA: &str = "kayo.campaign.receipt/1";

/// Crash depth that a gated `crash-dst` campaign requires without an explicit `min_depth`.
///
/// Depth 2 is the smallest depth that crashes recovery itself.
pub const DEFAULT_MIN_CRASH_DEPTH: usize = 2;

/// Adapter that `kayo fuzz` runs, and that a `fuzz` campaign selects, without an explicit adapter.
pub const DEFAULT_FUZZ_ADAPTER: CompareLeg = CompareLeg::Native;

/// Exploratory or external verification campaign whose freshness `hillclimb` can attest via CAS.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CampaignKind {
    /// Stateful action-sequence differential fuzzing (`kayo fuzz`).
    Fuzz,
    /// Parametric input-scaling complexity cliff detection (`kayo fuzz --cliffs`).
    Cliffs,
    /// Crash-Refinement DST (`kayo fuzz --crash-dst`).
    CrashDst,
    /// Refinement adequacy & comparator check (`kayo refine`).
    Refine,
}

impl CampaignKind {
    /// Stable kebab-case identifier.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fuzz => "fuzz",
            Self::Cliffs => "cliffs",
            Self::CrashDst => "crash-dst",
            Self::Refine => "refine",
        }
    }

    /// Human-readable display label.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Fuzz => "Stateful Fuzzing (kayo fuzz)",
            Self::Cliffs => "Complexity Cliffs (kayo fuzz --cliffs)",
            Self::CrashDst => "Crash-Refinement DST (kayo fuzz --crash-dst)",
            Self::Refine => "Refinement Verification (kayo refine)",
        }
    }

    /// CLI command that refreshes this campaign for `target`.
    #[must_use]
    pub fn command_hint(self, target: &str) -> String {
        match self {
            Self::Fuzz => format!("kayo fuzz {target}"),
            Self::Cliffs => format!("kayo fuzz {target} --cliffs"),
            Self::CrashDst => format!("kayo fuzz {target} --crash-dst"),
            Self::Refine => format!("kayo refine {target}"),
        }
    }
}

/// Outcome recorded by one campaign invocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum CampaignStatus {
    /// Completed cleanly with zero findings.
    Clean,
    /// Found one or more concrete failures or cliffs.
    Findings {
        /// Number of findings or failing items reported.
        count: usize,
    },
    /// Completed without enough probes or verdicts to judge cleanly.
    Inconclusive,
}

/// Content-addressed attestation written to CAS when an exploratory campaign finishes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CampaignReceipt {
    /// Always [`CAMPAIGN_RECEIPT_SCHEMA`].
    pub schema: String,
    /// Campaign kind.
    pub kind: CampaignKind,
    /// Canonical World-1 semantic digest of the specification when the campaign ran.
    pub spec_world1_digest: String,
    /// Optional subject leg or adapter command name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub subject_or_adapter: Option<String>,
    /// Campaign outcome.
    pub status: CampaignStatus,
    /// Number of trials executed (for `fuzz`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trials: Option<usize>,
    /// Maximum step length per trial (for `fuzz`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub steps: Option<usize>,
    /// Seed used for deterministic search.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seed: Option<u64>,
    /// Worst observed scaling growth exponent in tenths (e.g. `15` = `1.5`, for `cliffs`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_exponent_tenths: Option<u32>,
    /// Maximum number of crashes in one run (for `crash-dst`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crash_depth: Option<usize>,
    /// Concise factual summary of the run.
    pub summary: String,
    /// Up to 5 concise finding or skip witness snippets from the run (informational).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub findings_preview: Vec<String>,
    /// Unix timestamp in seconds when recorded (informational only; never hashed into CAS keys).
    pub recorded_at_unix: u64,
}

/// Normalizes a World-1 semantic digest string to canonical bare lowercase hex, stripping any
/// `"blake3:"` prefix so `CoreProgram::semantic_digest` and `PackageView::world1_digest` always
/// hash identically across CAS keys.
#[must_use]
pub fn normalize_world1_digest(digest: &str) -> &str {
    let trimmed = digest.trim();
    trimmed.strip_prefix("blake3:").unwrap_or(trimmed)
}

/// Freshness of one campaign relative to the current specification's World-1 semantic digest.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CampaignFreshness {
    /// A receipt exists in CAS for the selected adapter and the exact current `spec_world1_digest`
    /// and Kayo toolchain.
    Fresh,
    /// A prior receipt exists for this project and the selected adapter, but the specification
    /// digest or toolchain changed.
    Stale,
    /// No receipt was found in CAS for this project and the selected adapter.
    NeverRun,
}

/// Reason why a prior campaign receipt is [`CampaignFreshness::Stale`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CampaignStaleReason {
    /// The specification's World-1 semantic digest changed since the last recorded run.
    SpecChanged,
    /// The specification is unchanged, but the running `kayo` binary / toolchain changed.
    ToolchainChanged,
}

/// Optional per-campaign gate thresholds declared under `[hillclimb.campaigns]` in `hillclimb.toml`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CampaignRequirement {
    /// Minimum trials required for `fuzz`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_trials: Option<usize>,
    /// Minimum steps per trace required for `fuzz`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_steps: Option<usize>,
    /// Maximum allowed growth exponent in tenths (e.g. `15` = `1.5`, for `cliffs`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_exponent_tenths: Option<u32>,
    /// Minimum crash depth required for `crash-dst`; [`DEFAULT_MIN_CRASH_DEPTH`] when absent.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_depth: Option<usize>,
    /// Adapter whose receipt satisfies `fuzz`; [`DEFAULT_FUZZ_ADAPTER`] when absent.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub adapter: Option<String>,
}

impl CampaignRequirement {
    /// Reason why no campaign run can satisfy this policy for `kind`.
    #[must_use]
    pub fn policy_error(&self, kind: CampaignKind) -> Option<String> {
        let adapter = self.adapter.as_deref()?;
        if kind != CampaignKind::Fuzz {
            return Some(format!(
                "`adapter` applies only to `fuzz`, not to `{}`",
                kind.as_str()
            ));
        }
        if adapter.trim().is_empty() {
            return Some("`adapter` is empty".to_owned());
        }
        matches!(
            CompareLeg::parse_name(adapter),
            Ok(CompareLeg::CoreEval | CompareLeg::Tooling)
        )
        .then(|| {
            format!(
                "adapter `{adapter}`: the reference is core-eval, so this leg gives no comparison"
            )
        })
    }
}

fn canonical_fuzz_adapter(text: &str) -> String {
    CompareLeg::parse_name(text).map_or_else(
        |_| text.split_whitespace().collect::<Vec<_>>().join(" "),
        |leg| leg.as_str().to_owned(),
    )
}

fn receipt_adapter(kind: CampaignKind, label: Option<&str>) -> Option<String> {
    label
        .filter(|_| kind == CampaignKind::Fuzz)
        .map(canonical_fuzz_adapter)
}

fn receipt_project_scope<'a>(adapter: Option<&str>, project_id: &'a str) -> Option<&'a str> {
    adapter
        .is_some_and(|label| CompareLeg::parse_name(label).is_err())
        .then_some(project_id)
}

fn adapter_command_hint(kind: CampaignKind, target: &str, adapter: Option<&str>) -> String {
    let base = kind.command_hint(target);
    match adapter {
        Some(label) if label != DEFAULT_FUZZ_ADAPTER.as_str() => {
            if CompareLeg::parse_name(label).is_ok() {
                format!("{base} --adapter {label}")
            } else {
                format!("{base} --adapter '{}'", label.replace('\'', r"'\''"))
            }
        }
        _ => base,
    }
}

/// Optional `[hillclimb.campaigns]` opt-in policy table in `hillclimb.toml`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CampaignRequirements {
    /// Require a fresh clean `kayo fuzz` receipt.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fuzz: Option<CampaignRequirement>,
    /// Require a fresh clean `kayo fuzz --cliffs` receipt.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cliffs: Option<CampaignRequirement>,
    /// Require a fresh clean `kayo fuzz --crash-dst` receipt.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crash_dst: Option<CampaignRequirement>,
    /// Require a fresh clean `kayo refine` receipt.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refine: Option<CampaignRequirement>,
}

impl CampaignRequirements {
    /// Returns the configured requirement for `kind`, if gated.
    #[must_use]
    pub const fn for_kind(&self, kind: CampaignKind) -> Option<&CampaignRequirement> {
        match kind {
            CampaignKind::Fuzz => self.fuzz.as_ref(),
            CampaignKind::Cliffs => self.cliffs.as_ref(),
            CampaignKind::CrashDst => self.crash_dst.as_ref(),
            CampaignKind::Refine => self.refine.as_ref(),
        }
    }

    /// True if at least one campaign is explicitly gated.
    #[must_use]
    pub const fn any_gated(&self) -> bool {
        self.fuzz.is_some()
            || self.cliffs.is_some()
            || self.crash_dst.is_some()
            || self.refine.is_some()
    }
}

/// Reconciled freshness and optional gate determination for one campaign on an audited spec.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CampaignFreshnessRow {
    /// Campaign kind.
    pub kind: CampaignKind,
    /// Why this campaign applies to the specification's IR (or manifest policy).
    pub applicable_reason: String,
    /// Whether `[hillclimb.campaigns]` explicitly gates this campaign.
    pub gated: bool,
    /// Freshness relative to the current `spec_world1_digest`.
    pub freshness: CampaignFreshness,
    /// When `freshness == CampaignFreshness::Stale`, distinguishes spec edits from `kayo` rebuilds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stale_reason: Option<CampaignStaleReason>,
    /// Whether this row satisfies its policy (always `true` when `!gated`).
    pub holds: bool,
    /// Most relevant CAS receipt (fresh receipt, or prior stale receipt when available).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub receipt: Option<CampaignReceipt>,
    /// Policy violations when `gated && !holds`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub violations: Vec<String>,
    /// Concrete command to run or refresh this campaign.
    pub command_hint: String,
}

/// Stable project identifier derived from a canonicalized manifest or entry path.
#[must_use]
pub fn canonical_project_id(path: &Path) -> String {
    let resolved = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    resolved.to_string_lossy().into_owned()
}

/// Current unix timestamp in seconds (best-effort; returns `0` before the unix epoch).
#[must_use]
pub fn now_unix_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

/// Writes `receipt` to `cache` under both the exact [`CampaignReceiptKey`] and the project-level
/// [`CampaignLatestKey`] of its adapter so future `hillclimb` runs detect staleness.
///
/// Errors are returned as strings so callers can treat receipt persistence as best-effort.
///
/// # Errors
/// Returns a diagnostic message if JSON serialization or CAS storage fails.
pub fn record_campaign_receipt(
    cache: &dyn ArtifactCache,
    toolchain: ToolchainId,
    project_id: &str,
    receipt: &CampaignReceipt,
) -> Result<(), String> {
    let mut normalized = receipt.clone();
    normalize_world1_digest(&receipt.spec_world1_digest)
        .clone_into(&mut normalized.spec_world1_digest);
    let bytes = serde_json::to_vec(&normalized).map_err(|e| format!("serialize receipt: {e}"))?;
    let digest = cache
        .put_blob(
            CacheArtifactKind::OutcomeRecord,
            CampaignReceiptKey::SCHEMA,
            &[],
            &bytes,
        )
        .map_err(|e| format!("put campaign receipt blob: {e}"))?;
    let adapter = receipt_adapter(normalized.kind, normalized.subject_or_adapter.as_deref());
    let exact = CampaignReceiptKey {
        kind: normalized.kind.as_str(),
        spec_world1_digest: &normalized.spec_world1_digest,
        adapter: adapter.as_deref(),
        project_scope: receipt_project_scope(adapter.as_deref(), project_id),
    }
    .to_cache_key(toolchain.clone());
    cache
        .put_ref(CampaignReceiptKey::DOMAIN, &exact, digest)
        .map_err(|e| format!("put campaign receipt ref: {e}"))?;
    let latest = CampaignLatestKey {
        kind: normalized.kind.as_str(),
        project_id,
        adapter: adapter.as_deref(),
    }
    .to_cache_key(toolchain);
    cache
        .put_ref(CampaignLatestKey::DOMAIN, &latest, digest)
        .map_err(|e| format!("put campaign latest ref: {e}"))?;
    Ok(())
}

fn read_receipt(
    cache: &dyn ArtifactCache,
    domain: &str,
    key: &crate::lang::cache::CacheKey,
) -> Option<CampaignReceipt> {
    let digest = cache.get_ref(domain, key).ok()??;
    let blob = cache.get_blob(&digest).ok()??;
    let receipt: CampaignReceipt = serde_json::from_slice(&blob.payload).ok()?;
    (receipt.schema == CAMPAIGN_RECEIPT_SCHEMA).then_some(receipt)
}

/// Inspects CAS freshness (read-only) for every applicable or gated campaign.
#[must_use]
pub fn inspect_campaign_freshness(
    cache: Option<&dyn ArtifactCache>,
    toolchain: &ToolchainId,
    project_id: &str,
    spec_world1_digest: &str,
    target_display: &str,
    applicable: &[(CampaignKind, String)],
    requirements: &CampaignRequirements,
) -> Vec<CampaignFreshnessRow> {
    let mut ordered: Vec<(CampaignKind, String)> = applicable.to_vec();
    for kind in [
        CampaignKind::Fuzz,
        CampaignKind::Cliffs,
        CampaignKind::CrashDst,
        CampaignKind::Refine,
    ] {
        if requirements.for_kind(kind).is_some() && !ordered.iter().any(|(k, _)| *k == kind) {
            ordered.push((kind, "configured in [hillclimb.campaigns]".to_owned()));
        }
    }
    let canonical_digest = normalize_world1_digest(spec_world1_digest);
    let mut rows = Vec::with_capacity(ordered.len());
    for (kind, mut reason) in ordered {
        let req = requirements.for_kind(kind);
        let gated = req.is_some();
        let policy_error = req.and_then(|r| r.policy_error(kind));
        let adapter = if policy_error.is_some() {
            None
        } else {
            let selected = req
                .and_then(|r| r.adapter.as_deref())
                .unwrap_or(DEFAULT_FUZZ_ADAPTER.as_str());
            receipt_adapter(kind, Some(selected))
        };
        if let Some(label) = &adapter {
            let _ = write!(reason, "; adapter `{label}`");
        }
        let (freshness, stale_reason, receipt) = match cache.filter(|_| policy_error.is_none()) {
            Some(store) => {
                let exact_key = CampaignReceiptKey {
                    kind: kind.as_str(),
                    spec_world1_digest: canonical_digest,
                    adapter: adapter.as_deref(),
                    project_scope: receipt_project_scope(adapter.as_deref(), project_id),
                }
                .to_cache_key(toolchain.clone());
                if let Some(r) = read_receipt(store, CampaignReceiptKey::DOMAIN, &exact_key) {
                    (CampaignFreshness::Fresh, None, Some(r))
                } else {
                    let latest_key = CampaignLatestKey {
                        kind: kind.as_str(),
                        project_id,
                        adapter: adapter.as_deref(),
                    }
                    .to_cache_key(toolchain.clone());
                    match read_receipt(store, CampaignLatestKey::DOMAIN, &latest_key) {
                        Some(prior) => {
                            let why = if normalize_world1_digest(&prior.spec_world1_digest)
                                == canonical_digest
                            {
                                CampaignStaleReason::ToolchainChanged
                            } else {
                                CampaignStaleReason::SpecChanged
                            };
                            (CampaignFreshness::Stale, Some(why), Some(prior))
                        }
                        None => (CampaignFreshness::NeverRun, None, None),
                    }
                }
            }
            None => (CampaignFreshness::NeverRun, None, None),
        };
        let mut violations = Vec::new();
        if let Some(error) = policy_error {
            violations.push(error);
        } else if let Some(req) = req {
            evaluate_requirement(
                kind,
                adapter.as_deref(),
                freshness,
                stale_reason,
                receipt.as_ref(),
                req,
                &mut violations,
            );
        }
        let holds = !gated || violations.is_empty();
        rows.push(CampaignFreshnessRow {
            kind,
            applicable_reason: reason,
            gated,
            freshness,
            stale_reason,
            holds,
            receipt,
            violations,
            command_hint: adapter_command_hint(kind, target_display, adapter.as_deref()),
        });
    }
    rows
}

fn evaluate_requirement(
    kind: CampaignKind,
    adapter: Option<&str>,
    freshness: CampaignFreshness,
    stale_reason: Option<CampaignStaleReason>,
    receipt: Option<&CampaignReceipt>,
    req: &CampaignRequirement,
    violations: &mut Vec<String>,
) {
    let subject = adapter.map_or_else(
        || format!("`{}`", kind.as_str()),
        |label| format!("`{}` with adapter `{label}`", kind.as_str()),
    );
    match freshness {
        CampaignFreshness::NeverRun => {
            violations.push(format!("no CAS receipt recorded for {subject}"));
            return;
        }
        CampaignFreshness::Stale => {
            let reason_txt = match stale_reason {
                Some(CampaignStaleReason::ToolchainChanged) => "Kayo toolchain binary changed",
                Some(CampaignStaleReason::SpecChanged) | None => {
                    "specification World-1 digest changed"
                }
            };
            let mut msg = format!("{subject} receipt is stale ({reason_txt})");
            if let Some(r) = receipt {
                let norm = normalize_world1_digest(&r.spec_world1_digest);
                let short = &norm[..norm.len().min(12)];
                let _ = write!(msg, "; last ran on digest `{short}`");
            }
            violations.push(msg);
            return;
        }
        CampaignFreshness::Fresh => {}
    }
    let Some(r) = receipt else {
        violations.push("freshness missing receipt".to_owned());
        return;
    };
    match &r.status {
        CampaignStatus::Clean => {}
        CampaignStatus::Findings { count } => violations.push(format!(
            "{subject} reported {count} finding(s): {}",
            r.summary
        )),
        CampaignStatus::Inconclusive => {
            violations.push(format!("{subject} was inconclusive: {}", r.summary));
        }
    }
    if let Some(min_trials) = req.min_trials
        && r.trials.unwrap_or(0) < min_trials
    {
        violations.push(format!(
            "ran {} trial(s), policy requires at least {min_trials}",
            r.trials.unwrap_or(0)
        ));
    }
    if let Some(min_steps) = req.min_steps
        && r.steps.unwrap_or(0) < min_steps
    {
        violations.push(format!(
            "ran max {} step(s), policy requires at least {min_steps}",
            r.steps.unwrap_or(0)
        ));
    }
    if kind == CampaignKind::CrashDst {
        let depth = r.crash_depth.unwrap_or(0);
        let min_depth = req.min_depth.unwrap_or(DEFAULT_MIN_CRASH_DEPTH);
        if depth < min_depth {
            violations.push(format!(
                "ran to crash depth {depth}, policy requires at least {min_depth} (`--crash-depth {min_depth}`)"
            ));
        }
    }
    if let Some(max_exp) = req.max_exponent_tenths
        && let Some(obs) = r.max_exponent_tenths
        && obs > max_exp
    {
        violations.push(format!(
            "observed growth exponent {}.{} exceeds policy max {}.{}",
            obs / 10,
            obs % 10,
            max_exp / 10,
            max_exp % 10
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::cache::MemoryCache;

    fn sample_receipt(kind: CampaignKind, digest: &str, status: CampaignStatus) -> CampaignReceipt {
        CampaignReceipt {
            schema: CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
            kind,
            spec_world1_digest: digest.to_owned(),
            subject_or_adapter: Some("native".to_owned()),
            status,
            trials: Some(100),
            steps: Some(50),
            seed: Some(0),
            max_exponent_tenths: Some(12),
            crash_depth: None,
            summary: "100 trials x 50 steps, 0 findings".to_owned(),
            findings_preview: Vec::new(),
            recorded_at_unix: 1_700_000_000,
        }
    }

    #[test]
    fn crash_dst_keeps_its_serialized_identity() {
        let kind = CampaignKind::CrashDst;
        assert_eq!(kind.as_str(), "crash-dst");
        assert_eq!(serde_json::to_string(&kind).expect("JSON"), "\"crash-dst\"");
        assert_eq!(kind.label(), "Crash-Refinement DST (kayo fuzz --crash-dst)");
        assert_eq!(CAMPAIGN_RECEIPT_SCHEMA, "kayo.campaign.receipt/1");
    }

    #[test]
    fn latest_key_is_persistable_and_distinguishes_prefix_normalized_fresh_toolchain_and_spec_stale() {
        let key = CampaignLatestKey {
            kind: "fuzz",
            project_id: "/proj/hillclimb.toml",
            adapter: Some("native"),
        }
        .to_cache_key(ToolchainId::ephemeral());
        assert!(
            key.toolchain.is_persistable(),
            "CampaignLatestKey must be persistable so DiskCasStore writes and reads stale pointers"
        );

        let cache = MemoryCache::new();
        let tc1 = ToolchainId {
            exe_digest: "1".repeat(64),
            ..ToolchainId::ephemeral()
        };
        let tc2 = ToolchainId {
            exe_digest: "2".repeat(64),
            ..ToolchainId::ephemeral()
        };
        let applicable = vec![(CampaignKind::Refine, "has refinement".to_owned())];
        let reqs = CampaignRequirements::default();

        // Record with `blake3:` prefix (as PackageView::world1_digest formats it).
        let receipt = sample_receipt(
            CampaignKind::Refine,
            "blake3:abcdef0123456789",
            CampaignStatus::Clean,
        );
        record_campaign_receipt(&cache, tc1.clone(), "/proj", &receipt).expect("record");

        // Inspect with bare hex (as CoreProgram::semantic_digest formats it) -> Fresh!
        let fresh = inspect_campaign_freshness(
            Some(&cache),
            &tc1,
            "/proj",
            "abcdef0123456789",
            "hillclimb.toml",
            &applicable,
            &reqs,
        );
        assert_eq!(fresh[0].freshness, CampaignFreshness::Fresh);
        assert_eq!(fresh[0].stale_reason, None);

        // Same spec digest, rebuilt kayo binary -> Stale(ToolchainChanged)!
        let tc_stale = inspect_campaign_freshness(
            Some(&cache),
            &tc2,
            "/proj",
            "abcdef0123456789",
            "hillclimb.toml",
            &applicable,
            &reqs,
        );
        assert_eq!(tc_stale[0].freshness, CampaignFreshness::Stale);
        assert_eq!(
            tc_stale[0].stale_reason,
            Some(CampaignStaleReason::ToolchainChanged)
        );

        // Different spec digest, same kayo binary -> Stale(SpecChanged)!
        let spec_stale = inspect_campaign_freshness(
            Some(&cache),
            &tc1,
            "/proj",
            "fedcba9876543210",
            "hillclimb.toml",
            &applicable,
            &reqs,
        );
        assert_eq!(spec_stale[0].freshness, CampaignFreshness::Stale);
        assert_eq!(
            spec_stale[0].stale_reason,
            Some(CampaignStaleReason::SpecChanged)
        );
    }

    #[test]
    fn freshness_transitions_from_never_run_to_fresh_to_stale_on_digest_change() {
        let cache = MemoryCache::new();
        let tc = ToolchainId::current();
        let applicable = vec![(CampaignKind::Fuzz, "has machine".to_owned())];
        let reqs = CampaignRequirements {
            fuzz: Some(CampaignRequirement {
                min_trials: Some(50),
                min_steps: Some(20),
                ..CampaignRequirement::default()
            }),
            ..CampaignRequirements::default()
        };

        let before = inspect_campaign_freshness(
            Some(&cache),
            &tc,
            "/proj/hillclimb.toml",
            "digest-v1",
            "hillclimb.toml",
            &applicable,
            &reqs,
        );
        assert_eq!(before.len(), 1);
        assert_eq!(before[0].freshness, CampaignFreshness::NeverRun);
        assert!(!before[0].holds);

        let receipt = sample_receipt(CampaignKind::Fuzz, "digest-v1", CampaignStatus::Clean);
        record_campaign_receipt(&cache, tc.clone(), "/proj/hillclimb.toml", &receipt)
            .expect("record");

        let fresh = inspect_campaign_freshness(
            Some(&cache),
            &tc,
            "/proj/hillclimb.toml",
            "digest-v1",
            "hillclimb.toml",
            &applicable,
            &reqs,
        );
        assert_eq!(fresh[0].freshness, CampaignFreshness::Fresh);
        assert!(fresh[0].holds, "{:?}", fresh[0].violations);

        let stale = inspect_campaign_freshness(
            Some(&cache),
            &tc,
            "/proj/hillclimb.toml",
            "digest-v2",
            "hillclimb.toml",
            &applicable,
            &reqs,
        );
        assert_eq!(stale[0].freshness, CampaignFreshness::Stale);
        assert!(!stale[0].holds);
        assert_eq!(
            stale[0]
                .receipt
                .as_ref()
                .map(|r| r.spec_world1_digest.as_str()),
            Some("digest-v1")
        );
    }

    #[test]
    fn enforces_min_trials_and_max_exponent_and_leaves_ungated_advisory() {
        let cache = MemoryCache::new();
        let tc = ToolchainId::current();
        let fuzz = sample_receipt(CampaignKind::Fuzz, "d1", CampaignStatus::Clean);
        let cliffs = CampaignReceipt {
            kind: CampaignKind::Cliffs,
            max_exponent_tenths: Some(21),
            summary: "max growth exponent 2.1".to_owned(),
            ..fuzz.clone()
        };
        record_campaign_receipt(&cache, tc.clone(), "/p", &fuzz).expect("fuzz");
        record_campaign_receipt(&cache, tc.clone(), "/p", &cliffs).expect("cliffs");

        let applicable = vec![
            (CampaignKind::Fuzz, "has machine".to_owned()),
            (CampaignKind::Cliffs, "has fns".to_owned()),
        ];
        let ungated = inspect_campaign_freshness(
            Some(&cache),
            &tc,
            "/p",
            "d1",
            "hillclimb.toml",
            &applicable,
            &CampaignRequirements::default(),
        );
        assert!(ungated.iter().all(|r| !r.gated && r.holds));

        let gated_reqs = CampaignRequirements {
            fuzz: Some(CampaignRequirement {
                min_trials: Some(200),
                ..CampaignRequirement::default()
            }),
            cliffs: Some(CampaignRequirement {
                max_exponent_tenths: Some(15),
                ..CampaignRequirement::default()
            }),
            ..CampaignRequirements::default()
        };
        let gated = inspect_campaign_freshness(
            Some(&cache),
            &tc,
            "/p",
            "d1",
            "hillclimb.toml",
            &applicable,
            &gated_reqs,
        );
        assert!(!gated[0].holds);
        assert!(gated[0].violations[0].contains("200"));
        assert!(!gated[1].holds);
        assert!(gated[1].violations[0].contains("2.1"));
    }

    #[test]
    fn gated_crash_dst_requires_depth_two_unless_min_depth_is_declared() {
        let holds = |crash_depth, min_depth| {
            let cache = MemoryCache::new();
            let tc = ToolchainId::current();
            let receipt = CampaignReceipt {
                crash_depth,
                ..sample_receipt(CampaignKind::CrashDst, "d1", CampaignStatus::Clean)
            };
            record_campaign_receipt(&cache, tc.clone(), "/p", &receipt).expect("record");
            let reqs = CampaignRequirements {
                crash_dst: Some(CampaignRequirement {
                    min_depth,
                    ..CampaignRequirement::default()
                }),
                ..CampaignRequirements::default()
            };
            let rows = inspect_campaign_freshness(Some(&cache), &tc, "/p", "d1", "t", &[], &reqs);
            assert_eq!(rows[0].freshness, CampaignFreshness::Fresh);
            if let [violation] = &rows[0].violations[..] {
                assert!(violation.contains("policy requires at least"), "{violation}");
            }
            rows[0].holds
        };
        assert!(!holds(None, None));
        assert!(!holds(Some(1), None));
        assert!(holds(Some(2), None));
        assert!(holds(Some(3), None));
        assert!(holds(Some(1), Some(1)));
        assert!(!holds(Some(2), Some(3)));
    }

    #[test]
    fn receipts_and_requirements_without_a_depth_still_parse() {
        let receipt = sample_receipt(CampaignKind::CrashDst, "d1", CampaignStatus::Clean);
        let json = serde_json::to_value(&receipt).expect("JSON");
        assert!(json.get("crash_depth").is_none());
        assert_eq!(serde_json::from_value::<CampaignReceipt>(json).expect("receipt"), receipt);
        let empty: CampaignRequirement = serde_json::from_str("{}").expect("requirement");
        assert_eq!(empty, CampaignRequirement::default());
    }

    fn record_fuzz(
        cache: &MemoryCache,
        project: &str,
        adapter: &str,
        digest: &str,
        status: CampaignStatus,
    ) {
        let receipt = CampaignReceipt {
            subject_or_adapter: Some(adapter.to_owned()),
            ..sample_receipt(CampaignKind::Fuzz, digest, status)
        };
        record_campaign_receipt(cache, ToolchainId::current(), project, &receipt).expect("record");
    }

    fn fuzz_row(
        cache: &MemoryCache,
        project: &str,
        digest: &str,
        requirement: Option<CampaignRequirement>,
    ) -> CampaignFreshnessRow {
        let requirements = CampaignRequirements {
            fuzz: requirement,
            ..CampaignRequirements::default()
        };
        inspect_campaign_freshness(
            Some(cache),
            &ToolchainId::current(),
            project,
            digest,
            "t",
            &[(CampaignKind::Fuzz, "has machine".to_owned())],
            &requirements,
        )
        .remove(0)
    }

    const FINDINGS: CampaignStatus = CampaignStatus::Findings { count: 1 };

    #[test]
    fn fuzz_receipts_of_two_adapters_do_not_satisfy_or_overwrite_each_other() {
        let cache = MemoryCache::new();
        let gate = || fuzz_row(&cache, "/p", "d1", Some(CampaignRequirement::default()));
        record_fuzz(&cache, "/p", "wasm", "d1", CampaignStatus::Clean);
        let row = gate();
        assert_eq!(row.freshness, CampaignFreshness::NeverRun);
        assert!(!row.holds);

        record_fuzz(&cache, "/p", "native", "d1", FINDINGS);
        record_fuzz(&cache, "/p", "wasm", "d1", CampaignStatus::Clean);
        let row = gate();
        assert_eq!(row.freshness, CampaignFreshness::Fresh);
        assert_eq!(row.receipt.expect("receipt").status, FINDINGS);
        assert!(!row.holds);
    }

    #[test]
    fn latest_receipt_of_another_adapter_is_not_stale_evidence() {
        let cache = MemoryCache::new();
        record_fuzz(&cache, "/p", "native", "d1", CampaignStatus::Clean);
        record_fuzz(&cache, "/p", "wasm", "d2", CampaignStatus::Clean);
        let row = fuzz_row(&cache, "/p", "d2", Some(CampaignRequirement::default()));
        assert_eq!(row.freshness, CampaignFreshness::Stale);
        assert_eq!(row.stale_reason, Some(CampaignStaleReason::SpecChanged));
        let prior = row.receipt.expect("receipt");
        assert_eq!(prior.spec_world1_digest, "d1");
        assert_eq!(prior.subject_or_adapter.as_deref(), Some("native"));
    }

    fn select(adapter: &str) -> CampaignRequirement {
        CampaignRequirement {
            adapter: Some(adapter.to_owned()),
            ..CampaignRequirement::default()
        }
    }

    #[test]
    fn policy_adapter_selects_its_own_receipt() {
        let cache = MemoryCache::new();
        let holds = |requirement| fuzz_row(&cache, "/p", "d1", requirement).holds;
        let native = || Some(CampaignRequirement::default());

        record_fuzz(&cache, "/p", "native", "d1", FINDINGS);
        record_fuzz(&cache, "/p", "wasm", "d1", CampaignStatus::Clean);
        assert!(holds(Some(select("wasm"))));
        assert!(!holds(native()));

        record_fuzz(&cache, "/p", "wasm", "d1", FINDINGS);
        record_fuzz(&cache, "/p", "native", "d1", CampaignStatus::Clean);
        assert!(!holds(Some(select("wasm"))));
        assert!(holds(native()));
        assert!(holds(Some(select("rust"))));
        assert!(holds(Some(select("a3"))));
    }

    #[test]
    fn command_adapter_receipts_are_scoped_to_their_project() {
        let cache = MemoryCache::new();
        record_fuzz(&cache, "/a", "./adapter", "d1", CampaignStatus::Clean);
        let other = fuzz_row(&cache, "/b", "d1", Some(select("./adapter")));
        assert_eq!(other.freshness, CampaignFreshness::NeverRun);
        assert!(!other.holds);

        record_fuzz(&cache, "/b", "./adapter", "d1", FINDINGS);
        let own = fuzz_row(&cache, "/a", "d1", Some(select("./adapter")));
        assert_eq!(own.freshness, CampaignFreshness::Fresh);
        assert!(own.holds, "{:?}", own.violations);

        record_fuzz(&cache, "/a", "native", "d1", CampaignStatus::Clean);
        let leg = fuzz_row(&cache, "/b", "d1", Some(select("native")));
        assert_eq!(leg.freshness, CampaignFreshness::Fresh);
    }

    #[test]
    fn adapter_policies_that_no_run_can_satisfy_are_violations() {
        let cache = MemoryCache::new();
        let check = |kind, adapter: &str| {
            let receipt = CampaignReceipt {
                subject_or_adapter: Some(adapter.to_owned()),
                crash_depth: Some(DEFAULT_MIN_CRASH_DEPTH),
                ..sample_receipt(kind, "d1", CampaignStatus::Clean)
            };
            let tc = ToolchainId::current();
            record_campaign_receipt(&cache, tc.clone(), "/p", &receipt).expect("record");
            let mut requirements = CampaignRequirements::default();
            let slot = match kind {
                CampaignKind::Fuzz => &mut requirements.fuzz,
                CampaignKind::Cliffs => &mut requirements.cliffs,
                CampaignKind::CrashDst => &mut requirements.crash_dst,
                CampaignKind::Refine => &mut requirements.refine,
            };
            *slot = Some(select(adapter));
            let row = inspect_campaign_freshness(
                Some(&cache),
                &tc,
                "/p",
                "d1",
                "t",
                &[],
                &requirements,
            )
            .remove(0);
            assert_eq!(row.freshness, CampaignFreshness::NeverRun, "{adapter:?}");
            assert!(!row.holds, "{adapter:?}");
            assert_eq!(row.violations.len(), 1, "{:?}", row.violations);
            assert_eq!(row.command_hint, kind.command_hint("t"));
        };
        for adapter in ["", " ", "core-eval", "core_eval", "a1", "tooling", "a5"] {
            check(CampaignKind::Fuzz, adapter);
        }
        for kind in [
            CampaignKind::Cliffs,
            CampaignKind::CrashDst,
            CampaignKind::Refine,
        ] {
            check(kind, "native");
        }
    }

    #[test]
    fn fuzz_rows_name_the_selected_adapter() {
        let cache = MemoryCache::new();
        record_fuzz(&cache, "/p", "wasm", "d1", FINDINGS);
        let ungated = fuzz_row(&cache, "/p", "d1", None);
        assert_eq!(ungated.freshness, CampaignFreshness::NeverRun);
        assert!(ungated.holds);
        assert_eq!(ungated.applicable_reason, "has machine; adapter `native`");
        assert_eq!(ungated.command_hint, "kayo fuzz t");

        for (adapter, hint) in [
            ("native", "kayo fuzz t"),
            ("lean", "kayo fuzz t --adapter lean"),
            ("wasm", "kayo fuzz t --adapter 'wasm'"),
            ("python3 it's.py", r"kayo fuzz t --adapter 'python3 it'\''s.py'"),
        ] {
            let row = fuzz_row(&cache, "/q", "d1", Some(select(adapter)));
            assert_eq!(row.command_hint, hint);
            let [violation] = &row.violations[..] else {
                panic!("{:?}", row.violations);
            };
            assert!(violation.contains(adapter), "{violation}");
        }
    }
}
