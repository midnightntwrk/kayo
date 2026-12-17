//! Immutable [`RuntimeConfig`] with automatic semantic digests and [`RequestCacheKey`].

use std::sync::Arc;
use std::time::Duration;

use blake3::Hasher;
use kayo_kore::{ContentDigest, digest_pattern};
use serde::{Deserialize, Serialize};

use crate::external_hooks::ExternalHookRegistry;
use crate::request::{CoverageConfig, ExecutionBudget, ReadingPolicy, RunRequest, SearchMode};

const RUNTIME_CONFIG_DIGEST_DOMAIN: &[u8] = b"kayo-symbolic:v1:runtime-config";
const REQUEST_CACHE_KEY_DOMAIN: &[u8] = b"kayo-symbolic:v1:request-cache-key";

/// SMT solver configuration attached to a [`RuntimeConfig`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum SmtMode {
    /// Disable external SMT queries (equational and matching simplification only).
    #[default]
    Disabled,
    /// Enable Z3 with a deterministic resource limit and optional timeout in milliseconds.
    Z3 {
        /// Deterministic Z3 resource-unit limit (`rlimit`) for the initial attempt.
        rlimit: u32,
        /// Optional solver attempt timeout in milliseconds.
        timeout_ms: Option<u64>,
    },
}

/// Purely observational telemetry verbosity level excluded from semantic digests.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum TelemetryVerbosity {
    /// Emit no extra diagnostic telemetry.
    #[default]
    Silent,
    /// Emit high-level per-run summary telemetry.
    Summary,
    /// Emit detailed per-stage diagnostic telemetry.
    Detailed,
}

/// Purely observational settings excluded from [`RuntimeConfig::semantic_digest`] and cache keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub struct ObservationalConfig {
    /// Telemetry emission verbosity.
    pub telemetry_verbosity: TelemetryVerbosity,
    /// Optional wall-clock safety deadline applied when a request omits one.
    pub wall_deadline: Option<Duration>,
}

/// Consolidated immutable runtime configuration shared across engines via [`Arc`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuntimeConfig {
    /// Default reading policy used for requests unless overridden.
    pub default_reading_policy: ReadingPolicy,
    /// Default execution budget (only `max_steps` and `max_polls` enter semantic digests).
    pub default_budget: ExecutionBudget,
    /// SMT solver mode and deterministic resource limit.
    pub smt_mode: SmtMode,
    /// Enables internal invariant self-checking (`KAYO_SELF_CHECK`).
    pub self_check: bool,
    /// Purely observational knobs excluded from semantic digests and cache keys.
    pub observational: ObservationalConfig,
    /// Optional deterministic digest of registered external hooks (included in semantic digests).
    #[serde(default)]
    pub external_hooks_digest: Option<ContentDigest>,
}

impl Default for RuntimeConfig {
    fn default() -> Self {
        Self::new()
    }
}

impl RuntimeConfig {
    /// Creates a default proof-safe configuration with SMT disabled.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            default_reading_policy: ReadingPolicy::strict(),
            default_budget: ExecutionBudget::unbounded(),
            smt_mode: SmtMode::Disabled,
            self_check: false,
            observational: ObservationalConfig {
                telemetry_verbosity: TelemetryVerbosity::Silent,
                wall_deadline: None,
            },
            external_hooks_digest: None,
        }
    }

    /// Wraps this immutable configuration in an [`Arc`] for lock-free sharing across runs.
    #[must_use]
    pub fn into_arc(self) -> Arc<Self> {
        Arc::new(self)
    }

    /// Sets the default [`ReadingPolicy`].
    #[must_use]
    pub const fn with_reading_policy(mut self, policy: ReadingPolicy) -> Self {
        self.default_reading_policy = policy;
        self
    }

    /// Sets the default [`ExecutionBudget`].
    #[must_use]
    pub const fn with_budget(mut self, budget: ExecutionBudget) -> Self {
        self.default_budget = budget;
        self
    }

    /// Sets the [`SmtMode`].
    #[must_use]
    pub const fn with_smt_mode(mut self, smt_mode: SmtMode) -> Self {
        self.smt_mode = smt_mode;
        self
    }

    /// Enables or disables internal invariant self-checking.
    #[must_use]
    pub const fn with_self_check(mut self, self_check: bool) -> Self {
        self.self_check = self_check;
        self
    }

    /// Reads the `KAYO_SELF_CHECK` environment variable (`1`, `true`, `yes` enable self-check).
    #[must_use]
    pub fn with_self_check_from_env(mut self) -> Self {
        self.self_check = std::env::var("KAYO_SELF_CHECK").is_ok_and(|value| {
            let trimmed = value.trim();
            trimmed == "1"
                || trimmed.eq_ignore_ascii_case("true")
                || trimmed.eq_ignore_ascii_case("yes")
        });
        self
    }

    /// Sets observational settings (excluded from [`Self::semantic_digest`]).
    #[must_use]
    pub const fn with_observational(mut self, observational: ObservationalConfig) -> Self {
        self.observational = observational;
        self
    }

    /// Sets observational telemetry verbosity (excluded from [`Self::semantic_digest`]).
    #[must_use]
    pub const fn with_telemetry_verbosity(mut self, verbosity: TelemetryVerbosity) -> Self {
        self.observational.telemetry_verbosity = verbosity;
        self
    }

    /// Sets observational wall-clock safety deadline (excluded from [`Self::semantic_digest`]).
    #[must_use]
    pub const fn with_wall_deadline(mut self, deadline: Option<Duration>) -> Self {
        self.observational.wall_deadline = deadline;
        self
    }

    /// Sets the deterministic external-hook registry digest included in [`Self::semantic_digest`].
    #[must_use]
    pub const fn with_external_hooks_digest(mut self, digest: Option<ContentDigest>) -> Self {
        self.external_hooks_digest = digest;
        self
    }

    /// Records the deterministic digest of `registry` in [`Self::external_hooks_digest`] when
    /// `registry` is non-empty, or clears it when empty.
    #[must_use]
    pub fn with_external_hooks_registry(mut self, registry: &ExternalHookRegistry) -> Self {
        self.external_hooks_digest = if registry.is_empty() {
            None
        } else {
            Some(registry.content_digest())
        };
        self
    }

    /// Resolves the observational wall-clock deadline for a request.
    #[must_use]
    pub const fn effective_wall_deadline(&self, request_budget: ExecutionBudget) -> Option<Duration> {
        if let Some(deadline) = request_budget.wall_deadline {
            Some(deadline)
        } else if let Some(deadline) = self.default_budget.wall_deadline {
            Some(deadline)
        } else {
            self.observational.wall_deadline
        }
    }

    /// Resolves the deterministic execution budget for a request by merging defaults.
    #[must_use]
    pub const fn effective_budget(&self, request_budget: ExecutionBudget) -> ExecutionBudget {
        request_budget.merge_defaults(self.default_budget)
    }

    /// Computes the canonical BLAKE3 digest over all semantic execution knobs.
    ///
    /// Observational knobs (`observational.*` and `default_budget.wall_deadline`) are excluded so
    /// changing telemetry verbosity or wall-clock deadlines never drifts cache keys.
    #[must_use]
    pub fn semantic_digest(&self) -> ContentDigest {
        let mut hasher = new_domain_hasher(RUNTIME_CONFIG_DIGEST_DOMAIN);
        hash_reading_policy(&mut hasher, self.default_reading_policy);
        hash_deterministic_budget(&mut hasher, self.default_budget);
        hash_smt_mode(&mut hasher, self.smt_mode);
        hash_bool(&mut hasher, self.self_check);
        if let Some(ext_digest) = self.external_hooks_digest {
            hasher.update(&[1_u8]);
            hasher.update(ext_digest.as_bytes());
        } else {
            hasher.update(&[0_u8]);
        }
        finalize(&hasher)
    }
}

/// Content-addressed cache key for one symbolic execution request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct RequestCacheKey(ContentDigest);

impl RequestCacheKey {
    /// Computes the canonical BLAKE3 cache key digest for `(definition_digest, config, request)`.
    ///
    /// Excludes observational settings (`wall_deadline`, telemetry verbosity) so cache hits remain
    /// invariant across host deadlines and logging levels.
    #[must_use]
    pub fn compute(
        definition_digest: ContentDigest,
        config: &RuntimeConfig,
        request: &RunRequest,
    ) -> ContentDigest {
        let mut hasher = new_domain_hasher(REQUEST_CACHE_KEY_DOMAIN);
        hasher.update(definition_digest.as_bytes());
        hasher.update(config.semantic_digest().as_bytes());
        hasher.update(digest_pattern(&request.initial).as_bytes());
        hash_search_mode(&mut hasher, request.search_mode);
        hash_reading_policy(&mut hasher, request.reading_policy);
        hash_deterministic_budget(&mut hasher, request.budget);
        hash_coverage_option(&mut hasher, request.coverage);

        let match_count = u64::try_from(request.state_matches.len()).unwrap_or(u64::MAX);
        hasher.update(&match_count.to_le_bytes());
        for target in &request.state_matches {
            hasher.update(digest_pattern(target).as_bytes());
        }
        finalize(&hasher)
    }

    /// Computes and wraps a [`RequestCacheKey`].
    #[must_use]
    pub fn new(
        definition_digest: ContentDigest,
        config: &RuntimeConfig,
        request: &RunRequest,
    ) -> Self {
        Self(Self::compute(definition_digest, config, request))
    }

    /// Returns the underlying 256-bit [`ContentDigest`].
    #[must_use]
    pub const fn as_digest(self) -> ContentDigest {
        self.0
    }
}

fn new_domain_hasher(domain: &[u8]) -> Hasher {
    let mut hasher = Hasher::new();
    let len = u64::try_from(domain.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(domain);
    hasher
}

fn finalize(hasher: &Hasher) -> ContentDigest {
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

fn hash_bool(hasher: &mut Hasher, value: bool) {
    hasher.update(&[u8::from(value)]);
}

fn hash_option_u64(hasher: &mut Hasher, value: Option<u64>) {
    match value {
        None => {
            hasher.update(&[0]);
        }
        Some(n) => {
            hasher.update(&[1]);
            hasher.update(&n.to_le_bytes());
        }
    }
}

fn hash_reading_policy(hasher: &mut Hasher, policy: ReadingPolicy) {
    hash_bool(hasher, policy.allow_implementation_choice);
    hash_bool(hasher, policy.fail_on_open_reading);
}

fn hash_deterministic_budget(hasher: &mut Hasher, budget: ExecutionBudget) {
    hash_option_u64(hasher, budget.max_steps);
    hash_option_u64(hasher, budget.max_polls);
    hash_option_u64(hasher, budget.max_memory_bytes);
}

fn hash_smt_mode(hasher: &mut Hasher, smt_mode: SmtMode) {
    match smt_mode {
        SmtMode::Disabled => {
            hasher.update(&[0]);
        }
        SmtMode::Z3 { rlimit, timeout_ms } => {
            hasher.update(&[1]);
            hasher.update(&rlimit.to_le_bytes());
            hash_option_u64(hasher, timeout_ms);
        }
    }
}

fn hash_search_mode(hasher: &mut Hasher, search_mode: SearchMode) {
    let tag = match search_mode {
        SearchMode::SinglePath => 0_u8,
        SearchMode::FinalStates => 1_u8,
        SearchMode::AllStates => 2_u8,
    };
    hasher.update(&[tag]);
}

fn hash_coverage_option(hasher: &mut Hasher, coverage: Option<CoverageConfig>) {
    match coverage {
        None => {
            hasher.update(&[0]);
        }
        Some(cov) => {
            hasher.update(&[1]);
            hash_bool(hasher, cov.track_rule_hits);
            hash_bool(hasher, cov.track_consulted_buckets);
            hash_bool(hasher, cov.retain_trace);
            hash_bool(hasher, cov.profile_polls);
        }
    }
}
