//! Orthogonal execution request, reading policy, budget, coverage, and outcome contracts.

use std::collections::BTreeMap;
use std::time::Duration;

use kayo_kore::Pattern;
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Explicit policy governing nondeterministic or implementation-choice readings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub struct ReadingPolicy {
    /// Whether implementation-chosen tie-breaking readings are permitted.
    pub allow_implementation_choice: bool,
    /// Whether open symbolic readings should abort rather than branch.
    pub fail_on_open_reading: bool,
}

impl ReadingPolicy {
    /// Proof-safe strict reading policy disallowing implementation-chosen readings.
    #[must_use]
    pub const fn strict() -> Self {
        Self {
            allow_implementation_choice: false,
            fail_on_open_reading: false,
        }
    }

    /// Strict reading policy that also aborts immediately when encountering an open reading.
    #[must_use]
    pub const fn strict_abort_open() -> Self {
        Self {
            allow_implementation_choice: false,
            fail_on_open_reading: true,
        }
    }

    /// Permissive execution policy allowing implementation-chosen readings.
    #[must_use]
    pub const fn permissive() -> Self {
        Self {
            allow_implementation_choice: true,
            fail_on_open_reading: false,
        }
    }

    /// Returns `true` when this policy is sound for proof and simplification contexts.
    #[must_use]
    pub const fn is_proof_safe(self) -> bool {
        !self.allow_implementation_choice
    }

    /// Validates that this policy disallows implementation-chosen readings.
    ///
    /// # Errors
    /// Returns [`SymbolicError::InvalidRequest`] if `allow_implementation_choice` is `true`.
    pub fn require_proof_safe(self) -> Result<Self, SymbolicError> {
        if self.is_proof_safe() {
            Ok(self)
        } else {
            Err(SymbolicError::InvalidRequest(
                "implementation-chosen readings are forbidden in proof and simplification contexts"
                    .to_owned(),
            ))
        }
    }
}

/// Deterministic work budget for a symbolic execution request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub struct ExecutionBudget {
    /// Optional deterministic maximum number of rewrite steps.
    pub max_steps: Option<u64>,
    /// Optional deterministic maximum number of simplification/matching polls.
    pub max_polls: Option<u64>,
    /// Optional deterministic maximum cumulative heap bytes allocated per run.
    #[serde(default)]
    pub max_memory_bytes: Option<u64>,
    /// Optional wall-clock safety deadline (outside semantic cache keys).
    pub wall_deadline: Option<Duration>,
}

impl ExecutionBudget {
    /// Returns an unbounded execution budget.
    #[must_use]
    pub const fn unbounded() -> Self {
        Self {
            max_steps: None,
            max_polls: None,
            max_memory_bytes: None,
            wall_deadline: None,
        }
    }

    /// Sets the deterministic maximum rewrite step count.
    #[must_use]
    pub const fn with_max_steps(mut self, max_steps: u64) -> Self {
        self.max_steps = Some(max_steps);
        self
    }

    /// Sets the deterministic maximum matching/simplification poll count.
    #[must_use]
    pub const fn with_max_polls(mut self, max_polls: u64) -> Self {
        self.max_polls = Some(max_polls);
        self
    }

    /// Sets the deterministic maximum host memory budget in bytes.
    #[must_use]
    pub const fn with_max_memory_bytes(mut self, max_memory_bytes: u64) -> Self {
        self.max_memory_bytes = Some(max_memory_bytes);
        self
    }

    /// Sets the observational wall-clock safety deadline.
    #[must_use]
    pub const fn with_wall_deadline(mut self, wall_deadline: Duration) -> Self {
        self.wall_deadline = Some(wall_deadline);
        self
    }

    /// Fills any unset fields in `self` from `defaults`.
    #[must_use]
    pub const fn merge_defaults(self, defaults: Self) -> Self {
        Self {
            max_steps: match self.max_steps {
                Some(steps) => Some(steps),
                None => defaults.max_steps,
            },
            max_polls: match self.max_polls {
                Some(polls) => Some(polls),
                None => defaults.max_polls,
            },
            max_memory_bytes: match self.max_memory_bytes {
                Some(bytes) => Some(bytes),
                None => defaults.max_memory_bytes,
            },
            wall_deadline: match self.wall_deadline {
                Some(deadline) => Some(deadline),
                None => defaults.wall_deadline,
            },
        }
    }
}

/// Optional rule-coverage, poll-profiling, and trace-retention controls attached to a [`RunRequest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "orthogonal opt-in telemetry/coverage toggles on RunRequest"
)]
pub struct CoverageConfig {
    /// Record dense rule-hit counts during execution.
    pub track_rule_hits: bool,
    /// Record consulted rule buckets for sound dependency-tracked pruning.
    pub track_consulted_buckets: bool,
    /// Retain intermediate step states (disabled by default to avoid unbounded memory growth).
    pub retain_trace: bool,
    /// Collect per-symbol and per-rule poll attribution (disabled by default for zero overhead).
    #[serde(default)]
    pub profile_polls: bool,
}

impl CoverageConfig {
    /// Enables dense rule-hit tracking without retaining intermediate states.
    #[must_use]
    pub const fn rule_hits_only() -> Self {
        Self {
            track_rule_hits: true,
            track_consulted_buckets: false,
            retain_trace: false,
            profile_polls: false,
        }
    }

    /// Enables rule-hit and consulted-bucket tracking for sound incremental pruning.
    #[must_use]
    pub const fn pruning_summary() -> Self {
        Self {
            track_rule_hits: true,
            track_consulted_buckets: true,
            retain_trace: false,
            profile_polls: false,
        }
    }

    /// Enables or disables retention of intermediate step states.
    #[must_use]
    pub const fn with_retain_trace(mut self, retain_trace: bool) -> Self {
        self.retain_trace = retain_trace;
        self
    }

    /// Enables or disables per-symbol and per-rule poll attribution profiling.
    #[must_use]
    pub const fn with_profile_polls(mut self, profile_polls: bool) -> Self {
        self.profile_polls = profile_polls;
        self
    }

    /// Returns `true` when any coverage, profiling, or trace collection flag is enabled.
    #[must_use]
    pub const fn is_enabled(self) -> bool {
        self.track_rule_hits
            || self.track_consulted_buckets
            || self.retain_trace
            || self.profile_polls
    }
}

/// Search strategy for multi-branch symbolic execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum SearchMode {
    /// Follow a single deterministic rewrite path.
    #[default]
    SinglePath,
    /// Explore all reachable branches until terminal configurations.
    FinalStates,
    /// Explore all reachable branches, matching intermediate states against target patterns.
    AllStates,
}

/// Theory family consulted during rule or equation dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum TheoryKind {
    /// Semantic rewrite rules advancing configurations.
    Rewrite,
    /// Function equations evaluated during term simplification.
    Function,
    /// Simplification lemmas over terms or predicates.
    Simplification,
    /// Definedness (`\ceil`) equations.
    Ceil,
    /// Predicate simplification equations.
    Predicate,
    /// Anywhere rules applied below top-level configurations.
    Anywhere,
}

/// Dependency bucket recorded before key or cell filtering for sound incremental pruning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ConsultedBucket {
    /// Theory partition consulted.
    pub theory: TheoryKind,
    /// Dense interned index of the dispatched head symbol.
    pub head_symbol_index: u32,
    /// Priority group consulted within the head symbol bucket.
    pub priority: u64,
}

impl ConsultedBucket {
    /// Constructs a consulted-bucket entry for sound dependency tracking.
    #[must_use]
    pub const fn new(theory: TheoryKind, head_symbol_index: u32, priority: u64) -> Self {
        Self {
            theory,
            head_symbol_index,
            priority,
        }
    }
}

/// Orthogonal request replacing combinatorial `execute_*` / `search_*` entry points.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunRequest {
    /// Initial configuration pattern.
    pub initial: Pattern,
    /// Branch exploration mode.
    pub search_mode: SearchMode,
    /// Reading policy for ambiguous or open readings.
    pub reading_policy: ReadingPolicy,
    /// Deterministic step/poll budget.
    pub budget: ExecutionBudget,
    /// Optional coverage and trace settings.
    pub coverage: Option<CoverageConfig>,
    /// Target state-match patterns evaluated during a single BFS traversal.
    pub state_matches: Vec<Pattern>,
}

impl RunRequest {
    /// Creates a [`SearchMode::SinglePath`] request with proof-safe defaults and no trace retention.
    #[must_use]
    pub fn single_path(initial: Pattern) -> Self {
        Self {
            initial,
            search_mode: SearchMode::SinglePath,
            reading_policy: ReadingPolicy::strict(),
            budget: ExecutionBudget::unbounded(),
            coverage: None,
            state_matches: Vec::new(),
        }
    }

    /// Creates a [`SearchMode::FinalStates`] request with proof-safe defaults.
    #[must_use]
    pub fn final_states(initial: Pattern) -> Self {
        Self::single_path(initial).with_search_mode(SearchMode::FinalStates)
    }

    /// Creates a [`SearchMode::AllStates`] request with proof-safe defaults.
    #[must_use]
    pub fn all_states(initial: Pattern) -> Self {
        Self::single_path(initial).with_search_mode(SearchMode::AllStates)
    }

    /// Sets the branch exploration strategy.
    #[must_use]
    pub fn with_search_mode(mut self, search_mode: SearchMode) -> Self {
        self.search_mode = search_mode;
        self
    }

    /// Sets the reading policy for ambiguous or open readings.
    #[must_use]
    pub fn with_reading_policy(mut self, reading_policy: ReadingPolicy) -> Self {
        self.reading_policy = reading_policy;
        self
    }

    /// Sets the execution budget.
    #[must_use]
    pub fn with_budget(mut self, budget: ExecutionBudget) -> Self {
        self.budget = budget;
        self
    }

    /// Attaches coverage and trace-retention settings.
    #[must_use]
    pub fn with_coverage(mut self, coverage: CoverageConfig) -> Self {
        self.coverage = Some(coverage);
        self
    }

    /// Sets the target state-match patterns evaluated during traversal.
    #[must_use]
    pub fn with_state_matches(mut self, state_matches: Vec<Pattern>) -> Self {
        self.state_matches = state_matches;
        self
    }

    /// Appends a single state-match target pattern.
    #[must_use]
    pub fn push_state_match(mut self, target: Pattern) -> Self {
        self.state_matches.push(target);
        self
    }

    /// Returns the effective coverage configuration (`CoverageConfig::default()` when omitted).
    #[must_use]
    pub const fn effective_coverage(&self) -> CoverageConfig {
        match self.coverage {
            Some(coverage) => coverage,
            None => CoverageConfig {
                track_rule_hits: false,
                track_consulted_buckets: false,
                retain_trace: false,
                profile_polls: false,
            },
        }
    }
}

/// Reason a symbolic execution request stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum StopReason {
    /// Reached irreducible normal form(s).
    Finished,
    /// Reached `ExecutionBudget::max_steps`.
    StepLimit,
    /// Reached `ExecutionBudget::max_polls`.
    PollLimit,
    /// Reached `ExecutionBudget::wall_deadline`.
    DeadlineExceeded,
    /// Stopped on an open reading under a strict abort-on-open reading policy.
    OpenReading,
    /// A builtin host hook refused to compute concrete arguments exceeding host capacity.
    HostRefused,
    /// Execution exceeded `ExecutionBudget::max_memory_bytes` or a host allocation failed.
    MemoryLimit,
    /// No verdict: an internal counter space (fresh-variable ids, arena generation) was exhausted,
    /// or the loaded definition dropped unsupported axioms that may affect this run (equation
    /// dispatch reached a dropped equation's head, or a dropped rewrite may contribute steps).
    Incomplete,
}

/// Per-symbol poll attribution recorded when `CoverageConfig::profile_polls` is enabled.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolPollProfile {
    /// Interned KORE symbol name.
    pub symbol: String,
    /// Total head-reduction invocations for this symbol.
    pub calls: u64,
    /// Number of distinct argument tuples observed across calls to this symbol.
    pub distinct_args: u64,
    /// Total polls consumed inside calls to this symbol (including nested evaluations).
    pub inclusive_polls: u64,
    /// Direct polls attributed exclusively to this symbol (`rule_polls + hook_polls`).
    pub exclusive_polls: u64,
    /// Direct polls charged while attempting function/simplification equations on this symbol.
    pub rule_polls: u64,
    /// Direct polls charged while evaluating pure builtin hooks on this symbol.
    pub hook_polls: u64,
    /// Number of times an equation rule fired for this symbol.
    pub fired: u64,
}

/// Per-rule poll attribution recorded when `CoverageConfig::profile_polls` is enabled.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulePollProfile {
    /// Dense rule / sentence index.
    pub rule_id: u32,
    /// Head symbol name of the rule (or `<wildcard>` when head is a variable).
    pub symbol: String,
    /// Optional K rule label attribute, when present.
    #[serde(default)]
    pub label: Option<String>,
    /// Theory partition to which the rule belongs.
    pub theory: TheoryKind,
    /// Number of match attempts charged to this rule.
    pub calls: u64,
    /// Number of times this rule fired.
    pub fired: u64,
    /// Total polls consumed inside attempts/fires of this rule (including guards and RHS).
    pub inclusive_polls: u64,
    /// Direct polls charged to attempting this rule (`calls`).
    pub exclusive_polls: u64,
}

/// Complete per-symbol, per-rule, and overhead poll attribution for one run.
///
/// Invariant: `symbols.iter().map(|s| s.exclusive_polls).sum::<u64>() + overhead.values().sum::<u64>() == total_polls`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PollProfile {
    /// Exact total polls charged during the run (equals `outcome.polls`).
    pub total_polls: u64,
    /// Per-symbol entries sorted descending by `exclusive_polls`, then `inclusive_polls`, then `symbol`.
    pub symbols: Vec<SymbolPollProfile>,
    /// Per-rule entries sorted descending by `exclusive_polls`, then `inclusive_polls`, then `rule_id`.
    pub rules: Vec<RulePollProfile>,
    /// Non-symbol overhead poll buckets (`rewrite_try`, `shortcircuit_or_exthook`, `state_match`).
    pub overhead: BTreeMap<String, u64>,
}

/// Compact trace and rule-hit summary produced when coverage or trace retention is enabled.
#[derive(Clone, Debug, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct EvalTrace {
    /// Dense rule indices hit during the run.
    pub hit_rules: Vec<u32>,
    /// Rule buckets consulted before key or cell filtering for sound dependency-tracked pruning.
    pub consulted_buckets: Vec<ConsultedBucket>,
    /// Optional retained step states (populated only when `CoverageConfig::retain_trace` is `true`).
    pub retained_states: Vec<Pattern>,
    /// Optional per-symbol and per-rule poll profile (populated only when `CoverageConfig::profile_polls` is `true`).
    #[serde(default)]
    pub poll_profile: Option<PollProfile>,
}

/// Result of executing one [`RunRequest`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunOutcome {
    /// Resulting terminal or matched configurations.
    pub states: Vec<Pattern>,
    /// Why execution stopped.
    pub stop_reason: StopReason,
    /// Optional diagnostic detail accompanying non-`Finished` stop reasons (for example `HostRefused` or `MemoryLimit`).
    #[serde(default)]
    pub stop_detail: Option<String>,
    /// Total rewrite steps taken.
    pub steps: u64,
    /// Total matching/simplification polls executed.
    pub polls: u64,
    /// Optional coverage and trace output.
    pub trace: Option<EvalTrace>,
}

/// Errors produced by symbolic execution or SMT queries.
#[derive(Debug, Error)]
pub enum SymbolicError {
    /// Underlying KORE error.
    #[error("KORE error: {0}")]
    Kore(#[from] kayo_kore::KoreError),
    /// Underlying hook error.
    #[error("hook error: {0}")]
    Hook(#[from] kayo_hooks::HookError),
    /// Request failed pre-execution validation (for example non-proof-safe policy in a proof route).
    #[error("invalid symbolic request: {0}")]
    InvalidRequest(String),
    /// Solver or symbolic engine failure.
    #[error("symbolic engine error: {0}")]
    Engine(String),
}
