//! Per-validity-call scoped SMT solver sessions and bounded hash-indexed query caching.
//!
//! Each uncached top-level validity decision opens a fresh isolated [`SmtSolverSession`] via
//! [`SmtSolverFactory::new_scoped_session`], shares `push`/`pop` scopes across sub-goals within
//! that single call, and drops the session before returning. Sessions are never reused across
//! independent top-level validity calls so recursive definitions and resource limits cannot leak
//! between queries.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Mutex, PoisonError};

use rustc_hash::{FxHashMap, FxHasher};

use crate::config::SmtMode;
use crate::native::predicate::{Predicate, PredicateKind};
use crate::native::symbol::DefinitionEpoch;
use crate::native::tls;
use crate::request::SymbolicError;

/// Default maximum entry count for [`SmtQueryCache`].
pub const DEFAULT_SMT_CACHE_CAPACITY: usize = 4_096;

/// Decision outcome for an implication validity query `premise -> goal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SmtOutcome {
    /// Implication `premise -> goal` holds (`premise /\ !goal` is unsatisfiable).
    Valid,
    /// A counterexample exists (`premise /\ !goal` is satisfiable).
    Invalid,
    /// Solver returned unknown, reached its `rlimit`, or SMT is disabled.
    Unknown,
}

/// Why a solver answered `unknown`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnknownReason {
    /// The deterministic `rlimit` budget was exhausted.
    ResourceLimit,
    /// The solver's decision procedure is incomplete for the query (for example quantifiers).
    Incomplete,
    /// A wall-clock deadline (solver `:timeout` or the parent-side deadline) expired.
    Timeout,
    /// The solver did not report a recognizable reason.
    Unspecified,
}

impl UnknownReason {
    /// Whether an `unknown` with this reason is a deterministic function of the query and the
    /// `rlimit`, and may therefore be cached. Wall-clock and unexplained answers never are.
    #[must_use]
    pub const fn is_cacheable(self) -> bool {
        matches!(self, Self::ResourceLimit | Self::Incomplete)
    }

    /// Classifies a solver's `(get-info :reason-unknown)` text.
    #[must_use]
    pub fn classify(reason: &str) -> Self {
        let lower = reason.to_ascii_lowercase();
        if lower.contains("timeout") || lower.contains("canceled") || lower.contains("cancelled")
            || lower.contains("interrupted")
        {
            Self::Timeout
        } else if lower.contains("resource limit") || lower.contains("rlimit")
            || lower.contains("resourceout")
        {
            Self::ResourceLimit
        } else if lower.contains("incomplete") {
            Self::Incomplete
        } else {
            Self::Unspecified
        }
    }
}

/// Satisfiability result returned by [`SmtSolverSession::check_sat`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SmtSatResult {
    /// Asserted constraints are satisfiable.
    Sat,
    /// Asserted constraints are unsatisfiable.
    Unsat,
    /// Satisfiability could not be decided.
    Unknown(UnknownReason),
}

impl SmtSatResult {
    /// Whether this answer may be stored in a persistent query cache.
    #[must_use]
    pub const fn is_cacheable(self) -> bool {
        match self {
            Self::Sat | Self::Unsat => true,
            Self::Unknown(reason) => reason.is_cacheable(),
        }
    }
}

/// Scoped SMT solver session alive for at most one uncached validity call.
///
/// Multiple sub-checks inside that single call share the session through [`Self::push`] and
/// [`Self::pop`], after which the session is dropped and never reused for subsequent top-level
/// queries.
pub trait SmtSolverSession {
    /// Opens a nested assertion scope.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if the underlying solver fails to push a scope.
    fn push(&mut self) -> Result<(), SymbolicError>;

    /// Closes the most recent assertion scope.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if the underlying solver fails to pop a scope.
    fn pop(&mut self) -> Result<(), SymbolicError>;

    /// Asserts `formula` into the current assertion scope.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if predicate encoding or assertion fails.
    fn assert_formula(&mut self, formula: &Predicate) -> Result<(), SymbolicError>;

    /// Checks satisfiability of all formulas asserted in the active scope stack.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if the solver encounters an internal failure.
    fn check_sat(&mut self) -> Result<SmtSatResult, SymbolicError>;
}

/// Factory that allocates a fresh isolated [`SmtSolverSession`] per uncached validity call.
pub trait SmtSolverFactory: Send + Sync {
    /// Returns `true` when external SMT solving is enabled for this factory.
    fn is_enabled(&self) -> bool {
        true
    }

    /// Creates a brand-new isolated solver session configured with deterministic `rlimit`.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if session construction fails.
    fn new_scoped_session(
        &self,
        rlimit: u32,
    ) -> Result<Box<dyn SmtSolverSession>, SymbolicError>;
}

/// Inert solver session returned by [`NoOpSmtFactory`] when SMT is disabled.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoOpSmtSession;

impl SmtSolverSession for NoOpSmtSession {
    fn push(&mut self) -> Result<(), SymbolicError> {
        Ok(())
    }

    fn pop(&mut self) -> Result<(), SymbolicError> {
        Ok(())
    }

    fn assert_formula(&mut self, _formula: &Predicate) -> Result<(), SymbolicError> {
        Ok(())
    }

    fn check_sat(&mut self) -> Result<SmtSatResult, SymbolicError> {
        Ok(SmtSatResult::Unknown(UnknownReason::Unspecified))
    }
}

/// Disabled SMT factory used under [`SmtMode::Disabled`]; always produces [`SmtOutcome::Unknown`].
#[derive(Clone, Copy, Debug, Default)]
pub struct NoOpSmtFactory;

impl SmtSolverFactory for NoOpSmtFactory {
    fn is_enabled(&self) -> bool {
        false
    }

    fn new_scoped_session(
        &self,
        _rlimit: u32,
    ) -> Result<Box<dyn SmtSolverSession>, SymbolicError> {
        Ok(Box::new(NoOpSmtSession))
    }
}

/// Joint dual-polarity decision for a rule guard `guard` under path condition `premise`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GuardDecision {
    /// `premise -> guard` is valid (guard holds on all models of `premise`).
    Entailed,
    /// `premise -> !guard` is valid (guard is refuted on all models of `premise`).
    Refuted,
    /// Neither polarity could be proved within `rlimit` (or SMT is disabled).
    Unknown,
}

/// Discriminates single-polarity validity queries from joint dual-polarity guard queries so
/// learned lemmas carried across `pop` in a shared solver session NEVER pollute single-polarity
/// cache entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QueryPolarity {
    /// Single-polarity validity check `premise -> goal`.
    Single,
    /// Joint dual-polarity guard check (`premise -> goal` then `premise -> !goal` in one session).
    Joint,
}

/// Deterministic, value-based cache key for an SMT validity query.
///
/// Keyed strictly by `(definition_epoch, smt_rlimit, polarity, premise, goal)` using cached `u64`
/// hashes and `Arc::ptr_eq`-accelerated structural [`Predicate`] equality, with zero raw pointer
/// keys and zero wall-clock fields.
#[derive(Clone, Debug)]
pub struct SmtQueryKey {
    cached_hash: u64,
    definition_epoch: DefinitionEpoch,
    smt_rlimit: u32,
    polarity: QueryPolarity,
    premise: Predicate,
    goal: Predicate,
}

impl SmtQueryKey {
    /// Constructs a canonical single-polarity query cache key.
    #[must_use]
    pub fn new(
        definition_epoch: DefinitionEpoch,
        smt_rlimit: u32,
        premise: Predicate,
        goal: Predicate,
    ) -> Self {
        Self::with_polarity(definition_epoch, smt_rlimit, QueryPolarity::Single, premise, goal)
    }

    /// Constructs a canonical joint dual-polarity guard cache key.
    #[must_use]
    pub fn new_joint(
        definition_epoch: DefinitionEpoch,
        smt_rlimit: u32,
        premise: Predicate,
        guard: Predicate,
    ) -> Self {
        Self::with_polarity(definition_epoch, smt_rlimit, QueryPolarity::Joint, premise, guard)
    }

    fn with_polarity(
        definition_epoch: DefinitionEpoch,
        smt_rlimit: u32,
        polarity: QueryPolarity,
        premise: Predicate,
        goal: Predicate,
    ) -> Self {
        let mut hasher = FxHasher::default();
        definition_epoch.hash(&mut hasher);
        smt_rlimit.hash(&mut hasher);
        polarity.hash(&mut hasher);
        premise.cached_hash().hash(&mut hasher);
        goal.cached_hash().hash(&mut hasher);
        let cached_hash = hasher.finish();
        Self {
            cached_hash,
            definition_epoch,
            smt_rlimit,
            polarity,
            premise,
            goal,
        }
    }

    /// Returns the query polarity tag (`Single` vs `Joint`).
    #[must_use]
    pub const fn polarity(&self) -> QueryPolarity {
        self.polarity
    }

    /// Returns the cached `u64` hash of this key.
    #[must_use]
    pub const fn cached_hash(&self) -> u64 {
        self.cached_hash
    }

    /// Returns the owning [`DefinitionEpoch`].
    #[must_use]
    pub const fn definition_epoch(&self) -> DefinitionEpoch {
        self.definition_epoch
    }

    /// Returns the deterministic SMT resource limit (`rlimit`).
    #[must_use]
    pub const fn smt_rlimit(&self) -> u32 {
        self.smt_rlimit
    }

    /// Returns the premise [`Predicate`].
    #[must_use]
    pub const fn premise(&self) -> &Predicate {
        &self.premise
    }

    /// Returns the goal [`Predicate`].
    #[must_use]
    pub const fn goal(&self) -> &Predicate {
        &self.goal
    }
}

impl PartialEq for SmtQueryKey {
    fn eq(&self, other: &Self) -> bool {
        self.cached_hash == other.cached_hash
            && self.definition_epoch == other.definition_epoch
            && self.smt_rlimit == other.smt_rlimit
            && self.polarity == other.polarity
            && (self.premise.ptr_eq(&other.premise) || self.premise == other.premise)
            && (self.goal.ptr_eq(&other.goal) || self.goal == other.goal)
    }
}

impl Eq for SmtQueryKey {}

impl Hash for SmtQueryKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.cached_hash);
    }
}

#[derive(Debug)]
struct CacheEntry {
    key: SmtQueryKey,
    outcome: SmtOutcome,
    prev: Option<usize>,
    next: Option<usize>,
}

/// Bounded hash-indexed LRU cache mapping [`SmtQueryKey`] to [`SmtOutcome`].
#[derive(Debug)]
pub struct SmtQueryCache {
    capacity: usize,
    index: FxHashMap<SmtQueryKey, usize>,
    slots: Vec<Option<CacheEntry>>,
    free_slots: Vec<usize>,
    head: Option<usize>,
    tail: Option<usize>,
    hits: u64,
    misses: u64,
}

impl Default for SmtQueryCache {
    fn default() -> Self {
        Self::new(DEFAULT_SMT_CACHE_CAPACITY)
    }
}

impl SmtQueryCache {
    /// Creates an empty bounded LRU cache holding at most `capacity` entries.
    #[must_use]
    pub fn new(capacity: usize) -> Self {
        Self {
            capacity,
            index: FxHashMap::default(),
            slots: Vec::new(),
            free_slots: Vec::new(),
            head: None,
            tail: None,
            hits: 0,
            misses: 0,
        }
    }

    /// Returns the maximum number of cached entries.
    #[must_use]
    pub const fn capacity(&self) -> usize {
        self.capacity
    }

    /// Returns the current number of cached entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.index.len()
    }

    /// Returns `true` when the cache holds no entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    /// Returns the total number of cache hits recorded.
    #[must_use]
    pub const fn hits(&self) -> u64 {
        self.hits
    }

    /// Returns the total number of cache misses recorded.
    #[must_use]
    pub const fn misses(&self) -> u64 {
        self.misses
    }

    /// Removes all entries while preserving capacity and statistics.
    pub fn clear(&mut self) {
        self.index.clear();
        self.slots.clear();
        self.free_slots.clear();
        self.head = None;
        self.tail = None;
    }

    /// Looks up `key`, promoting it to most-recently-used on hit.
    pub fn get(&mut self, key: &SmtQueryKey) -> Option<SmtOutcome> {
        if let Some(&slot_idx) = self.index.get(key) {
            self.hits = self.hits.saturating_add(1);
            self.move_to_head(slot_idx);
            return self.slots[slot_idx].as_ref().map(|entry| entry.outcome);
        }
        self.misses = self.misses.saturating_add(1);
        None
    }

    /// Inserts or updates `(key, outcome)`, evicting the least-recently-used entry when full.
    pub fn insert(&mut self, key: SmtQueryKey, outcome: SmtOutcome) {
        if self.capacity == 0 {
            return;
        }
        if let Some(&slot_idx) = self.index.get(&key) {
            if let Some(entry) = self.slots[slot_idx].as_mut() {
                entry.outcome = outcome;
            }
            self.move_to_head(slot_idx);
            return;
        }

        if self.index.len() >= self.capacity {
            self.evict_tail();
        }

        let slot_idx = if let Some(reused) = self.free_slots.pop() {
            reused
        } else {
            let next_idx = self.slots.len();
            self.slots.push(None);
            next_idx
        };

        let old_head = self.head;
        if let Some(head_idx) = old_head
            && let Some(head_entry) = self.slots[head_idx].as_mut()
        {
            head_entry.prev = Some(slot_idx);
        } else {
            self.tail = Some(slot_idx);
        }

        self.slots[slot_idx] = Some(CacheEntry {
            key: key.clone(),
            outcome,
            prev: None,
            next: old_head,
        });
        self.head = Some(slot_idx);
        self.index.insert(key, slot_idx);
    }

    fn move_to_head(&mut self, slot_idx: usize) {
        if self.head == Some(slot_idx) {
            return;
        }
        let Some((prev, next)) = self.slots[slot_idx]
            .as_ref()
            .map(|entry| (entry.prev, entry.next))
        else {
            return;
        };

        if let Some(prev_idx) = prev
            && let Some(prev_entry) = self.slots[prev_idx].as_mut()
        {
            prev_entry.next = next;
        }
        if let Some(next_idx) = next {
            if let Some(next_entry) = self.slots[next_idx].as_mut() {
                next_entry.prev = prev;
            }
        } else {
            self.tail = prev;
        }

        let old_head = self.head;
        if let Some(head_idx) = old_head
            && let Some(head_entry) = self.slots[head_idx].as_mut()
        {
            head_entry.prev = Some(slot_idx);
        } else {
            self.tail = Some(slot_idx);
        }

        if let Some(entry) = self.slots[slot_idx].as_mut() {
            entry.prev = None;
            entry.next = old_head;
        }
        self.head = Some(slot_idx);
    }

    fn evict_tail(&mut self) {
        let Some(tail_idx) = self.tail else {
            return;
        };
        let Some(removed) = self.slots[tail_idx].take() else {
            return;
        };
        self.index.remove(&removed.key);
        self.tail = removed.prev;
        if let Some(prev_idx) = removed.prev {
            if let Some(prev_entry) = self.slots[prev_idx].as_mut() {
                prev_entry.next = None;
            }
        } else {
            self.head = None;
        }
        self.free_slots.push(tail_idx);
    }
}

/// Validity decider combining syntactic fast-paths, [`SmtQueryCache`], and strictly per-call
/// scoped [`SmtSolverSession`] execution with `push`/`pop` across conjunct sub-goals.
pub struct ValidityDecider {
    definition_epoch: DefinitionEpoch,
    smt_rlimit: u32,
    smt_enabled: bool,
    factory: Arc<dyn SmtSolverFactory>,
    cache: SmtQueryCache,
    joint_cache: FxHashMap<SmtQueryKey, GuardDecision>,
    joint_cache_capacity: usize,
    smt_queries: u64,
}

impl fmt::Debug for ValidityDecider {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValidityDecider")
            .field("definition_epoch", &self.definition_epoch)
            .field("smt_rlimit", &self.smt_rlimit)
            .field("smt_enabled", &self.smt_enabled)
            .field("cache_len", &self.cache.len())
            .field("smt_queries", &self.smt_queries)
            .finish_non_exhaustive()
    }
}

impl ValidityDecider {
    /// Creates a validity decider configured from `smt_mode`, `factory`, and `cache_capacity`.
    #[must_use]
    pub fn new(
        definition_epoch: DefinitionEpoch,
        smt_mode: SmtMode,
        factory: Arc<dyn SmtSolverFactory>,
        cache_capacity: usize,
    ) -> Self {
        let (smt_enabled, smt_rlimit) = match smt_mode {
            SmtMode::Disabled => (false, 0),
            SmtMode::Z3 { rlimit, .. } => (factory.is_enabled(), rlimit),
        };
        Self {
            definition_epoch,
            smt_rlimit,
            smt_enabled,
            factory,
            cache: SmtQueryCache::new(cache_capacity),
            joint_cache: FxHashMap::default(),
            joint_cache_capacity: cache_capacity,
            smt_queries: 0,
        }
    }

    /// Creates a disabled validity decider backed by [`NoOpSmtFactory`].
    #[must_use]
    pub fn disabled(definition_epoch: DefinitionEpoch) -> Self {
        Self::new(
            definition_epoch,
            SmtMode::Disabled,
            Arc::new(NoOpSmtFactory),
            0,
        )
    }

    /// Creates an enabled validity decider with an explicit deterministic `rlimit`.
    #[must_use]
    pub fn with_rlimit(
        definition_epoch: DefinitionEpoch,
        smt_rlimit: u32,
        factory: Arc<dyn SmtSolverFactory>,
        cache_capacity: usize,
    ) -> Self {
        Self {
            definition_epoch,
            smt_rlimit,
            smt_enabled: factory.is_enabled(),
            factory,
            cache: SmtQueryCache::new(cache_capacity),
            joint_cache: FxHashMap::default(),
            joint_cache_capacity: cache_capacity,
            smt_queries: 0,
        }
    }

    /// Returns the owning [`DefinitionEpoch`].
    #[must_use]
    pub const fn definition_epoch(&self) -> DefinitionEpoch {
        self.definition_epoch
    }

    /// Returns the configured deterministic SMT `rlimit`.
    #[must_use]
    pub const fn smt_rlimit(&self) -> u32 {
        self.smt_rlimit
    }

    /// Returns `true` when external SMT solving is enabled.
    #[must_use]
    pub const fn is_smt_enabled(&self) -> bool {
        self.smt_enabled
    }

    /// Returns the total number of uncached SMT solver checks issued by this decider.
    #[must_use]
    pub const fn smt_queries(&self) -> u64 {
        self.smt_queries
    }

    /// Returns a shared reference to the underlying [`SmtQueryCache`].
    #[must_use]
    pub const fn cache(&self) -> &SmtQueryCache {
        &self.cache
    }

    /// Returns a mutable reference to the underlying [`SmtQueryCache`].
    #[must_use]
    pub const fn cache_mut(&mut self) -> &mut SmtQueryCache {
        &mut self.cache
    }

    /// Decides whether `premise -> goal` is valid, consulting syntactic fast-paths and
    /// [`SmtQueryCache`] before opening a fresh isolated [`SmtSolverSession`].
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if the underlying solver factory or session fails.
    pub fn decide_validity(
        &mut self,
        premise: &Predicate,
        goal: &Predicate,
    ) -> Result<SmtOutcome, SymbolicError> {
        if let Some(fast) = try_syntactic_validity(premise, goal) {
            return Ok(fast);
        }

        let key = SmtQueryKey::new(
            self.definition_epoch,
            self.smt_rlimit,
            premise.clone(),
            goal.clone(),
        );
        if let Some(cached) = self.cache.get(&key) {
            return Ok(cached);
        }

        let (outcome, cacheable) = self.decide_validity_classified(premise, goal)?;
        if cacheable {
            self.cache.insert(key, outcome);
        }
        Ok(outcome)
    }

    /// Decides `premise -> goal` without consulting or mutating [`SmtQueryCache`].
    ///
    /// Opens at most ONE brand-new [`SmtSolverSession`] for this call, asserts the flattened
    /// `premise` once in the base scope, checks each non-trivial `goal` conjunct inside a
    /// `push`/`pop` frame, and drops the session before returning.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if the underlying solver factory or session fails.
    pub fn decide_validity_uncached(
        &mut self,
        premise: &Predicate,
        goal: &Predicate,
    ) -> Result<SmtOutcome, SymbolicError> {
        self.decide_validity_classified(premise, goal)
            .map(|(outcome, _)| outcome)
    }

    /// Like [`Self::decide_validity_uncached`], also reporting whether the outcome may be cached:
    /// `false` only for `Unknown` caused by a wall-clock or unexplained solver `unknown`.
    fn decide_validity_classified(
        &mut self,
        premise: &Predicate,
        goal: &Predicate,
    ) -> Result<(SmtOutcome, bool), SymbolicError> {
        if let Some(fast) = try_syntactic_validity(premise, goal) {
            return Ok((fast, true));
        }

        let mut premise_conjuncts = Vec::new();
        flatten_conjuncts(premise, &mut premise_conjuncts);
        if premise_conjuncts.iter().any(|item| item.is_false()) {
            return Ok((SmtOutcome::Valid, true));
        }
        premise_conjuncts.retain(|item| !item.is_true());

        let mut goal_conjuncts = Vec::new();
        flatten_conjuncts(goal, &mut goal_conjuncts);

        let mut pending_goals = Vec::with_capacity(goal_conjuncts.len());
        for sub_goal in goal_conjuncts {
            if syntactic_entails_atom(premise, &premise_conjuncts, sub_goal) {
                continue;
            }
            if premise_conjuncts.is_empty() && sub_goal.is_false() {
                return Ok((SmtOutcome::Invalid, true));
            }
            pending_goals.push(sub_goal);
        }

        if pending_goals.is_empty() {
            return Ok((SmtOutcome::Valid, true));
        }
        if !self.smt_enabled || !self.factory.is_enabled() {
            return Ok((SmtOutcome::Unknown, true));
        }

        let mut session = self.factory.new_scoped_session(self.smt_rlimit)?;
        for fact in &premise_conjuncts {
            session.assert_formula(fact)?;
        }

        let mut saw_unknown = false;
        let mut unknown_cacheable = true;
        for sub_goal in pending_goals {
            session.push()?;
            session.assert_formula(&Predicate::not(sub_goal.clone()))?;
            self.smt_queries = self.smt_queries.saturating_add(1);
            tls::record_smt_query();
            let sat = session.check_sat()?;
            session.pop()?;

            match sat {
                SmtSatResult::Unsat => {}
                SmtSatResult::Sat => return Ok((SmtOutcome::Invalid, true)),
                SmtSatResult::Unknown(reason) => {
                    saw_unknown = true;
                    unknown_cacheable &= reason.is_cacheable();
                }
            }
        }

        if saw_unknown {
            Ok((SmtOutcome::Unknown, unknown_cacheable))
        } else {
            Ok((SmtOutcome::Valid, true))
        }
    }

    /// Decides both polarities of `guard` under `premise` (`premise -> guard` and
    /// `premise -> !guard`) using ONE scoped [`SmtSolverSession`] and caching the result strictly
    /// under `(definition_epoch, smt_rlimit, premise, guard, Joint)` (never writing to the
    /// single-polarity cache).
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if the underlying solver factory or session fails.
    pub fn decide_guard(
        &mut self,
        premise: &Predicate,
        guard: &Predicate,
    ) -> Result<GuardDecision, SymbolicError> {
        if let Some(fast) = try_syntactic_guard(premise, guard) {
            return Ok(fast);
        }
        let key = SmtQueryKey::new_joint(
            self.definition_epoch,
            self.smt_rlimit,
            premise.clone(),
            guard.clone(),
        );
        if let Some(&cached) = self.joint_cache.get(&key) {
            return Ok(cached);
        }
        if !self.smt_enabled || !self.factory.is_enabled() {
            return Ok(GuardDecision::Unknown);
        }
        let (decision, queries, cacheable) =
            run_joint_guard_session(self.factory.as_ref(), self.smt_rlimit, premise, guard)?;
        self.smt_queries = self.smt_queries.saturating_add(queries);
        if cacheable {
            self.insert_joint_cache(key, decision);
        }
        Ok(decision)
    }

    /// Executes dual-polarity [`Self::decide_guard`] through a shared [`Mutex`], releasing the
    /// lock BEFORE opening the Z3 solver session so concurrent workers do not serialize on solver
    /// I/O, while keeping cache reads/writes atomic and strictly isolated to `Joint` keys.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if the underlying solver factory or session fails.
    pub fn decide_guard_shared(
        lock: &Mutex<Self>,
        premise: &Predicate,
        guard: &Predicate,
    ) -> Result<GuardDecision, SymbolicError> {
        if let Some(fast) = try_syntactic_guard(premise, guard) {
            return Ok(fast);
        }
        let (factory, rlimit, key) = {
            let decider = lock.lock().unwrap_or_else(PoisonError::into_inner);
            if !decider.smt_enabled || !decider.factory.is_enabled() {
                return Ok(GuardDecision::Unknown);
            }
            let key = SmtQueryKey::new_joint(
                decider.definition_epoch,
                decider.smt_rlimit,
                premise.clone(),
                guard.clone(),
            );
            if let Some(&cached) = decider.joint_cache.get(&key) {
                return Ok(cached);
            }
            (Arc::clone(&decider.factory), decider.smt_rlimit, key)
        };
        let (decision, queries, cacheable) =
            run_joint_guard_session(factory.as_ref(), rlimit, premise, guard)?;
        let mut decider = lock.lock().unwrap_or_else(PoisonError::into_inner);
        decider.smt_queries = decider.smt_queries.saturating_add(queries);
        if cacheable {
            decider.insert_joint_cache(key, decision);
        }
        drop(decider);
        Ok(decision)
    }

    fn insert_joint_cache(&mut self, key: SmtQueryKey, decision: GuardDecision) {
        if self.joint_cache_capacity == 0 {
            return;
        }
        if !self.joint_cache.contains_key(&key)
            && self.joint_cache.len() >= self.joint_cache_capacity
        {
            self.joint_cache.clear();
        }
        self.joint_cache.insert(key, decision);
    }
}

fn try_syntactic_guard(premise: &Predicate, guard: &Predicate) -> Option<GuardDecision> {
    if matches!(try_syntactic_validity(premise, guard), Some(SmtOutcome::Valid)) {
        return Some(GuardDecision::Entailed);
    }
    let negated = Predicate::not(guard.clone());
    if matches!(try_syntactic_validity(premise, &negated), Some(SmtOutcome::Valid)) {
        return Some(GuardDecision::Refuted);
    }
    None
}

fn run_joint_guard_session(
    factory: &dyn SmtSolverFactory,
    rlimit: u32,
    premise: &Predicate,
    guard: &Predicate,
) -> Result<(GuardDecision, u64, bool), SymbolicError> {
    let mut premise_conjuncts = Vec::new();
    flatten_conjuncts(premise, &mut premise_conjuncts);
    if premise_conjuncts.iter().any(|item| item.is_false()) {
        return Ok((GuardDecision::Entailed, 0, true));
    }
    premise_conjuncts.retain(|item| !item.is_true());

    let mut session = factory.new_scoped_session(rlimit)?;
    for fact in &premise_conjuncts {
        session.assert_formula(fact)?;
    }

    let mut queries = 0_u64;

    // Polarity 1: check `premise -> guard` (i.e. `premise /\ !guard` UNSAT).
    let mut goal_conjuncts = Vec::new();
    flatten_conjuncts(guard, &mut goal_conjuncts);
    let mut entailed = true;
    let mut first_cacheable = true;
    for sub_goal in goal_conjuncts {
        if syntactic_entails_atom(premise, &premise_conjuncts, sub_goal) {
            continue;
        }
        session.push()?;
        session.assert_formula(&Predicate::not(sub_goal.clone()))?;
        queries = queries.saturating_add(1);
        tls::record_smt_query();
        let sat = session.check_sat()?;
        session.pop()?;
        if sat != SmtSatResult::Unsat {
            entailed = false;
            first_cacheable = sat.is_cacheable();
            break;
        }
    }
    if entailed {
        return Ok((GuardDecision::Entailed, queries, true));
    }

    // Polarity 2 (reusing the same scoped session): check `premise -> !guard` (`premise /\ guard` UNSAT).
    session.push()?;
    session.assert_formula(guard)?;
    queries = queries.saturating_add(1);
    tls::record_smt_query();
    let sat = session.check_sat()?;
    session.pop()?;
    if sat == SmtSatResult::Unsat {
        Ok((GuardDecision::Refuted, queries, true))
    } else {
        Ok((GuardDecision::Unknown, queries, first_cacheable && sat.is_cacheable()))
    }
}

fn try_syntactic_validity(premise: &Predicate, goal: &Predicate) -> Option<SmtOutcome> {
    if goal.is_true() || premise.is_false() || premise.ptr_eq(goal) || premise == goal {
        return Some(SmtOutcome::Valid);
    }
    if premise.is_true() && goal.is_false() {
        return Some(SmtOutcome::Invalid);
    }
    match goal.kind() {
        PredicateKind::Equals(left, right) if left.ptr_eq(right) || left == right => {
            return Some(SmtOutcome::Valid);
        }
        PredicateKind::Ceil(term) if term.is_ceil_free() => {
            return Some(SmtOutcome::Valid);
        }
        PredicateKind::Not(inner) if inner.is_false() => {
            return Some(SmtOutcome::Valid);
        }
        PredicateKind::And(items) if items.is_empty() => {
            return Some(SmtOutcome::Valid);
        }
        _ => {}
    }
    if matches!(premise.kind(), PredicateKind::Or(items) if items.is_empty()) {
        return Some(SmtOutcome::Valid);
    }
    None
}

fn flatten_conjuncts<'a>(predicate: &'a Predicate, out: &mut Vec<&'a Predicate>) {
    let mut stack = vec![predicate];
    while let Some(node) = stack.pop() {
        if let PredicateKind::And(items) = node.kind() {
            for item in items.iter().rev() {
                stack.push(item);
            }
        } else {
            out.push(node);
        }
    }
}

fn syntactic_entails_atom(
    full_premise: &Predicate,
    premise_conjuncts: &[&Predicate],
    atom: &Predicate,
) -> bool {
    if atom.is_true() || full_premise.ptr_eq(atom) || full_premise == atom {
        return true;
    }
    if premise_conjuncts
        .iter()
        .any(|fact| fact.ptr_eq(atom) || *fact == atom)
    {
        return true;
    }
    match atom.kind() {
        PredicateKind::Equals(left, right) => left.ptr_eq(right) || left == right,
        PredicateKind::Ceil(term) => term.is_ceil_free(),
        PredicateKind::Not(inner) => inner.is_false(),
        PredicateKind::Or(disjuncts) => disjuncts.iter().any(|disjunct| {
            disjunct.is_true()
                || full_premise.ptr_eq(disjunct)
                || full_premise == disjunct
                || premise_conjuncts
                    .iter()
                    .any(|fact| fact.ptr_eq(disjunct) || *fact == disjunct)
        }),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex, PoisonError};

    use crate::config::SmtMode;
    use crate::native::predicate::{Predicate, PredicateKind};
    use crate::native::smt::{
        GuardDecision, NoOpSmtFactory, SmtOutcome, SmtQueryCache, SmtQueryKey, SmtSatResult,
        SmtSolverFactory, SmtSolverSession, UnknownReason, ValidityDecider,
    };
    use crate::native::symbol::{DefinitionEpoch, SymbolTable};
    use crate::native::term::Term;
    use crate::native::tls::{ExecutionTlsState, with_execution_scope};
    use crate::request::{ReadingPolicy, SymbolicError};

    struct FixedAnswerSession(SmtSatResult);

    impl SmtSolverSession for FixedAnswerSession {
        fn push(&mut self) -> Result<(), SymbolicError> {
            Ok(())
        }

        fn pop(&mut self) -> Result<(), SymbolicError> {
            Ok(())
        }

        fn assert_formula(&mut self, _formula: &Predicate) -> Result<(), SymbolicError> {
            Ok(())
        }

        fn check_sat(&mut self) -> Result<SmtSatResult, SymbolicError> {
            Ok(self.0)
        }
    }

    struct FixedAnswerFactory {
        answer: SmtSatResult,
        sessions: AtomicUsize,
    }

    impl SmtSolverFactory for FixedAnswerFactory {
        fn new_scoped_session(
            &self,
            _rlimit: u32,
        ) -> Result<Box<dyn SmtSolverSession>, SymbolicError> {
            self.sessions.fetch_add(1, Ordering::SeqCst);
            Ok(Box::new(FixedAnswerSession(self.answer)))
        }
    }

    #[test]
    fn unknown_reasons_classify_and_gate_caching() {
        assert_eq!(UnknownReason::classify("max. resource limit exceeded"), UnknownReason::ResourceLimit);
        assert_eq!(UnknownReason::classify("(:reason-unknown \"rlimit\")"), UnknownReason::ResourceLimit);
        assert_eq!(UnknownReason::classify("(incomplete quantifiers)"), UnknownReason::Incomplete);
        assert_eq!(UnknownReason::classify("timeout"), UnknownReason::Timeout);
        assert_eq!(UnknownReason::classify("canceled"), UnknownReason::Timeout);
        assert_eq!(UnknownReason::classify("smt tactic failed"), UnknownReason::Unspecified);
        assert!(UnknownReason::ResourceLimit.is_cacheable());
        assert!(UnknownReason::Incomplete.is_cacheable());
        assert!(!UnknownReason::Timeout.is_cacheable());
        assert!(!UnknownReason::Unspecified.is_cacheable());
        assert!(SmtSatResult::Sat.is_cacheable());
        assert!(SmtSatResult::Unsat.is_cacheable());
        assert!(!SmtSatResult::Unknown(UnknownReason::Timeout).is_cacheable());
    }

    #[test]
    fn only_deterministic_unknowns_enter_the_query_caches() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(11));
        let sort_int = table.intern_sort("SortInt").id();
        let x = Term::element_variable(0, sort_int);
        let premise = Predicate::equals(x.clone(), Term::int_literal(sort_int, 1_i64));
        let goal = Predicate::equals(x, Term::int_literal(sort_int, 2_i64));

        for (reason, expect_cached) in [
            (UnknownReason::ResourceLimit, true),
            (UnknownReason::Incomplete, true),
            (UnknownReason::Timeout, false),
            (UnknownReason::Unspecified, false),
        ] {
            let factory = Arc::new(FixedAnswerFactory {
                answer: SmtSatResult::Unknown(reason),
                sessions: AtomicUsize::new(0),
            });
            let mut decider = ValidityDecider::new(
                table.epoch(),
                SmtMode::Z3 {
                    rlimit: 1_000,
                    timeout_ms: Some(10),
                },
                Arc::clone(&factory) as Arc<dyn SmtSolverFactory>,
                16,
            );
            for _ in 0..2 {
                assert_eq!(
                    decider.decide_validity(&premise, &goal).expect("validity"),
                    SmtOutcome::Unknown
                );
            }
            let validity_sessions = if expect_cached { 1 } else { 2 };
            assert_eq!(factory.sessions.load(Ordering::SeqCst), validity_sessions, "{reason:?}");
            assert_eq!(decider.cache().len(), usize::from(expect_cached), "{reason:?}");

            for _ in 0..2 {
                assert_eq!(
                    decider.decide_guard(&premise, &goal).expect("guard"),
                    GuardDecision::Unknown
                );
            }
            let guard_sessions = validity_sessions + if expect_cached { 1 } else { 2 };
            assert_eq!(factory.sessions.load(Ordering::SeqCst), guard_sessions, "{reason:?}");

            let shared = Mutex::new(decider);
            for _ in 0..2 {
                assert_eq!(
                    ValidityDecider::decide_guard_shared(&shared, &premise, &goal).expect("shared"),
                    GuardDecision::Unknown
                );
            }
            let shared_sessions = guard_sessions + if expect_cached { 0 } else { 2 };
            assert_eq!(factory.sessions.load(Ordering::SeqCst), shared_sessions, "{reason:?}");
        }

        let factory = Arc::new(FixedAnswerFactory {
            answer: SmtSatResult::Sat,
            sessions: AtomicUsize::new(0),
        });
        let mut decider = ValidityDecider::new(
            table.epoch(),
            SmtMode::Z3 {
                rlimit: 1_000,
                timeout_ms: Some(10),
            },
            Arc::clone(&factory) as Arc<dyn SmtSolverFactory>,
            16,
        );
        for _ in 0..3 {
            assert_eq!(decider.decide_validity(&premise, &goal).expect("validity"), SmtOutcome::Invalid);
        }
        assert_eq!(factory.sessions.load(Ordering::SeqCst), 1, "definitive answers stay cached");
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum SessionEvent {
        Push,
        Pop,
        Assert,
        CheckSat,
    }

    struct RecordingFactory {
        sessions_created: AtomicUsize,
        rlimits_seen: Mutex<Vec<u32>>,
        event_log: Arc<Mutex<Vec<Vec<SessionEvent>>>>,
        invalid_goal: Option<Predicate>,
    }

    impl RecordingFactory {
        fn new(invalid_goal: Option<Predicate>) -> Self {
            Self {
                sessions_created: AtomicUsize::new(0),
                rlimits_seen: Mutex::new(Vec::new()),
                event_log: Arc::new(Mutex::new(Vec::new())),
                invalid_goal,
            }
        }

        fn sessions_created(&self) -> usize {
            self.sessions_created.load(Ordering::SeqCst)
        }

        fn rlimits(&self) -> Vec<u32> {
            self.rlimits_seen
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .clone()
        }

        fn logs(&self) -> Vec<Vec<SessionEvent>> {
            self.event_log
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .clone()
        }
    }

    struct RecordingSession {
        session_idx: usize,
        event_log: Arc<Mutex<Vec<Vec<SessionEvent>>>>,
        invalid_goal: Option<Predicate>,
        scope_stack: Vec<Vec<Predicate>>,
    }

    impl RecordingSession {
        fn push_event(&self, event: SessionEvent) {
            let mut logs = self
                .event_log
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            logs[self.session_idx].push(event);
        }
    }

    impl SmtSolverSession for RecordingSession {
        fn push(&mut self) -> Result<(), SymbolicError> {
            self.scope_stack.push(Vec::new());
            self.push_event(SessionEvent::Push);
            Ok(())
        }

        fn pop(&mut self) -> Result<(), SymbolicError> {
            if self.scope_stack.len() <= 1 {
                return Err(SymbolicError::Engine("unbalanced pop".to_owned()));
            }
            self.scope_stack.pop();
            self.push_event(SessionEvent::Pop);
            Ok(())
        }

        fn assert_formula(&mut self, formula: &Predicate) -> Result<(), SymbolicError> {
            if let Some(top) = self.scope_stack.last_mut() {
                top.push(formula.clone());
            }
            self.push_event(SessionEvent::Assert);
            Ok(())
        }

        fn check_sat(&mut self) -> Result<SmtSatResult, SymbolicError> {
            self.push_event(SessionEvent::CheckSat);
            if let Some(target) = &self.invalid_goal {
                let negated = Predicate::not(target.clone());
                let matched = self
                    .scope_stack
                    .iter()
                    .flatten()
                    .any(|f| f == &negated);
                if matched {
                    return Ok(SmtSatResult::Sat);
                }
            }
            Ok(SmtSatResult::Unsat)
        }
    }

    impl SmtSolverFactory for RecordingFactory {
        fn new_scoped_session(
            &self,
            rlimit: u32,
        ) -> Result<Box<dyn SmtSolverSession>, SymbolicError> {
            let idx = self.sessions_created.fetch_add(1, Ordering::SeqCst);
            self.rlimits_seen
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(rlimit);
            self.event_log
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(Vec::new());
            Ok(Box::new(RecordingSession {
                session_idx: idx,
                event_log: Arc::clone(&self.event_log),
                invalid_goal: self.invalid_goal.clone(),
                scope_stack: vec![Vec::new()],
            }))
        }
    }

    #[test]
    fn decider_opens_fresh_session_per_uncached_call_reuses_push_pop_and_caches_hits() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(7));
        let sort_int = table.intern_sort("SortInt").id();
        let x = Term::element_variable(0, sort_int);
        let y = Term::element_variable(1, sort_int);
        let zero = Term::int_literal(sort_int, 0_i64);
        let one = Term::int_literal(sort_int, 1_i64);
        let two = Term::int_literal(sort_int, 2_i64);

        let premise = Predicate::equals(x.clone(), y.clone());
        let g1 = Predicate::equals(x.clone(), zero);
        let g2 = Predicate::equals(y.clone(), one);
        let g3 = Predicate::equals(x, two);
        let multi_goal = Predicate::and([g1, g2, g3.clone()]);

        let factory = Arc::new(RecordingFactory::new(None));
        let mut decider = ValidityDecider::new(
            table.epoch(),
            SmtMode::Z3 {
                rlimit: 370_000,
                timeout_ms: Some(1_000),
            },
            Arc::clone(&factory) as Arc<dyn SmtSolverFactory>,
            16,
        );

        let (first_outcome, tls_state) = with_execution_scope(
            ExecutionTlsState::new(ReadingPolicy::strict()),
            || {
                decider
                    .decide_validity(&premise, &multi_goal)
                    .expect("multi-conjunct validity check succeeds")
            },
        );
        assert_eq!(first_outcome, SmtOutcome::Valid);
        assert_eq!(factory.sessions_created(), 1);
        assert_eq!(factory.rlimits(), vec![370_000]);
        assert_eq!(decider.smt_queries(), 3);
        assert_eq!(tls_state.smt_queries, 3);

        let logs = factory.logs();
        assert_eq!(logs.len(), 1);
        assert_eq!(
            logs[0],
            vec![
                SessionEvent::Assert,
                SessionEvent::Push,
                SessionEvent::Assert,
                SessionEvent::CheckSat,
                SessionEvent::Pop,
                SessionEvent::Push,
                SessionEvent::Assert,
                SessionEvent::CheckSat,
                SessionEvent::Pop,
                SessionEvent::Push,
                SessionEvent::Assert,
                SessionEvent::CheckSat,
                SessionEvent::Pop,
            ]
        );

        let cached_outcome = decider
            .decide_validity(&premise, &multi_goal)
            .expect("cached validity check succeeds");
        assert_eq!(cached_outcome, SmtOutcome::Valid);
        assert_eq!(factory.sessions_created(), 1);
        assert_eq!(decider.smt_queries(), 3);
        assert_eq!(decider.cache().hits(), 1);

        let second_outcome = decider
            .decide_validity(&premise, &g3)
            .expect("distinct query opens fresh isolated session");
        assert_eq!(second_outcome, SmtOutcome::Valid);
        assert_eq!(factory.sessions_created(), 2);
        assert_eq!(decider.smt_queries(), 4);
    }

    #[test]
    fn syntactic_fast_paths_and_disabled_mode_avoid_solver_sessions() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(8));
        let sort_int = table.intern_sort("SortInt").id();
        let x = Term::element_variable(0, sort_int);
        let one = Term::int_literal(sort_int, 1_i64);
        let eq = Predicate::equals(x, one);

        let factory = Arc::new(RecordingFactory::new(None));
        let mut decider = ValidityDecider::with_rlimit(
            table.epoch(),
            100_000,
            Arc::clone(&factory) as Arc<dyn SmtSolverFactory>,
            8,
        );

        assert_eq!(
            decider
                .decide_validity(&eq, &Predicate::truth())
                .expect("true goal"),
            SmtOutcome::Valid
        );
        assert_eq!(
            decider
                .decide_validity(&Predicate::falsity(), &eq)
                .expect("false premise"),
            SmtOutcome::Valid
        );
        assert_eq!(
            decider.decide_validity(&eq, &eq).expect("identical ptr_eq"),
            SmtOutcome::Valid
        );
        assert_eq!(
            decider
                .decide_validity(&Predicate::truth(), &Predicate::falsity())
                .expect("true implies false is invalid"),
            SmtOutcome::Invalid
        );
        assert_eq!(factory.sessions_created(), 0);
        assert_eq!(decider.smt_queries(), 0);

        let mut disabled = ValidityDecider::new(
            table.epoch(),
            SmtMode::Disabled,
            Arc::new(NoOpSmtFactory),
            8,
        );
        assert_eq!(
            disabled
                .decide_validity(&Predicate::truth(), &eq)
                .expect("disabled returns unknown"),
            SmtOutcome::Unknown
        );
        assert_eq!(disabled.smt_queries(), 0);
    }

    #[test]
    fn query_cache_respects_epoch_rlimit_and_lru_eviction() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let x = Term::element_variable(0, sort_int);
        let p1 = Predicate::equals(x.clone(), Term::int_literal(sort_int, 1_i64));
        let p2 = Predicate::equals(x.clone(), Term::int_literal(sort_int, 2_i64));
        let p3 = Predicate::equals(x, Term::int_literal(sort_int, 3_i64));

        let k1 = SmtQueryKey::new(DefinitionEpoch::new(1), 100, Predicate::truth(), p1.clone());
        let k1_other_epoch =
            SmtQueryKey::new(DefinitionEpoch::new(2), 100, Predicate::truth(), p1.clone());
        let k1_other_rlimit =
            SmtQueryKey::new(DefinitionEpoch::new(1), 200, Predicate::truth(), p1);
        let k2 = SmtQueryKey::new(DefinitionEpoch::new(1), 100, Predicate::truth(), p2);
        let k3 = SmtQueryKey::new(DefinitionEpoch::new(1), 100, Predicate::truth(), p3);

        assert_ne!(k1, k1_other_epoch);
        assert_ne!(k1, k1_other_rlimit);

        let mut cache = SmtQueryCache::new(2);
        cache.insert(k1.clone(), SmtOutcome::Valid);
        cache.insert(k2.clone(), SmtOutcome::Invalid);
        assert_eq!(cache.len(), 2);

        assert_eq!(cache.get(&k1), Some(SmtOutcome::Valid));
        cache.insert(k3.clone(), SmtOutcome::Unknown);

        assert_eq!(cache.get(&k2), None);
        assert_eq!(cache.get(&k1), Some(SmtOutcome::Valid));
        assert_eq!(cache.get(&k3), Some(SmtOutcome::Unknown));
    }

    #[test]
    fn multi_conjunct_invalid_short_circuits_cleanly() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(9));
        let sort_int = table.intern_sort("SortInt").id();
        let x = Term::element_variable(0, sort_int);
        let g1 = Predicate::equals(x.clone(), Term::int_literal(sort_int, 1_i64));
        let g2 = Predicate::equals(x, Term::int_literal(sort_int, 2_i64));
        let goal = Predicate::new(PredicateKind::And(Box::new([g1.clone(), g2])));

        let factory = Arc::new(RecordingFactory::new(Some(g1)));
        let mut decider = ValidityDecider::with_rlimit(
            table.epoch(),
            50_000,
            Arc::clone(&factory) as Arc<dyn SmtSolverFactory>,
            8,
        );

        let outcome = decider
            .decide_validity(&Predicate::truth(), &goal)
            .expect("invalid sub-goal detected");
        assert_eq!(outcome, SmtOutcome::Invalid);
        assert_eq!(factory.sessions_created(), 1);
        assert_eq!(decider.smt_queries(), 1);
    }

    #[test]
    fn decide_guard_reuses_single_session_and_never_pollutes_single_polarity_cache() {
        use crate::native::smt::GuardDecision;

        let mut table = SymbolTable::new(DefinitionEpoch::new(10));
        let sort_int = table.intern_sort("SortInt").id();
        let x = Term::element_variable(0, sort_int);
        let guard = Predicate::equals(x, Term::int_literal(sort_int, 7_i64));

        // RecordingFactory returns Sat when `invalid_goal` matches `!guard` (so polarity 1 fails),
        // then Unsat for polarity 2 (`guard`), yielding Refuted inside ONE single solver session!
        let factory = Arc::new(RecordingFactory::new(Some(guard.clone())));
        let decider_lock = Mutex::new(ValidityDecider::with_rlimit(
            table.epoch(),
            50_000,
            Arc::clone(&factory) as Arc<dyn SmtSolverFactory>,
            8,
        ));

        let first = ValidityDecider::decide_guard_shared(&decider_lock, &Predicate::truth(), &guard)
            .expect("decide_guard_shared succeeds");
        assert_eq!(first, GuardDecision::Refuted);
        // Only ONE solver session opened across BOTH polarities!
        assert_eq!(factory.sessions_created(), 1);

        // Second identical call hits the Joint cache (still 1 session created!).
        let second =
            ValidityDecider::decide_guard_shared(&decider_lock, &Predicate::truth(), &guard)
                .expect("cached decide_guard_shared succeeds");
        assert_eq!(second, GuardDecision::Refuted);
        assert_eq!(factory.sessions_created(), 1);

        // Single-polarity cache MUST remain untouched (zero cross-polarity pollution)!
        let decider = decider_lock.lock().expect("lock");
        assert_eq!(decider.cache().len(), 0);
    }
}
